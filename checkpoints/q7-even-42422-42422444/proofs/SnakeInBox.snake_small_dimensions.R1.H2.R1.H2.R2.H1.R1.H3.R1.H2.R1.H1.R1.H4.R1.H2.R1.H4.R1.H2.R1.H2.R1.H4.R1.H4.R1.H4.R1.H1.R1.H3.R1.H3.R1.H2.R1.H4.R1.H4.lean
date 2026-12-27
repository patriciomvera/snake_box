import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s27907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754097556504628) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 9150566945342316298294) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104460) (lf 137999715794980) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194289) (lf 7010591491709087449108) (lf 16175194289) (lf 16175194289))) (node (node (lf 106507) (lf 112159514951756) (lf 106507) (lf 106507)) (node (lf 31339638464533) (lf 9150548943038434689100) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531270608053633044) (lf 1130525564609478712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 792723699739787300) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14295408773) (lf 1117024657037197323) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 1117024657037197408) (lf 1548461) (lf 1548461)) (node (lf 122610379350227) (lf 5682272789415183171592) (lf 122610379350227) (lf 122610379350227)) (node (lf 3375405) (lf 7453340390867895566392) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 7896026217641687826484) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 1130534357749841932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023663) (lf 999873890375827464) (lf 2023663) (lf 2023663)) (lf 3375461))) (node (node (node (lf 1204357) (lf 837769595309211702) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 918836587021303866) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465227) (lf 1103492970520854566) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 6789149499130388987926) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 116557561462868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 9150548947436481200212) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 1103492972534120516) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 7453277330577507614758) (lf 3178761) (lf 3178761))) (node (node (lf 10134659209) (lf 1117002666804314140) (lf 10134659209) (lf 10134659209)) (node (lf 1564861) (lf 1130485978969063432) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 6789140484234552836104) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 999900278654894136) (lf 3211583) (lf 3211583))) (node (node (lf 99517413499013) (lf 954862083492184116) (lf 99517413499013) (lf 99517413499013)) (node (lf 7896134315035445444742) (lf 1130494776001740822) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712081637) (lf 8191020978444014092300) (lf 16712081637) (lf 16712081637)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 900822189384204346) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 9150611983537613340730) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998051014) (lf 1130512369530224682) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 7453367393773962166294) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 117657073336406) (lf 1695879) (lf 1695879)) (node (lf 3825655861) (lf 9150566962934502342742) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 138002265931850) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326223) (lf 882796791798988838) (lf 3326223) (lf 3326223))) (node (node (lf 972878684649324680) (lf 8456503324) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13624729795) (lf 1130511267736879112) (lf 13624729795) (lf 13624729795)) (node (lf 14967029966) (lf 765686708812726280) (lf 14967029966) (lf 14967029966)) (node (lf 3162443) (lf 8191327255104513048646) (lf 3162443) (lf 3162443))) (node (node (lf 2617548809) (lf 1026919679543509044) (lf 2617548809) (lf 2617548809)) (node (lf 13490512009) (lf 1130525562327777302) (lf 13490512009) (lf 13490512009)) (node (lf 9224435015574619766954) (lf 8191093036038052151308) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 94567328481308))) (node (node (node (lf 13221666949) (lf 954873081494143048) (lf 13221666949) (lf 13221666949)) (node (lf 16174686381) (lf 9150548940839411433544) (lf 16174686381) (lf 16174686381)) (node (lf 6107586627) (lf 134701986218032) (lf 6107586627) (lf 6107586627)) (node (lf 2056427) (lf 7010591495007622332442) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 131950724382816) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 1117012562409160794) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136903762043093) (lf 5534653800828964536328) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293467) (lf 7231952435987167510576) (lf 3293467) (lf 3293467))) (node (node (lf 1279038238836817932) (lf 9150485875051465343020) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571876035) (lf 1130488178260787212) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 7231979435594699227144) (lf 1876069) (lf 1876069)) (lf 3178841)) (node (node (lf 90068884532267570048622602) (lf 8043699250522946633782) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 1130534358689366042) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143666798638) (lf 7453313345080875483148) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 8455946251)))) (node (node (node (node (lf 548869) (lf 963869285364187188) (lf 548869) (lf 548869)) (node (lf 1351104630041640972) (lf 1116992771199860790) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871749) (lf 1130534359360454692) (lf 130305886871749) (lf 130305886871749)) (node (lf 974899) (lf 7969822183543728963604) (lf 974899) (lf 974899))) (node (node (lf 1155211) (lf 1080976068271767563) (lf 1155211) (lf 1155211)) (node (lf 1387137825643986964) (lf 1117004865827766348) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307530389) (lf 1103490773108179006) (lf 119311307530389) (lf 119311307530389)) (node (lf 991345) (lf 7969822192339821985828) (lf 991345) (lf 991345))) (node (node (lf 1237015) (lf 136348502573176) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 1053967665586847844) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 7305586267904576503816) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522861) (lf 7305793459875714990136) (lf 3522861) (lf 3522861))) (node (node (lf 15235080355) (lf 8855256909476329340980) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 1130494775867523092) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023591) (lf 5682263784414951669772) (lf 2023591) (lf 2023591)) (lf 3506533))) (node (node (node (lf 1204359) (lf 954863185889493046) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 963872581281824826) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1103500667102363686) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 7969741119849947774998) (lf 2056371) (lf 2056371))) (node (node (lf 918828891447050372) (lf 1080980468130512980) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091735) (lf 1117009263874277460) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 1103512763743715396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 7231952430489609371686) (lf 3326217) (lf 3326217))) (node (node (lf 1515671) (lf 116554675683356) (lf 1515671) (lf 1515671)) (node (lf 1548473) (lf 1130493675550572552) (lf 1548473) (lf 1548473)) (node (lf 53332690001951) (lf 6494001586253917896712) (lf 53332690001951) (lf 53332690001951)) (node (lf 3350935) (lf 7305793463174249873470) (lf 3350935) (lf 3350935))) (node (node (lf 810742502000967812) (lf 9150548929844295155764) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 1103483073842315286) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801099) (lf 6272586616372495335436) (lf 61030076801099) (lf 61030076801099)) (lf 3506547))) (node (node (node (lf 2483134469) (lf 981886982408585274) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 1053944575842664506) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 1130525563669954602) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040055) (lf 999881586957221910) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 1053962168901124186) (lf 3288473613) (lf 3288473613)) (node (lf 12416639157) (lf 1117010363385905238) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882133) (lf 1130534361910591562) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277077) (lf 7969885243834116915238) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 128651317035036) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 1130514566271811592) (lf 15235375299) (lf 15235375299)) (node (lf 6510288977) (lf 7453277314084833198088) (lf 6510288977) (lf 6510288977)) (lf 3457357)) (node (node (lf 3825606693) (lf 1080962875072053300) (lf 3825606693) (lf 3825606693)) (node (lf 972888033719779464) (lf 1130494776270176282) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726093) (lf 7453232280287582666764) (lf 15906726093) (lf 15906726093)) (lf 109960491499548))) (node (node (node (lf 188423) (lf 1026930675263766600) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 9150566955237920948296) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 1130525564072607792) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 7231979445490303877146) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 9060728928) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 8855491117547673960538) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762026697) (lf 7231754255613330292744) (lf 136903762026697) (lf 136903762026697)) (node (lf 3490077) (lf 7969822198936891752496) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 1026915279752134700) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 1130496974353940492) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603336999258325028) (lf 7969849198544423469064) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359067)) (node (node (lf 129204227498147) (lf 7896161326730020814902) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 1103478676735262756) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090831) (lf 7231979437793722482700) (lf 132507192090831) (lf 132507192090831)) (lf 918828887084204043)))) (node (node (node (node (lf 286731) (lf 1026919677798285323) (lf 286731) (lf 286731)) (node (lf 103915460059301) (lf 1053942376819408950) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886822541) (lf 1130500274633703462) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 7305793440084505690132) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1155085) (lf 112159515197516) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 9150639015030982262860) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 134702925742142) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 855774094523088932) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044239291965446) (lf 963870381587218460) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11732696719070832476190) (lf 9150666053121420951658) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9224371956933029675162) (lf 8191029983444245594120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391797) (lf 8781532985775163473976) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 837768495193604148) (lf 1351717) (lf 1351717)) (node (lf 12027664488512367419398) (lf 1130507970007253012) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16577519783) (lf 6493920523659648335884) (lf 16577519783) (lf 16577519783)) (lf 3457387))) (node (node (node (lf 1335435) (lf 100064887046198) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 8634058113476532584506) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 1103512761730449446) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 7305739397988488773654) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385041) (lf 116557561708628) (lf 385041) (lf 385041)) (node (lf 135802505322663) (lf 1053958869493825620) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 134703462613062) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260685) (lf 7969822193439333613606) (lf 3260685) (lf 3260685))) (node (node (lf 14564139159) (lf 1117010363385823260) (lf 14564139159) (lf 14564139159)) (node (lf 1597507) (lf 1130496974085505032) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 7453232278088559411208) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227973) (lf 891820483728162884) (lf 3227973) (lf 3227973))) (node (node (lf 8412526040113556504708) (lf 9150566944242804670516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 1103490770423824406) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 6272631652368769122316) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473785))) (node (node (node (lf 9463472261) (lf 1053944576715079738) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 918844281589432392) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 1103486374122078256) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 8191093043734633545754) (lf 2023607) (lf 2023607))) (node (node (lf 5436219409) (lf 119855223881739) (lf 5436219409) (lf 5436219409)) (node (lf 16711622839) (lf 1026938371241181270) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332425) (lf 138003608223824) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 999890383050244134) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 810742497369554988) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 1103503963624030216) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772459235) (lf 7010591485112017682440) (lf 15772459235) (lf 15772459235)) (lf 3342673)) (node (node (lf 1333096279248781348) (lf 8633913996089433210934) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 58829979639883) (lf 1103486372645683226) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 7231889365801174908940) (lf 16175177901) (lf 16175177901)) (lf 117653515763723))) (node (node (node (lf 1237127) (lf 1080973869248479243) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 109959619280968) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1103489673193881656) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 6272640672762163413028) (lf 2007229) (lf 2007229))) (node (node (lf 46732801187861) (lf 1080989262411497483) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 1080983765792981082) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117012018962530504) (lf 7969624018563054534664) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260711) (lf 882802289357127728) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 9150611975841031946284) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 1103486371706159116) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497681061) (lf 7969876220142187741192) (lf 130307497681061) (lf 130307497681061)) (lf 3490139)) (node (node (lf 6862972516324592599178) (lf 9150539923744552026166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058123378647646346) (lf 1103486373316771876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 882782498147827724) (lf 16040943823) (lf 16040943823)) (lf 94567328907308)))) (node (node (node (node (lf 548899) (lf 1116991672963498036) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 9150485882748046737466) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464460) (lf 1103489671985922086) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007251) (lf 6125012669280108625942) (lf 2007251) (lf 2007251))) (node (node (lf 42334217674757) (lf 981901276059746388) (lf 42334217674757) (lf 42334217674757)) (node (lf 9002857885867424645268) (lf 1117004866230616140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 1103512763341062206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 6494019617145101828134) (lf 3260675) (lf 3260675))) (node (node (lf 14429905047) (lf 1116994970222805020) (lf 14429905047) (lf 14429905047)) (node (lf 12819325103) (lf 1103458883646619656) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 7969687068957837836296) (lf 14832853205) (lf 14832853205)) (node (lf 3522869) (lf 909828285167910968) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 900818889976905780) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430052551) (lf 137998642053140) (lf 14430052551) (lf 14430052551)) (node (lf 1876169) (lf 7305577262904345001996) (lf 1876169) (lf 1876169)) (lf 3244399))) (node (node (node (lf 1597603) (lf 1053942377691824182) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 1026922976333529146) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1130504672948715562) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 7231979443291280621590) (lf 2007221) (lf 2007221))) (node (node (lf 81605370723245044590002182) (lf 117657073090646) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 981902372954128470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 1130525565549002822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 855775194034716710) (lf 3211535) (lf 3211535))) (node (node (lf 14563844233) (lf 119855223881756) (lf 14563844233) (lf 14563844233)) (node (lf 13356277955) (lf 1130504670667014152) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 8781397851398063046664) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227975) (lf 972885277557784644) (lf 3227975) (lf 3227975))) (node (node (lf 12282290339) (lf 1116991671688233012) (lf 12282290339) (lf 12282290339)) (node (lf 119310502125765) (lf 134700241387542) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411765419) (lf 7231862344203410636812) (lf 131407411765419) (lf 131407411765419)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 1116994971498381370) (lf 10000375941) (lf 10000375941)) (node (lf 11216124826914795126800) (lf 9150539933640156676168) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1103490772168654896) (lf 1728595) (lf 1728595)) (node (lf 1693419988264353848) (lf 7969741122048971030554) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1812127763) (lf 128649974775819) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 1080981566769725526) (lf 16711622837) (lf 16711622837)) (node (lf 12691792317210438565960) (lf 1103512765085892696) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162395) (lf 8191183124523274141738) (lf 3162395) (lf 3162395))) (node (node (lf 119859250946186) (lf 9150422824656682041388) (lf 119859250946186) (lf 119859250946186)) (node (lf 97926090784102505085681668) (lf 1103463281961631756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 828737103596027912) (lf 1859779) (lf 1859779)) (lf 3490133)) (node (node (lf 58827831877675) (lf 900819987475267638) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 1130514567479771162) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8855504637150434525356) (lf 7453277316283856453644) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 125351036682251))) (node (node (node (lf 9740205138888510980100) (lf 954875280517398604) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 1117002667207360584) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 134702523088952) (lf 1744981) (lf 1744981)) (node (lf 1126034063100707004) (lf 6494019616045590200356) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12147925139) (lf 1117021359777448042) (lf 12147925139) (lf 12147925139)) (node (lf 1548475) (lf 125352782102624) (lf 1548475) (lf 1548475)) (node (lf 1558297154224275482) (lf 7231790284410349322248) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 8781541988576371720240) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 1116987274044571692) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 1130514566540247052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 8191246156226359771144) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277151)) (node (node (lf 8633913991695749628042) (lf 9150548930943806783542) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 1130512369127571492) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211025) (lf 6789095454835348815892) (lf 7584211025) (lf 7584211025)) (lf 1080958477897957420))))) (node (node (node (node (node (lf 90117) (lf 900818890580885556) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 981884782781349942) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 1103500666968145956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177905) (lf 7231952420594004721684) (lf 16175177905) (lf 16175177905))) (node (node (lf 221195) (lf 1026932874287022156) (lf 221195) (lf 221195)) (node (lf 1387139475112869924) (lf 981896875395989580) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522401300) (lf 1130534360702631992) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040505) (lf 7231952429390097743908) (lf 1040505) (lf 1040505))) (node (node (lf 14295670933) (lf 131950456062064) (lf 14295670933) (lf 14295670933)) (node (lf 12685058221) (lf 131949851967584) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350219) (lf 6789077433839769534472) (lf 122610379350219) (lf 122610379350219)) (node (lf 3440941) (lf 855785089639366712) (lf 3440941) (lf 3440941))) (node (node (lf 15235063971) (lf 8043600170231632674868) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 1130488178797658132) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1958087) (lf 8191327221019652587528) (lf 1958087) (lf 1958087)) (lf 3391845))) (node (node (node (lf 1335429) (lf 837769595577647158) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486540) (lf 8855392020763685584954) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 1130514568285077542) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 7231871356900223533078) (lf 2023603) (lf 2023603))) (node (node (lf 112711552835717) (lf 1026937272601968724) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 963886876946251860) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 134703328395332) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 7969786164642314584102) (lf 3211529) (lf 3211529))) (node (node (lf 12416376981) (lf 109959619084316) (lf 12416376981) (lf 12416376981)) (node (lf 12819308721) (lf 1103466580228128776) (lf 12819308721) (lf 12819308721)) (node (lf 53332690034775) (lf 7969732104954111623176) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244351) (lf 1071957873766563896) (lf 3244351) (lf 3244351))) (node (node (lf 125906229502117) (lf 9150539922645040398388) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1130496975025029142) (lf 1646665) (lf 1646665)) (node (lf 16175112393) (lf 8781316788803793485836) (lf 16175112393) (lf 16175112393)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 918836587893719098) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 1026922978078392378) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 1130514568553513002) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800663) (lf 882787995705966614) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695919) (lf 119853210615819) (lf 1695919) (lf 1695919)) (node (lf 66524279136309) (lf 981902374967394390) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 1103500669518282826) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 7969876236634862157862) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1080989262411497500) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 1103490769484300296) (lf 14161600707) (lf 14161600707)) (node (lf 122610177982670) (lf 7969759126551875895304) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195211) (lf 999910174259544138) (lf 3195211) (lf 3195211))) (node (node (lf 3825606695) (lf 9150639001836842729524) (lf 3825606695) (lf 3825606695)) (node (lf 14564270277) (lf 1130534358420930582) (lf 14564270277) (lf 14564270277)) (node (lf 9224444022773874507946) (lf 8781388846397831544844) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 100064886702108))) (node (node (node (lf 13221798021) (lf 109960223260744) (lf 13221798021) (lf 13221798021)) (node (lf 131953275027628) (lf 963880279876485192) (lf 131953275027628) (lf 131953275027628)) (node (lf 6107586579) (lf 138000521101360) (lf 6107586579) (lf 6107586579)) (node (lf 2056411) (lf 828746999200677914) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 136348502524000) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 119855223930970) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564384981) (lf 6051162634893771505672) (lf 14564384981) (lf 14564384981)) (node (lf 3375389) (lf 7305739412282139934768) (lf 3375389) (lf 3375389))) (node (node (lf 156132597514260) (lf 954857685445673004) (lf 156132597514260) (lf 156132597514260)) (node (lf 117111747289283) (lf 1130493675819008012) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542276) (lf 7305766411889671651336) (lf 195719848542276) (lf 195719848542276)) (lf 3227993)) (node (node (lf 90068884532267569981440010) (lf 8633995060882726027318) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 1103473179177041956) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503584177088541343790) (lf 828739302619283468) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 9329164316)))) (node (node (node (node (lf 155655) (lf 963869282075574283) (lf 155655) (lf 155655)) (node (lf 97318390292645) (lf 100064014630966) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1103475378334548006) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 7231979442191768993812) (lf 811091) (lf 811091))) (node (node (lf 1269899) (lf 1117004866834595916) (lf 1269899) (lf 1269899)) (node (lf 1387139475112755220) (lf 112158642536524) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 117112149942421) (lf 1130512370872401982) (lf 117112149942421) (lf 117112149942421)) (node (lf 991329) (lf 8191183121224739258404) (lf 991329) (lf 991329))) (node (node (lf 10256632915856606773254) (lf 136347898544139) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705583) (lf 9150666049822886068324) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245066907) (lf 7453160220494521352200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178801) (lf 7453367412465659838520) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 837768493180338228) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1130496974890811412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630375) (lf 6051198665889813790732) (lf 1630375) (lf 1630375)) (lf 3539301))) (node (node (node (lf 1335431) (lf 963870384875814966) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 9150548933142830039098) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 1130522264866586662) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 8191102048734865047574) (lf 1859795) (lf 1859795))) (node (node (lf 112161729912970) (lf 1117009264881107028) (lf 112161729912970) (lf 112161729912970)) (node (lf 101717107859607) (lf 116556689047636) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 1130534361507938372) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178765) (lf 7305739406784581795878) (lf 3178765) (lf 3178765))) (node (node (lf 1777815) (lf 1080980466318344220) (lf 1777815) (lf 1777815)) (node (lf 1548465) (lf 1103473177297993736) (lf 1548465) (lf 1548465)) (node (lf 69825364451415) (lf 6789149491433807593480) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 7453367415764194721854) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631049378) (lf 963869284760207412) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852103) (lf 1130504671606538262) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 6493947545257412608012) (lf 61030076604459) (lf 61030076604459)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 981886982677020730) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 9150666026733141884986) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 1130534359763107882) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130775) (lf 6272631660065350516762) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 1080983764853276683) (lf 5435957261) (lf 5435957261)) (node (lf 12416639157) (lf 117656200675414) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 134704670638160) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326229) (lf 8191246172719034187814) (lf 3326229) (lf 3326229))) (node (node (lf 50031738740763) (lf 1117024657037197340) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 134699301863432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 792708306576998408) (lf 1859683) (lf 1859683)) (lf 3490125)) (node (node (lf 3288637449) (lf 1116991672091082804) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 1130496975293464602) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 747674509326467084) (lf 15906726061) (lf 15906726061)) (lf 116557292929052))) (node (node (node (lf 319495) (lf 1026930675532202056) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 981894678385999944) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1103512762401538096) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 855768596964950042) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 8456503307) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 9150639022727563657306) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 7305541231908302716936) (lf 14564368585) (lf 14564368585)) (node (lf 3522845) (lf 8191183127821809025072) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 1116987273641721900) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 1103478675124649996) (lf 125908377215173) (lf 125908377215173)) (node (lf 195719848296484) (lf 7305793433487435923464) (lf 195719848296484) (lf 195719848296484)) (lf 3391835)) (node (node (lf 129205167038635) (lf 954863183003811894) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043708269824413548682) (lf 1130500274499485732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090799) (lf 7453340366678639755276) (lf 132507192090799) (lf 132507192090799)) (lf 954857688331354156)))) (node (node (node (node (lf 548875) (lf 1053941275965161483) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 1116992771602710582) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464516) (lf 1103483074916057126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023669) (lf 891794095449096212) (lf 2023669) (lf 2023669))) (node (node (lf 24740152582149) (lf 963886877550231636) (lf 24740152582149) (lf 24740152582149)) (node (lf 9002857885867424759972) (lf 1053954471447314508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 138001460625470) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 7969885242734605287460) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 100062001020956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719070564040734) (lf 1080992561886003306) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9224371956933029609626) (lf 6125012661583527231496) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424565) (lf 891813886658396216) (lf 3424565) (lf 3424565))) (node (node (lf 3557138469) (lf 7822320306140008218676) (lf 3557138469) (lf 3557138469)) (node (lf 12027664488512300269574) (lf 1103490770289606676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108016365385072806) (lf 6789068428839538032652) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 3506539))) (node (node (node (lf 1597579) (lf 1053942375476805639) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 8855419042361449857082) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 1130534359494672422) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 7453313350578433622038) (lf 2040053) (lf 2040053))) (node (node (lf 647185) (lf 981902375571374166) (lf 647185) (lf 647185)) (node (lf 7010591510958326464662) (lf 9150666041026793046100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 138001997496390) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293453) (lf 8191183122324250886182) (lf 3293453) (lf 3293453))) (node (node (lf 1220745) (lf 117656200593436) (lf 1220745) (lf 1220745)) (node (lf 4765294659) (lf 1103478674856214536) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424664121374) (lf 747672310303211528) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342661) (lf 7969885260326791331908) (lf 3342661) (lf 3342661))) (node (node (lf 1026919682631049348) (lf 1026919677798645812) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120437257) (lf 1130512368188047382) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545428901930) (lf 6493992581253686394892) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 1080966172666970123) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 9150503904843137646664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 1130507971886301232) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577650871) (lf 6494001596149522546714) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 119856096591962) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 9150639020528540401750) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 134706147213392) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 6789194546121779052586) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 8855247897879028072492) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505183301) (lf 1130525561388253192) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 7231952413996934955016) (lf 15369789635) (lf 15369789635)) (lf 3391829)) (node (node (lf 1400875) (lf 9150422830154240180278) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 1130507970409906202) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 7453250294686092181516) (lf 15906676941) (lf 15906676941)) (lf 119856096296988))) (node (node (node (lf 1368199) (lf 1080973871060746312) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 9150639012831959007304) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1103490772705525816) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 6494001601647080685604) (lf 1941725) (lf 1941725))) (node (node (lf 10182836931262867980292) (lf 125352782102539) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150619963546) (lf 1117012562812010586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 5534689829625983565832) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 7969876242132420296752) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 1026915281496997932) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 1130507969470382092) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 8191237149027105013768) (lf 15906676933) (lf 15906676933)) (lf 3539291)) (node (node (lf 8633859947400709554314) (lf 8043744286519220420662) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 1130507971080994852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 8191264172823892541452) (lf 16040943791) (lf 16040943791)) (lf 1026915279751708683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965107228724) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 7822338323837052616762) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 1130511269750145062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 7010456384819777716246) (lf 2007219) (lf 2007219))) (node (node (lf 42334217805837) (lf 981901276328181844) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 963886874932985940) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 1130534361105285182) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3285391) (lf 6789167522324991524902) (lf 3285391) (lf 3285391))) (node (node (lf 118209782145171) (lf 102263037575196) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 1130480481410842632) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 6125057697579801018376) (lf 14832853197) (lf 14832853197)) (node (lf 3359035) (lf 7969903268128231079992) (lf 3359035) (lf 3359035))) (node (node (lf 99517413499043) (lf 7822338320538517733428) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893165251) (lf 1130488178931875862) (lf 13893165251) (lf 13893165251)) (node (lf 2040049) (lf 7453151215494289850380) (lf 2040049) (lf 2040049)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 100064618856502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 1116994970223116346) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1103486373719425066) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 7453340372176197894166) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 1053959967663112203) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651826838) (lf 8412697199984778100822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 1103512763877933126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 7969849215037097885734) (lf 3244303) (lf 3244303))) (node (node (lf 1515657) (lf 125351037239324) (lf 1515657) (lf 1515657)) (node (lf 13624713411) (lf 1103486371437723656) (lf 13624713411) (lf 13624713411)) (node (lf 122610177982670) (lf 6494019600652427411464) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260743) (lf 999906875724660804) (lf 3260743) (lf 3260743))) (node (node (lf 819750800901554310) (lf 98964503003188) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512069) (lf 137998776270870) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234498250) (lf 7305649320498383061004) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 100064618266635))) (node (node (node (lf 11074117765) (lf 102263910547514) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 954873080621727816) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 1130512369932877872) (lf 5839167571) (lf 5839167571)) (node (lf 16712130777) (lf 8191102050933888303130) (lf 16712130777) (lf 16712130777))) (node (node (lf 10134659219) (lf 128652189450336) (lf 10134659219) (lf 10134659219)) (node (lf 2039993) (lf 1117010363788755030) (lf 2039993) (lf 2039993)) (node (lf 12691900407449987498056) (lf 1130534362850115672) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195163) (lf 7969849217236121141290) (lf 3195163) (lf 3195163))) (node (node (lf 981886983751221386) (lf 837764097147093036) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926681115943860034904068) (lf 1130484879725854732) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859747) (lf 7969822176946659196936) (lf 1859747) (lf 1859747)) (lf 3539285)) (node (node (lf 58827831894059) (lf 9150485880549023481910) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 134700509823002) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 792710505600253964) (lf 1957999) (lf 1957999)) (lf 128652189450268))) (node (node (node (lf 13490004101) (lf 963882476215304203) (lf 13490004101) (lf 13490004101)) (node (lf 12550824099) (lf 7896161338824648720460) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 138001057972280) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735135) (lf 6789167521225479897124) (lf 8523735135) (lf 8523735135))) (node (node (lf 14295408787) (lf 128651921178730) (lf 14295408787) (lf 14295408787)) (node (lf 12685107381) (lf 1080992560946430048) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224209946) (lf 7305577260705321746440) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 972874282441506864) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 6863008549512073887796) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 137998105182220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958115) (lf 909801896888844296) (lf 1958115) (lf 1958115)) (lf 3318163)) (node (node (lf 1417261) (lf 963870384271835190) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1103492970386636836) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210993) (lf 6789140490831622602772) (lf 7584210993) (lf 7584210993)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 155653) (lf 900818886352863243) (lf 155653) (lf 155653)) (node (lf 1351106279510458404) (lf 1026920777310273590) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920055308) (lf 1130525563267301412) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124990128) (lf 7305739396888977145876) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 352267) (lf 1026932871938015243) (lf 352267) (lf 352267)) (node (lf 1387139475112869908) (lf 981896877409255500) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510599237843) (lf 1103489673596534846) (lf 121510599237843) (lf 121510599237843)) (node (lf 1040497) (lf 7305739405685070168100) (lf 1040497) (lf 1040497))) (node (node (lf 117110136283269) (lf 131949851967499) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 136347898544224) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 7010438362724686807048) (lf 122610379350171) (lf 122610379350171)) (node (lf 3457325) (lf 7969849224932702535736) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 819754094670823476) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1103472078591655956) (lf 1630279) (lf 1630279)) (node (lf 1958055) (lf 8781623031379431981064) (lf 1958055) (lf 1958055)) (lf 3424613))) (node (node (node (lf 1597573) (lf 900819990092513334) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 954865384040333370) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 134701315129382) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 7453232285785140805654) (lf 2056419) (lf 2056419))) (node (node (lf 94567463469188) (lf 1053958868151468043) (lf 94567463469188) (lf 94567463469188)) (node (lf 101717107957927) (lf 8855419056655101018196) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 1103500669115629636) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 8781442903887011250214) (lf 3227913) (lf 3227913))) (node (node (lf 14563860629) (lf 981896874993221660) (lf 14563860629) (lf 14563860629)) (node (lf 1564857) (lf 1130488177992351752) (lf 1564857) (lf 1564857)) (node (lf 69825498701915) (lf 8191093033839028895752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277119) (lf 8781623057767711047736) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565637) (lf 963869282746941492) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 1103478675795738646) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355549839560) (lf 8191029985643268849676) (lf 136355549839560) (lf 136355549839560)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 954865384644313146) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 8855491099955487916090) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 138000118448170) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 909809593470238742) (lf 8523800631) (lf 8523800631))) (node (node (lf 113261375733894) (lf 119856096346202) (lf 113261375733894) (lf 113261375733894)) (node (lf 8120639543) (lf 1026938369496318038) (lf 8120639543) (lf 8120639543)) (node (lf 53332287348821) (lf 1130525565817438282) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 8191237165519779430438) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 125352782102556) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235342531) (lf 1130512367248523272) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 6789194527430081380360) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244363) (lf 1071967769371213898) (lf 3244363) (lf 3244363))) (node (node (lf 3288653833) (lf 1053941277307781172) (lf 3288653833) (lf 3288653833)) (node (lf 13490495625) (lf 1103472078994309146) (lf 13490495625) (lf 13490495625)) (node (lf 16175177963) (lf 6789149493632830849036) (lf 16175177963) (lf 16175177963)) (lf 109960223064092))) (node (node (node (lf 1105927) (lf 109957605818379) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 981894676372734024) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1103500667773452336) (lf 14430150867) (lf 14430150867)) (node (lf 2056379) (lf 7969822186842263846938) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 136347495694347) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 9150612001129799385178) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14564384969) (lf 6124949611188743929864) (lf 14564384969) (lf 14564384969)) (node (lf 3440925) (lf 7453313364872084783152) (lf 3440925) (lf 3440925))) (node (node (lf 156132597514252) (lf 8412670155297269645356) (lf 156132597514252) (lf 156132597514252)) (node (lf 125907840311491) (lf 1103473177566429196) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848542244) (lf 7453340364479616499720) (lf 195719848542244) (lf 195719848542244)) (lf 3277145)) (node (node (lf 102816082665643) (lf 9150503894947532996662) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509461699) (lf 1130494776941264932) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503584176538449985582) (lf 7969822179145682452492) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 810742494416699403)))) (node (node (node (node (lf 548871) (lf 963869285632622644) (lf 548871) (lf 548871)) (node (lf 97318390292621) (lf 8855464076158700388406) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 1130496976098770982) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 855765298430066708) (lf 811059) (lf 811059))) (node (node (lf 1400971) (lf 1117004867103031372) (lf 1400971) (lf 1400971)) (node (lf 101716973740197) (lf 8855464088253328293964) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237829) (lf 1103492972131467326) (lf 121510599237829) (lf 121510599237829)) (node (lf 925793) (lf 8781478931584518651940) (lf 925793) (lf 925793))) (node (node (lf 10256777031044682629126) (lf 136348771008632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823216705567) (lf 1080989263351119972) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245001371) (lf 675614716265152520) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 882806687403638840) (lf 3309873) (lf 3309873))) (node (node (lf 15235113123) (lf 8633913994989921583156) (lf 15235113123) (lf 15235113123)) (node (lf 12027628456416746422278) (lf 1103478675661520916) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15235342503) (lf 6124985642184786214924) (lf 15235342503) (lf 15235342503)) (lf 3359083))) (node (node (node (lf 1597575) (lf 981884783653765174) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 963872583295090746) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 1103503965637296166) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 8191120063133374562326) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 1117009265149542484) (lf 139275) (lf 139275)) (node (lf 105015642841255) (lf 1026937271729553492) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881943) (lf 1103492972668338246) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195149) (lf 7453313359374526644262) (lf 3195149) (lf 3195149))) (node (node (lf 12416376969) (lf 117654187327516) (lf 12416376969) (lf 12416376969)) (node (lf 1515697) (lf 1130494775062216712) (lf 1515697) (lf 1515697)) (node (lf 69825364418591) (lf 7231871349203642138632) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178821) (lf 882809985938522174) (lf 3178821) (lf 3178821))) (node (node (lf 1026915284114751620) (lf 8634058110177997701172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 1130507970141470742) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 7453178237092054122508) (lf 58830516477995) (lf 58830516477995)) (lf 3408249))) (node (node (node (lf 2483200005) (lf 102263910301754) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 1116994970625966138) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 1103483075587145776) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 6493992588950267789338) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 1117012563684425818) (lf 3288473609) (lf 3288473609)) (node (lf 136901614297269) (lf 8855464093750886432854) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769431) (lf 138003205521488) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 909818389563260966) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 131949851967516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 137997836746760) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 7969786148149640167432) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 3825508361) (lf 7896044233139708969014) (lf 3825508361) (lf 3825508361)) (node (lf 50032947060803) (lf 1130500273828397082) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177957) (lf 8191102043237306908684) (lf 16175177957) (lf 16175177957)) (lf 116557561364508))) (node (node (node (lf 581639) (lf 1053952271081603083) (lf 581639) (lf 581639)) (node (lf 12282405043) (lf 1080973869248675912) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1130534360165761072) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 7969849208440028119066) (lf 2007277) (lf 2007277))) (node (node (lf 7748434236364146507923) (lf 9329164384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 1053962168028708954) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 7453115184498247565320) (lf 16711885013) (lf 16711885013)) (node (lf 3162407) (lf 8781478938181588418608) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 94566456492076) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 1130500272888872972) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789637) (lf 7453367386077380771848) (lf 15369789637) (lf 15369789637)) (lf 3440987)) (node (node (lf 129205167055019) (lf 8634031089679745056822) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 1103483074781839396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194319) (lf 855760900383555596) (lf 16175194319) (lf 16175194319)) (lf 981879286095626284)))) (node (node (node (node (lf 286739) (lf 1080962874132037643) (lf 286739) (lf 286739)) (node (lf 130303739125925) (lf 900822186498523194) (lf 130303739125925) (lf 130303739125925)) (node (lf 990904631520952460) (lf 1130504672680280102) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056437) (lf 7969885233938512265236) (lf 2056437) (lf 2056437))) (node (node (lf 24740957921293) (lf 963886874261880843) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424759956) (lf 9150666036628746534988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 1103503967247908926) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 909817290051633188) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 1053942375476805660) (lf 12282159251) (lf 12282159251)) (node (lf 96114251522628260181950494) (lf 1117021358905032810) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9224362949183415074970) (lf 6789095448238279049224) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473717) (lf 7969885253729721565240) (lf 3473717) (lf 3473717))) (node (node (lf 6778363941) (lf 900818887963639860) (lf 6778363941) (lf 6778363941)) (node (lf 118211393167559) (lf 1130512368053829652) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974501) (lf 7010429357724455305228) (lf 1974501) (lf 1974501)) (lf 3539307))) (node (node (node (lf 1335443) (lf 1053942377423388726) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 9150566947541339553850) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 1103478677137915946) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 828744800177422358) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 117656804655190) (lf 385055) (lf 385055)) (node (lf 9076653869361651925158) (lf 1080980467258097748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1103500669249847366) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326221) (lf 8781478932684030279718) (lf 3326221) (lf 3326221))) (node (node (lf 1515669) (lf 119853210615836) (lf 1515669) (lf 1515669)) (node (lf 5033730115) (lf 1130500272620437512) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424395685918) (lf 7969741112153366380552) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162439) (lf 8191246189211708604484) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 1053941275965521972) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1103492969447112726) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 6789140486433576091660) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 1080966174479351866) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 7896161336625625464904) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 1103489672657010736) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 6789149501329412243482) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 125351037239307) (lf 1543675923) (lf 1543675923)) (node (lf 1515701) (lf 1053959969005453398) (lf 1515701) (lf 1515701)) (node (lf 66526426865737) (lf 138004682096720) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 7010591503803715354666) (lf 3293463) (lf 3293463))) (node (node (lf 102264984453258) (lf 9150395803058917769260) (lf 102264984453258) (lf 102264984453258)) (node (lf 55531042054213) (lf 1103512759717183496) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 7305739390291907379208) (lf 15369789603) (lf 15369789603)) (lf 3424597)) (node (node (lf 32438747504683) (lf 837769594705231926) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 1130511268944838682) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 7969759128750899150860) (lf 15906676909) (lf 15906676909)) (lf 6442680331))) (node (node (node (lf 1630343) (lf 109960223506504) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 9150666034429723279432) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1103492971728814136) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 6789149506826970382372) (lf 1941693) (lf 1941693))) (node (node (lf 10182981046450943836164) (lf 1080992560946429963) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224218816401005428890) (lf 1080989262411497568) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909840411) (lf 6124985639985762959368) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 891809488611885104) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 1053936879261270060) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1103490769752735756) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 891787498379329544) (lf 15906676901) (lf 15906676901)) (lf 3162463)) (node (node (lf 8633913991695816810634) (lf 963870382258569270) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1679437) (lf 1103489671851704356) (lf 1679437) (lf 1679437)) (node (lf 1080995317913600174) (lf 999876089399083020) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1053936877918584843)))) (node (node (node (node (lf 1106053) (lf 98964502642699) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 8043699252721969889338) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097415308) (lf 1103490771497566246) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056439) (lf 8191048005539336503318) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 116557293027412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638441930791) (lf 8412679184486756958292) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 1103490773510832196) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 6789194543922755797030) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 109957605818396) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911309487) (lf 1103463281693196296) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832804045) (lf 6272631650169745866760) (lf 14832804045) (lf 14832804045)) (node (lf 3473723) (lf 8191264197013148352568) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565667) (lf 918833288486420532) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430036163) (lf 1103472078725873686) (lf 14430036163) (lf 14430036163)) (node (lf 1974473) (lf 666609716033650700) (lf 1974473) (lf 1974473)) (lf 3309935))) (node (node (node (lf 1089541) (lf 100064887291958) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 102263037886522) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1130507971483648042) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 7969849206241004863510) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 1117010364392734806) (lf 1695883) (lf 1695883)) (node (lf 9076653868811560468630) (lf 8634058128869695373398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 1130534361642156102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 8191210143922015158310) (lf 3260687) (lf 3260687))) (node (node (lf 1777801) (lf 131948912312348) (lf 1777801) (lf 1777801)) (node (lf 14161584323) (lf 1130507969201946632) (lf 14161584323) (lf 14161584323)) (node (lf 14967062742) (lf 6789167505832317108232) (lf 14967062742) (lf 14967062742)) (node (lf 3293511) (lf 972886377069412422) (lf 3293511) (lf 3293511))) (node (node (lf 3288653861) (lf 8855464075059188760628) (lf 3288653861) (lf 3288653861)) (node (lf 110514274869385) (lf 1103500666028621846) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234498218) (lf 7453223273088327909388) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 112159246352395))) (node (node (node (lf 13221601413) (lf 918844284206678088) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849709) (lf 8043744296414825070664) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 1103492971191943216) (lf 6107603027) (lf 6107603027)) (node (lf 16711884985) (lf 6789167515727921758234) (lf 16711884985) (lf 16711884985))) (node (node (lf 10403094675) (lf 131950455947360) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1026940568519573594) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987481672) (lf 1130534363252768862) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3244315) (lf 882798990822244394) (lf 3244315) (lf 3244315))) (node (node (lf 981886983751221386) (lf 7822320301741961707564) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 112713432342723) (lf 1103464381473275916) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772442819) (lf 8191183105831576469512) (lf 15772442819) (lf 15772442819)) (lf 3408215)) (node (node (lf 90067113590792198824411146) (lf 900819989488533558) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 137999044706330) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574827) (lf 7010591487311040937996) (lf 69826572574827) (lf 69826572574827)) (lf 131948911755275))) (node (node (node (lf 109960357789828) (lf 981896878281670732) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550824083) (lf 8634031101774372962380) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522516036) (lf 1103500668310323256) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523735103) (lf 6789194542823244169252) (lf 8523735103) (lf 8523735103))) (node (node (lf 117110136283283) (lf 128652189614186) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107373) (lf 1117021358502264928) (lf 12685107373) (lf 12685107373)) (node (lf 1558295504352788506) (lf 666607517010395144) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 7231979461982978293816) (lf 3260715) (lf 3260715))) (node (node (lf 11208532131) (lf 7527091336166825705524) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 1103500665357533196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859783) (lf 7969903241739952013320) (lf 1859783) (lf 1859783)) (lf 3342687)) (node (node (lf 26941055131685) (lf 981884780768084022) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1130514568150859812) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 6789149498030877360148) (lf 62129856716849) (lf 62129856716849)) (lf 94566456066059))))) (node (node (node (node (node (lf 286725) (lf 954862082686615563) (lf 286725) (lf 286725)) (node (lf 1351106279510458380) (lf 1053942375477149750) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121509793849541) (lf 1103512761596231716) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 828743700665794580) (lf 974931) (lf 974931))) (node (node (lf 614411) (lf 1053954470104891403) (lf 614411) (lf 614411)) (node (lf 11363446580124630417428) (lf 1026932871938179148) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311307530437) (lf 1130511271360757822) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040481) (lf 828752496758816804) (lf 1040481) (lf 1040481))) (node (node (lf 954862087049461892) (lf 131950724497520) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576148511) (lf 9150639028225121796196) (lf 34638576148511) (lf 34638576148511)) (node (lf 121510733373595) (lf 7231799291609604079624) (lf 121510733373595) (lf 121510733373595)) (node (lf 3506477) (lf 8191210153817619808312) (lf 3506477) (lf 3506477))) (node (node (lf 12013854883) (lf 8633895980591412068404) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 1103473178103300116) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023623) (lf 5534689831825006821388) (lf 2023623) (lf 2023623)) (lf 3457381))) (node (node (node (lf 1138823) (lf 918834388870463542) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488437388) (lf 8043744288718243676218) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 137999850012710) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 747680006884605974) (lf 2056403) (lf 2056403))) (node (node (lf 112159649513604) (lf 1080980466318344203) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015777091751) (lf 1080980466318442580) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 1130525565414785092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 7010591501604692099110) (lf 3260681) (lf 3260681))) (node (node (lf 1237129) (lf 112158642372636) (lf 1237129) (lf 1237129)) (node (lf 1564849) (lf 1103472077786349576) (lf 1564849) (lf 1564849)) (node (lf 69825498701911) (lf 6272640657369000624136) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309887) (lf 8781650079365475319864) (lf 3309887) (lf 3309887))) (node (node (lf 125906229436549) (lf 8634040095779488186420) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 1130500273559961622) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 6051225687487578062860) (lf 1925227) (lf 1925227)) (lf 3473779))) (node (node (node (lf 1409392645) (lf 963872583899070522) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 9150639005135377612858) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 1130522265135022122) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 972859988790345750) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 1053962166686400523) (lf 1140957193) (lf 1140957193)) (node (lf 8120639541) (lf 1080981565830070358) (lf 8120639541) (lf 8120639541)) (node (lf 48934106603593) (lf 1103512764146368586) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227925) (lf 891803991053746214) (lf 3227925) (lf 3227925))) (node (node (lf 50029725442067) (lf 1117021358502264860) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161633475) (lf 1103492968507588616) (lf 14161633475) (lf 14161633475)) (node (lf 6510338129) (lf 7231916385199915925512) (lf 6510338129) (lf 6510338129)) (node (lf 3293515) (lf 999917870841004112) (lf 3293515) (lf 3293515))) (node (node (lf 3825524745) (lf 9150666023434607001652) (lf 3825524745) (lf 3825524745)) (node (lf 14564270217) (lf 1130493676758532122) (lf 14564270217) (lf 14564270217)) (node (lf 15906726117) (lf 7231871351402665394188) (lf 15906726117) (lf 15906726117)) (lf 109955994845195))) (node (node (node (lf 73735) (lf 109960491696200) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 8634058121173113978952) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 1103503966308384816) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 8191183115727181119514) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 136348770959456) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 1026940570264436826) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885015) (lf 6789032397843495747592) (lf 16711885015) (lf 16711885015)) (node (lf 3473693) (lf 828759093828583472) (lf 3473693) (lf 3473693))) (node (node (lf 1279038238836817932) (lf 9150539918246993887276) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 1130494775330652172) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 855758701360300040) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342681)) (node (node (lf 129204361732267) (lf 918834387998048310) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 1130496975964553252) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 8191183108030599725068) (lf 16175194347) (lf 16175194347)) (lf 837764098019508268)))) (node (node (node (node (lf 155659) (lf 98965375418420) (lf 155659) (lf 155659)) (node (lf 130304007577771) (lf 9150639002936354357302) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793800333) (lf 1103478676869480486) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 7969849205141493235732) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 112158642372619) (lf 1663115) (lf 1663115)) (node (lf 99517816152213) (lf 9150611993433217990732) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 1130514569895690302) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 7231979450987862016036) (lf 3162371) (lf 3162371))) (node (node (lf 10256777044238822162438) (lf 1116991671687872540) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11732412989545260630046) (lf 1117018060370149476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956933029675210) (lf 7969669054559328321544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375413) (lf 7969876246530466807864) (lf 3375413) (lf 3375413))) (node (node (lf 8338730055520019054755) (lf 9150422829054728552500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664485213765386246) (lf 1103483073708097556) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040648871) (lf 6272559594774731063308) (lf 16040648871) (lf 16040648871)) (lf 3441003))) (node (node (node (lf 1204363) (lf 100064618610742) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 981886979791339578) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 1130525563401519142) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 8191147084731138834454) (lf 1728691) (lf 1728691))) (node (node (lf 139271) (lf 116556688949259) (lf 139271) (lf 139271)) (node (lf 105015642742935) (lf 9150639019429028773972) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 1130514570432561222) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 828753596270444582) (lf 3244301) (lf 3244301))) (node (node (lf 14563860617) (lf 1080981565829988380) (lf 14563860617) (lf 14563860617)) (node (lf 104466222612656) (lf 1103475376321282056) (lf 104466222612656) (lf 104466222612656)) (node (lf 105785658228184424664186958) (lf 7305658325498614562824) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3195205) (lf 891817185193279550) (lf 3195205) (lf 3195205))) (node (node (lf 1026919682161262724) (lf 8855419039062914973748) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964745) (lf 1103489670912180246) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 6125057699778824273932) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 1026922978950807610) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 7822338331533634011208) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192721) (lf 1130504673351368752) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023639) (lf 6789140494130157486106) (lf 2023639) (lf 2023639))) (node (node (lf 5435957257) (lf 119855828156506) (lf 5435957257) (lf 5435957257)) (node (lf 1515703) (lf 9150611998930776129622) (lf 1515703) (lf 1515703)) (node (lf 66526426882121) (lf 134705073340496) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 972868784883367974) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 136347898544156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734143692867) (lf 1103500665089097736) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876195) (lf 8781442887394336833544) (lf 1876195) (lf 1876195)) (lf 3244369)) (node (node (lf 3825606665) (lf 8043618185729653817398) (lf 3825606665) (lf 3825606665)) (node (lf 58829979623499) (lf 1130504671874973722) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177933) (lf 6789167508031340363788) (lf 16175177933) (lf 16175177933)) (lf 117656804573212))) (node (node (node (lf 1122439) (lf 1080973870792310856) (lf 1122439) (lf 1122439)) (node (lf 12550840499) (lf 1117002666804510792) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1130507972423172152) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 882790194729222170) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 1053967664244621323) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 9150666044325327929434) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885001) (lf 630578719991365640) (lf 16711885001) (lf 16711885001)) (node (lf 3227943) (lf 7305793455477668479024) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 8855464070661142249516) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 1130504670935449612) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789605) (lf 882780299124572168) (lf 15369789605) (lf 15369789605)) (lf 3473755)) (node (node (lf 129205167022243) (lf 8855392018564662329398) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478226456714) (lf 1130504672546062372) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194287) (lf 7969849200743446724620) (lf 16175194287) (lf 16175194287)) (lf 94564442800139)))) (node (node (node (node (lf 548883) (lf 1116991672695062580) (lf 548883) (lf 548883)) (node (lf 103915728511141) (lf 8633977048683239768122) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062962225558880396) (lf 1130507971215212582) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 972858889278717972) (lf 2007267) (lf 2007267))) (node (node (lf 42334217707533) (lf 963886877818667092) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857884217955877012) (lf 1080976069211586636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 1130525565012131902) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 999889283538616356) (lf 3252619) (lf 3252619))) (node (node (lf 14429642899) (lf 1080963973643681820) (lf 14429642899) (lf 14429642899)) (node (lf 12819325111) (lf 1117024657439916144) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956382669815962) (lf 7305604282303086018568) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506485) (lf 8191246182614638837816) (lf 3506485) (lf 3506485))) (node (node (lf 6778429477) (lf 9150485879449511854132) (lf 6778429477) (lf 6778429477)) (node (lf 13893181639) (lf 134700107169812) (lf 13893181639) (lf 13893181639)) (node (lf 2040037) (lf 7231790286609372577804) (lf 2040037) (lf 2040037)) (lf 3162479))) (node (node (node (lf 1597587) (lf 1053942375476805643) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 981886981804605498) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1130500274902138922) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 7969822184643240591382) (lf 2007253) (lf 2007253))) (node (node (lf 647215) (lf 117654187327499) (lf 647215) (lf 647215)) (node (lf 9076653869361651925142) (lf 1117009264277127252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 1103503967784779846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 7453340380972290916390) (lf 3162383) (lf 3162383))) (node (node (lf 1777813) (lf 1053962166686400540) (lf 1777813) (lf 1777813)) (node (lf 5033746499) (lf 1103483072902791176) (lf 5033746499) (lf 5033746499)) (node (lf 105785658223678075989245982) (lf 8191102041038283653128) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211591) (lf 909834882237677636) (lf 3211591) (lf 3211591))) (node (node (lf 10846928735012479320070) (lf 1080962874132398132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 1130514567211335702) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900334283) (lf 7010501415318493364236) (lf 130307900334283) (lf 130307900334283)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 1116994971229945914) (lf 13221568645) (lf 13221568645)) (node (lf 7583703085) (lf 954873078608461896) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461298454544) (lf 1130511270421233712) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8120901689) (lf 7010510430214329516058) (lf 8120901689) (lf 8120901689))) (node (node (lf 1812111379) (lf 125353654517856) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 9150666042126304673878) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769417) (lf 1130525566756962392) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 828755795293700138) (lf 3326231) (lf 3326231))) (node (node (lf 119857170497674) (lf 810742499382820908) (lf 119857170497674) (lf 119857170497674)) (node (lf 55531042086981) (lf 1130534357481406472) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925347) (lf 7453313342881852227592) (lf 1925347) (lf 1925347)) (lf 3473749)) (node (node (lf 32438613270563) (lf 7822320307239519846454) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291179273090748661770) (lf 1130512368456482842) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 7010555458514021908492) (lf 15906480301) (lf 15906480301)) (lf 9328918556))) (node (node (node (lf 4899086345) (lf 109959619084299) (lf 4899086345) (lf 4899086345)) (node (lf 12282388643) (lf 1080973870188331080) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 1130514569493037112) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1810621) (lf 7305658340891777351716) (lf 1810621) (lf 1810621))) (node (node (lf 10182981059645083369476) (lf 1117021358502264843) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227823600260169882) (lf 1117018059967332448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558297154224275530) (lf 6789068426640514777096) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 7969885249331675054128) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 1080958477025542188) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1130512367516958732) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 7969885227341442498568) (lf 15369543845) (lf 15369543845)) (lf 3244383)) (node (node (lf 8633913990596238000266) (lf 8855401025763917086774) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921925) (lf 1103490771363348516) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 6124994653782087483412) (lf 1974385) (lf 1974385)) (lf 1080958476085461003)))) (node (node (node (node (lf 1138821) (lf 837769590141796359) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 9150503897146556252218) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1130512369261789222) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 6789140491931134230550) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 116554675683339) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638441930775) (lf 8855401042256591503444) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 1130512371275055172) (lf 52232775721031) (lf 52232775721031)) (node (lf 3449251) (lf 7305703377987562766374) (lf 3449251) (lf 3449251))) (node (node (lf 1237141) (lf 1080973869248479260) (lf 1237141) (lf 1237141)) (node (lf 105015844192430) (lf 1103464381204840456) (lf 105015844192430) (lf 105015844192430)) (node (lf 121510666338508) (lf 6493992579054663139336) (lf 121510666338508) (lf 121510666338508)) (node (lf 3506491) (lf 972878680488017976) (lf 3506491) (lf 3506491))) (node (node (lf 125906229436579) (lf 7896161325630509187124) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430101703) (lf 1130493676490096662) (lf 14430101703) (lf 14430101703)) (node (lf 2040009) (lf 7969660049559096819724) (lf 2040009) (lf 2040009)) (lf 3342703))) (node (node (node (lf 872488965) (lf 900822189115768890) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 8855464078357723643962) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1130511270018580522) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 8191210135125922136086) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 117656804900950) (lf 1433735) (lf 1433735)) (node (lf 1515577) (lf 8855419057754612645974) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 134703731048522) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293455) (lf 7305793449980110340134) (lf 3293455) (lf 3293455))) (node (node (lf 1777849) (lf 136347495694364) (lf 1777849) (lf 1777849)) (node (lf 15235326147) (lf 1103489669972656136) (lf 15235326147) (lf 15235326147)) (node (lf 14967062734) (lf 7231889363602151653384) (lf 14967062734) (lf 14967062734)) (node (lf 3342663) (lf 999907975236288582) (lf 3342663) (lf 3342663))) (node (node (lf 3825524773) (lf 9150611980239078457396) (lf 3825524773) (lf 3825524773)) (node (lf 14564270279) (lf 1103503964563554326) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023324234301610) (lf 738667310071709708) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 117656804573195))) (node (node (node (lf 11074183301) (lf 954873081225707592) (lf 11074183301) (lf 11074183301)) (node (lf 16174686383) (lf 963880277863219272) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 1130514568956166192) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 6789194537325686030362) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013707411) (lf 131948912312331) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1080983764853325914) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441764553) (lf 5460866824533992112136) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277083) (lf 8781650071668893925418) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 900814489917128748) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 1130485979237498892) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442787) (lf 8781478916191355863048) (lf 15772442787) (lf 15772442787)) (lf 3424599)) (node (node (lf 90068884478223274941366282) (lf 7896125297933001785398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 1130525562596212762) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 7231952416195958210572) (lf 69826438324303) (lf 69826438324303)) (lf 136348770959388))) (node (node (node (lf 1138699) (lf 112156629106699) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 8043744298613848326220) (lf 1482805) (lf 1482805)) (node (lf 1531272257522515988) (lf 1103503966845255736) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523604031) (lf 7010555471708161441828) (lf 8523604031) (lf 8523604031))) (node (node (lf 12147925125) (lf 1117024658043895920) (lf 12147925125) (lf 12147925125)) (node (lf 1548469) (lf 128651317035104) (lf 1548469) (lf 1548469)) (node (lf 12765570287405265141786) (lf 7969660047360073564168) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 7305766438277950718008) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 7822239241346715402292) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 1130525561656688652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859751) (lf 972852292208951304) (lf 1859751) (lf 1859751)) (lf 3514795)) (node (node (lf 26941055131661) (lf 8634058111277509328950) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104516) (lf 134701180911652) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7583965233) (lf 7969759133148945661972) (lf 7583965233) (lf 7583965233)) (lf 94567329153068))))))
set_option maxRecDepth 524288 in
private def p27907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3747d5502985aa06a237bc7b30ded409e331866118863de462050258f561bba811c10b1745408606680c91635407e0de81c516511a963d586a4a03b198c3308b491ef22d1280dc427184d406603480b90d36044a80bc13b1659405606880b8a0271ee438d50119ef232ca807c13b16611ab63da86aca01b1a0c523500b99663f046684fc98c223f243c0467b8cf62bb2804c7b50df13f0621d8fc0a00f1adc3d986aaa007022402880a49ff31aec05c4ff586663fbe05c838d0d763fae3d587389fc301ac0368c1e9fb70cdc25283929f83198c7bb4b6f806a07e25b4cc5f1ef2316a386c08b1f8109667bc8cb8836709647ed81b3049a320c332870d186e2da4118808101920c7c14d82af17462db45b78b9f1f8a3fd25cfc0690d212dbe2138c4496db034c06c8fab17951c365b68c8304b20c947ed824d00e6199418f829b055e2e7c5b78b5f0e1a07f45b1817d1fc2073c58d470d80d208dc0428feb16f60344213870c9fd705a47e28b60973f3fac5d58073200607245cf817d1fc301547f04feb80e63fbc7f54ff3a016109c5a64fef819207fc11b80850cca198c7f780c50fda1f9c0a487c09fdf03640b48069083e1a427f5cfeb1f8a2f3a7f5c0731f8a073c7f98b25178e05f402a900896db320c12c824d0cca2db418f829b055e2e9c0348237010a318c06584271f8a2f347fb8fdf81b21a4234bc6970da2042a7d9c0690215096612680731fbe05f47f582588d231a4405c470b8f561b4234dc6d10f561aea348c69b0d7909661268fdf02fa016c0448fb300e6320c332831f018a0a6c157841f1f8a3fe40fd8ffd200e402412c8c37174e08dc03480d91fc22cd408586d10d2e1aec05c80cf18c50966118841f02fa01cc7f0900300d2403406681cf01721adc348870b1fde0962806c069083e402e1188ffb169a1c3605c85fd0d7e1a7612c869d0e1940265e78bcd039e3f8459250079fee3f848018169200b2f3c0e78b24a0072eac0e78b20a0033ffc5ef817117353ffe0b4816d17813f8633586290c2a3f827fec083010a2f2a7fdc0d1019a2d327fcc17d00b619ac31486151f7a0a540d44ff7979a05a45d34ff5979605a45d14fbd81123ef27f4c7b30d993f7e1268665063e0a9c7ef80511fd13fce5e781c917993efe7df86a09fe312940894fef8bfa31ea7f6c24d00e63fae15381ba8dbf1e6c36f4fe99fd22fac5f781cf16513fa67f48b35039a313a7f4c1cb03922ce27efc66b0cce09340448fb3044202927d9c6650cc23fa2641c66b0cce19943308fb31fbe02246418fcf049a0c9c1108fe9830a07e27e7cc83181230cc0de8fce8d371a6c369810a9fcf107c0624fe383760a6c0854c839fbe3ecc10c8c6d1fc630cc0e281c316ae04ec6414fe39fbe3ecc10c8c6d00e609340be81bb054e320c0e78fe316ad3f960b4810a9fc73f7c02d813b00de19ac314861502fa3f8603e8133052a16640d746ed8f661bb27efcfb3064e3f6a7eec7b50db53f6e33586670cca19841118227011a09247ecc17f03f13ece7d981b318960c9c63681ff170202240fe8c091faf016c0524fd5886e14fa39ac7b30e693f4e211806d02da02e435b86bb0d221a5c3a6873908a2148c1c54fd18f6a1ae27e6c6d30f361bc27e5c7b50d893ece3328fcd1f660b247e5831e9f673f341918c6d1f6619940d58c09037a30cc7e582a7063d3f367d98c831f9a06ac60481c91f9f0c9c6364fcd99063ecc33586650c52187430a8293052a017c0d6817d1f9630cc18f82b9038e04845ab4fcb9f6609341218c3318da070c0de8c8318120b540d54fc98f721e8a0d9c6650cc202340d94f63811e3d8a7e3c69d0de53f0633286631f8106ce12481f4835706ac01181b29f8b19943318fc3811605627e0c0e302b93efe3d986b69f7b01640524fbb8cc61984217842b1f7332f47bc8cc89f6f01cc1268fb582fa06ea7d9c5971f633eb43418faf8d1625b27d6c9790d0e25aa7d5c6650cc63ea6045815c9f4f12ec25e8fa5887614fa7d1c43b0a853e8631b83690a3a124a7c9cf930e3506260c381890c613e7e08c82b88e231edc3884f9d8c7209b414a4f9b818615027ccc64d0c660b4432f4f979ed200ea7cac63304de0b6414a4f938f721c3a7c8c63704de040c14a47698dca1d563d787548dc71da43dc86e29f1f0b8c3b8877f0e3d1d7e3dc87688d3f129c1e7875f09ee1a7c3b64f8d8dca1c4e3d787129f17097c0624f89849207c27c3c24703e53e1628e85d306e2104a231c45d08c60d6400d872d0f661a3a7c1c5c90a360f8c2094f81898e3dfe22d847c9efb06040bf82f49ef70bc417a808d02fe09240f9421182fe08440f844bf868212fa7bcc08f086a0d041f942f58cca0bd27bbc4b50a753dd618086789ee701d432783a080030024002800108460eac251838b021a1cec7b8c79b0da53dbe2be85870c613db617d826f05253dae05e80c100753da60c081830c613d9e03a843507413d96047866116a63d8e21b83f29ec309147afc43f018911de07084768eeb1ecc3ba4f5d8cc219945244f5b80de01f27acc06f078a01f27abc7350f661d3225fc08f086a0faa25cc4bf0c4212e27aacb4909ea2d4a7a9c1a7033e00ea7a8c18503e11e0e3db87829e9f3d3c55384c9158d3d3e26684d3153d3d36234846b00753d2e291845f09ed3d26223844b1511) (q (ReplayFast.packedGroup 6 0x234832c76b2125009e01390ab192e0c9c1928c691fa7073c6404027804e020c331866120ca023c21c83ef07e60fd419890b3045209446498fd320f142ce3309065011e198c858c43921370fcc01680c4a0cb009c27a8c8f064e0c9462f81cf18ed009e27a86630cc2199416f909b0056009c01680bf018207e483250afa0560c7c856c2af185e071c64050ab8cc2199416f8c49011a1dac12590a983f230bc0bf81c11809429e04784390189429621c90a380e20312850c665191e0944815831f18ee0abc0e38c22a13b0944062509b89ea198433282df213641dc046876b049607e40bf909d213f19940468661049607e401c866308720fca84ed0911845426e16f909589ea198c3309099011e10e41f783f307ea0cc484a9097018a092c62250998cc21994621808d0ed6092c849509781063f4e06783ad1fa5425611480c4a12707e4611817f212307045fe508f97063112846c58f1965422e64b90898cf6323a842cbc3210a326a843cbb31882322c842c0d905be0542841c00900f1412e340904a8d831b0405c467d85be1984332867ca1032f0427a8bb6a0ff2f0c2168bb6a0fb1eac34a5075a09241d283dc68106213ee633186611f7141e633186611916325c7bc84f5191d41de81384f5189141d661e8237193541ce252810ca0e30fd42284a2d8c4e148430e83850982198c3328a37145a13d4837c4a5176d41b6419903317c10f6e2d583daa09308d4824506b97aa01141d48078a0d31274833c0d9021941961f98c4294931a943a7467d8b5619f45245063846a0b7c00b801902a20f4c0f150619ef2331282fc4a52031417635b80b8a0b741341178c3ca0b3160c62d5057a0ae08ec11e8c16a0af30cc11c8c9a84b3096466250558d020b7c18850538b5628c233dc5ab0cf51ede61c8b0917dd1e963db87a50c2141460bd82df03f60772827c49d0a7930266258b091811413611a822b18a5412e2d58cc4a09308f46255047987a0a7c61c5035991e0a7c63b4fbb88663eea818c79b0e49403662982a3174d3f4600d80b91fa21a4a7ecc77b0dfd2fae330866517d630dc0468fd8a00b40145f04b0982fe2c22802c2df18951cc63d587309fdb1ca439f4fbf81121984332820d03e93ed680380b89f57016c109817f03513d7635c80b8989f30dc16f8c52970702343b54b098cc21994046820b03ed2bb60be8fec95ab019c063809d00f22ac635286ae942303640854a0785be07724f6c68b14e1271622f852309f1270e2918af8935b01cc17149a7810a0772419cfc502b11dae33086650ed505660ac8bcd10662e0c09a81332009056619381590c5218744d382cf056d269e419811f1705251e3a888358e521ad2359c6ff0ef61aca419c159059e05645e78833058e251c41a498d811208647eb4947979e18a430e813d02562c9415b81cf064e2f3241ac0ef0cd2185430e86610c4e125432f8aaf01e2251a419c0ef0c5219ac30a82950cc220cc4e18683138920ce3318661135a271430a861d0cbe139c4d3853d0a562f7a3b5c185048e07e237ac2410375056e3d086f482b320cc41a81591f8a2e0a0acc6610ed6056c18488fd0cc619940ac876b02b60c2441a898d0cd21854330862712920b5409f89c5092a03c4558498d8cd618543148661052a2f3c16089c491f718743138837898204ac25b4833906a1dac0ad86630cc219944198a11106e27fc41c830b061a23ec0ac8a07170614940208bdf0a7e107c21d8bdd17ae033c1d6898781723efc03c48fb91f6198441c86630cca056459248fb8cc220e441a866b0cd2185433186290cca189c09d813d122a056414a84951706261c07889ec906b198c3328835011640d241ac15b060a19ac41a8135065d20d60ad8133164a1dac41a88fb038e07344c648fb826a2f3a41ac66111f60c2441a498d978e0b8c5e4476b8ed62b545cd811f13192b56330866510a2198c0ac498d8cca198433586150c522b544c682d505292b563b586610cca27447ae82c115aa2eaa3b5c6610cca27447ae885102b60a7c56a86630cca05645e742e384823ed20adc6610cca0b8c7ae89d102b61dac5768b0918dd2bb657682e3161319843328f5d15ab0b6c806415b85c619ac30a862905aa0a540ad8aed17a5056e332866110a2198c0ad42e385c619845088687140d0b8e171866b0c2a198c314866515aa2bb45e98c6f01161dac0ae80dd05292bb63328327063e09347e2903117992b5619289b59f8a2f4a0adc0f902b51dae33082c10d0e26d238dc7b70ed50b8e135866115aa2c541628aed138a0b8c38d87b90e1e0a0c0cb8b090d1216545894aed85aa19ac30a86291f552b5633088fd0cc62bb4135866b0c2a18a430e8665189e0afc160865f138a139c14a8ad50a7a2bfc07c852302b62f7a7d5cbcf1f560a52627c6610cd61854314866505c61c6c3dc870f05b631bc5e78fab063e0a541268243138a305462781bd0505411608f82b6a0871afc05c504197a61c345d64bab97561c345e747538f6e1d4a81fc269050940f613482e2a07717f4522503984d20a0a81bcc8f085a326a5c8c08b0cc619940208b91206b03740ad46c58d8a1ed43515033979616ac5ec50319792070c5e74f559eaa2c92817cc81038630ba816c22b045a30327f8c43f0a7d2db60348c4918822db40b88ff0a0571994154831e9f57) (ReplayFast.packedGroup 6 0x1ecc355808300ce2ff45b18337007e051e0a3809ca05f08f4041816b00ce02e435d87ab0e72198c6218c0d212631047e0843b205e2e8a849d0bb1889419601383cd189602343b58c33181242ba817c54301b20a8c24e90189813312c046876b186607046045001a00232bc2108cb2a00310a42118cc0994f08bc11c8c10879b198c7f8407781b20a8c80c4027804e01dc1e68ca71fbe325c193832518d206cc8174fdf9fbe020c0b586610cc63de48008cdd197210c411b806701721adc3d986a10d761eac39c8cdd197210c403390830719329e03b83cd1892023c3b58c2f20ca329a800c6610cc63de48008cb8a0cb023c11f90a0a0030eb466843cd80ee0f347efc0cf19a13efe11f8fbe879b009c03b8cdd198a10b4041814300ce19941e68c9720ca312411b9093185e093418f829b055e40047ef9080a12701dc1938ca6a0cb1984332808d0ed6092485443cd804e01dc66e83cd170619f462443cd804e01dc66e842d010605ac033823d01721ae43da86f9185e0f3462485ab05be05ec0f143cd80ee30bc0138cdd085a020c0b58067047a02e41e68ca7838a31a21e6c08d0d721ed434986b70f661aac03b808300ce1984332823f1f7e07d40fc8b7f03f605d401f83119eae02741e68147828e006a03bc027194e424c83280770622033c8598c928623424c0138ca720ca01dc64d82371f7605b4041806701721adc35d87b30f561d3439c8311036641e48388c928623009c7dd9093194e01dc1888c9aa16f28445dd5071875a023c03386630cc241c2188c08302da08dc188907b864e324a188c6610cc63de485c806701721adc3d9874d0d761eac39c808f0cc619841d685f908ae114c29183f507160cc41f8407782da020c16f82350cc2198c7bc907b019e33543408cb300ee1ce43d58723062101de7dd80670cca01dc1c88523147941ee11a8fbb00ce02e435e879b0e4a41ec85b5071a17a0e44198852320e20fc285bcfbb046a019c05c86bd0f361c9435d87ab0e721adc3d9874d0cc2198c7bc8cbd19aa42dc18850c1819a033c649832718c542e61938c8aa16f019c1d6808f0cc6198429585250716114419883f507e1424e013909320ca2e0c61e90b3864e06ca84bcc17038a314a815c61d2055326e6418c9aa127329c04786630cc2424c061822907de0fcc1fa833120ca2e0c84b50af838a31b284bd077212e3112849c027212641945c18c451f76020c0b68067209202e435f877b0f3a312c34085f90bc5424e06680c7019e31146318fbf16f54196013861d0cc2198c653902b9ef218942c94f57807e0282653c02709ea3eec0b6808300ce33040678ca7045202e435e879b0e4a3d5c621902b191e09341218a209eaf02ec3b5823f1441329e27a8cc1019e009c6648fbb02da020c0338665194e4194621823701721aec35e87ab0f361b443928f5700e6424c647831f053642da849ccc90cca0b7c340885b01893d5e6118f5720aa323a832c6610cca424a653c4f51982033c0138cc91f7605b404180670cca11041c28ca7188608dc05c86bb0d7a1eac3cd86d10e4a40ac83c831f0536415485b8c22a0ab071c0e28c770646317a815c4f519923d5e0b6823720a9329e05e84f50cc2199483240278cc61984013902b011e3de421c83ef07e632e41fa83310676329c1d48cd1215e108c06786610bea17dc2298f57217940ae013902b215f091412790bea057009c6688665205642cc62490b902d63ffc8578c96a17f31a40e28c2ea173009c66286652182325c18f90b9217e42ee2108067066e42ea860c421019e020c033823501721ae435d87b50f561b6c37c873920c642f485fc583197142f603390bb875a0e32859c6610cca0234856c1f900560312815c027198a334433280bd087a32e48598c97063e428462490bb1ffe40ac85650bb8cca0c7c1d68027198a0cdc2108067071a42e614d8cc50842033c04180670e721cec3d5879b0d761b4c05c8233185e42de1578a11210142ce013843d19720eb419b80bd0842033c041806702d6428462482351fdd428633086650ed642a2013c027049e091411480c3017613d4331866114423de41f783f307ea0cc485050b18e9a114a850d0a12157309c853c1c518c5428684b909b983e28b60e28c5a944328b462f40278cc619840138a21212b023c84d4a21944213d4647832718be1614516c1c51845009e0138a2109ea18743328627087a10e465790a10982420451684a50a4a28a2510c6630cc2288404790b09443425411a90a709ea05b4013808300ce19848408cc101b2033c21280b90d6e1ae435d87b30f6a1eac3a686db0df21ce4377814d144217d42fb90b9195e163c61182a302f606da510ccc1084a033c05e843d195e0eb48598a2103b9425627a86630cc242ac84a808f087200b41f950a780e2009c84a8235214e13d40b6808300ce198466080cf084a02e435b86bb0f661eac3a68739216e17d42fb90b90b0632ba85cc425019e019c1d684570a460e4285bc08309ea3304067816d00ce109405c86bb0f561ce435c87b50df21b6c35b87b30e9a1a8405e843d195e0eb485981dd1442053485ac00500f142ce033801907192886334866703f6288405280ab00ba104a510ccc1084a19a4333866508322de404d8a210a4a114284ac4f52156427c84a9026a15719843328c432127))) (q (q (ReplayFast.packedGroup 6 0x4364340853314d615145fc9027188e0f541dc83f7187d233e3318665197232f43408a37119e0b7c6208bf9847e2fe2831c2df109603125fcc08d018919ee39f80270106019c3318661017a030c20f8bf9192e322c0b68f79087a323c82b8c9b01721adc35c87b30f6a1aac3a190510012418c33d8c3ca0c719843328fbf03ea2dcc0fd83f9014141461ed83d5187a0fe47df8b72990f19843318f79191e19a43338331066a321c0e08bf3077615dc031898d08320df25fcc41f0e7e009c04180670cc61984332816b20a2415c05c86b90d7a1ed43cd87430ef22fe47bc90991956418c86d82df07b628dc86ec6811989436e33486630cce43643408533088a0f5454290271f7e106286cccc518920f547df83f916fd418e39f8067004e414420f808302d6415c05c86b90f6a1b6c35e879b0ef2436400b815105be071c0e0832d0f6d32ae35c87b50df21b6c0b580831f7230248318caaa1b305ac20f8c2f218230ca84cc6610cc63de435e879b0ef21ae43da874302d6107c013908319564264860c6812143151c2995099883e030c05e802701064262655c6b90f6a1d0c20f80bd004e020c7dc83d507ea0fdc1fc8cab170201740535099a14233141ed8c488a6f1a0429b50838d6e1ecc350906897f3009c33186651972307c65e8681146e0b7c5fc505182d6107c06180bd010619843328439087a32bc60f823901721adc35c87b30f6a1aac36d86f90e86327c1ea800920c62dde6208fbf03ea2ddc0fd80a0993f08e405e808307ea0fdc1fc8c9f16ee3efc02e8c4120a202a2615c16b0106418c5fccc4103822c245fc473f8c4a18741c2873f1442164a5b3cc0d1f7e2d9a39fc3850c4a187439f8c97182e05b42c98423004e020c0338439191e0cdc85d87370e721ed43d587430d760f5405c83f904662e865b98fbf18791cfe1d684230106019c0b5873f20ae420a50bc079001242f241ac067142d1cfe0b584230106019c39f8835017208e461784a5093e2e840958c2a906b10e421186b90d761ed43d586db0e72051c85e473f887205ac06180bd075a108c04180670cc2199486080b9046a08e484c8c0d066e3efc0fa838b16ce07ec39f83f9106a3d5a860c0670d721aec3da87ab0db61ce41c5814782d6009c0418017066e054416f9098804f051c8608026a17302e434d810ca0b3160c85c9058942f01e4004838a804f198c0138a170a7d42a6157831e948b10c43318543093a019c5228331066e435c8548390a1af198c33090cd811e0fca522c4310cc6150c24e80670725285e0a38027087610fc50b8c8b148a316c0d990b9838a307a522c147004e10ec85c8a17828e009c21f8a171926291463181b3218f07146134a45828e41ec50bc147004e10fc64d8437083e020c03386670cc219941d690c7046e285c30290cd0366323c62985ab0bfa2914589814b01721adc3d9874d21ab1a1c22b4311875a019c1884a17828e009c21b90d721aa051c013843f1936431c11b80c3010616ac3328661075a285c85d859d0e6e098c3da81fb0df2078286ac027086e051c86a90d7864e323a86ac41f0106051c013843f1936431c11b8067029602e435d87ab0e720eb4188c663066e0c42863c027087e051c86390cd170606cc61e50d3846208ec60850d1986e433e0e28c0ca18f051c8668b83218d433601390cb887e10ec864c6250c3a164a863c327187928b601f833707f2027c35787ab0e7228b2862c43b1965051e0138663028e14fa859c073048203120a3c027086e051a7eacb7b1f7e31120a3c147019e031c066802720ca33046318b7b1f7e19f46224147804e198c7ea8146a14f0ecc2284147804e051c7d2c663083e14fa510c661214d051e0a3823502d6009c04180670cc602e435d87ab0da22884859867d195e3f0421d8fa5176d42ce51090b2a187198c29f50b38cc6009c855853ea017402c5dd407782d6020c03b50af8cc2424a855c43b087e32f2854c3ad198128860a38235144219f466083ad010605ac033908381721aec3d587390d6e1ecc35090bd20d3019c8414a21944241a42c28cc8944342a45108147046a020c0b5806701721aec3d587390d721ed437c86db004e418c51690aaa153009c3309069199210fc853c245212718042fa5069828e08d4041816b00ce02e435d87ab0e721ae43da86f90db6009c8318a2d00ce198c8328543093a0e4a832c43f19a928b603386631459051e01381470cc63f520a3d065028e109c2168cc0828f419411e816b004e020c033866301721aec3d587390da2051c5c18c43209e31047e0843b1f4a2e8a827c3371706019c3318c45145b0eb4188d04f0715051e832823d02d6009c81781470622009c0b5823d0106019c05c86bb0f561b44516900d80ce198c60f8fc108762e847d2d0690a852ff6033900d02222e9a516c6631f4a28b2188c23d02d62884041806701721aec3d587390cc60cdc1888c1117fa030c2a1849d07160eb46134bfd811a198433281f902fe2f960e58be48623019c05c86bb0f561ce485d90a6828f023404180670172009c3308665047e2c247df81f503f207ec0ba814716c60c446574b638cc63e92188c6b90f6a1a4c35b87b30d56020c0338bf916ee010c18841478106019c05c86b90f6a1a4c35b87b30d562d8c02181c118462d9c19b814696c71ae43da86930d6e) (ReplayFast.packedGroup 6 0x42a47ff41db887210fc5f28b8301860eb41c28145004e019c331861d0cc219943138311063e0a6c15382af09822db4517822b174e2af40ed8a26945f0eb40a2808300ce02e435d87ab0e721b445178ba71fa6327c8374ba798d212945d34b6d870a31246218ba3066e2db425286d71fda0e2a188c439028a020c0338fa5209a0c427d2c43917ca2e0c0a2808300ce30f461b822f06212f961c286250c3a2f942c94caba0ae434c7e74c09838a30ca5f2c145087e2f940b690be97cb05145f281d3181240b41198c109813302421c8c9f20aa308a64fc08300ce320e05c86bb0f561ce485d4be58cca030c05e81450106198486881f902fe327c641822d17c9320e06181451905327e21c806701721aec3d58739193e071485d8c22993f030c641cc1117d707045f54c098872051484b8a2d828a020c0338ca70623051c05c41458622051420f8537145a42347dd87b6945b14dc20f842f0f6f198c29f8cd0828b05143db816b20f51ede0a2831104822e0c04180670cca1edc516831f05360abc8468c83188a08dc05c86bb0f561b4403390b6945b1edc0a283111706009c516908d19263e9462286630cca3022516d0c5145a31146238c93199a321e331866505be1a0451b4c4799aa28b621e8cb28f6f0c9c0a2831104822e0c0418067145a42bc83a80b91926327c1888241028a28b485780270cc619943db8c0985be28dc3408cd4945b05141888b830106019c5168c2b20ea02e464986b90f6a1d0c0a28c2b06222e0c01380831812321c21b9065187e3302615c43f19a128b60a28c93004e198c3328b770f6f05148478310828b0c441208073004e020c33186650f6e30ac0b58169064e233c5d680c50a8612d4044808f1096322c5b98c8f028a28b2615c3270f6e0c446158c4719563e9464b8b6319153e965c180270cc614fc6664cdb893a019c62084b520ce2e8a666c6630cc2199465c8c4919ba3de416f9053198932ae2c790c31971311e1888c2b1706009c33186611956311c61e8c9b19163de48444cab8f6e0c441208b8300e6009c33186650b1e322c8318c40993f1ae43da874306222e0c331853f190f009c0418cdd18923f7c61f8cc4988f1edc1888241170601cc01381430cc61994062884b11a61a04802487d87f221f23dbc3270f6d30fe19b83da945f0e2c00b833702262eda49bc6630cca28dc5178527144d1ede49b87b702d6233c21d8c8a8f6f24dc1888b830f6e009c3318661187e30f46458c9b1ef210ec8454c3f86222e0c3db90750106019c05c86bd0f361de449b80270cc619843328cab218230fc16f8a310b56162c65c8437195d30fe624843b188124de3db83111706009c33186610cca30ac0b588cf187a326c21b8c8f0b5628c40a2893698570c445c187b7148b41d45224c099706312421b86bb0f561ce45c1904f188529160418067142f02e435d87ab0e721adc3d986a1075a285a467c16b02da325a3dbc5850621051e35d87ab0e721ae43da86db217642f40a38c8e8a6f107c21190c30f6d0c46193831119260c4401386630c5218743308537083e233c5108a4519663de47e082bd20fe335480d82a31406177c4ff4a4588623352467c41f0cc619845228fbb19ba10c42169061119d291620f8a208a6f05ac188808300ce14dc8658a2120ae02e435d87ab0e721b4466a8a45201a14dc18890cb02d6020c0338a2120ae02e435d87ab0e72335452286630a8612742908077201514de18885371442009c33186610cca43247bc8cd518120b7c518904b146d30266688075004e198c34088d3018a08fc62245378622009c33186650a6e33446138cd50d0228dc16f8c45161207046004b7785be19fc51b453782d60c440418067087210f46608cd1184e32cc19b823901721aec3d587391fb60e345dd83af02563332188c5371f4a0c4429b86630a7e009c041843b087e10dc6458c9b191e0cdc85d90510e7f1cdc33dc7b50e850c46188841f0846109c2108a211f710c4629b8663062214fa1f7c08f07dd0c460b585370106019c21d843f086e415c05c86bb0f561ce433d8c1f0622308a33dc08302d6019c05c86b90f6a1d0c37c86b70f661aac21b843b018602f401386610cca19ec1d690ab195e327c1ec83d50b5600245bb467b810605ac03380b90d721ed43a186f90db610fc21d8437004e19ec6578c9f18560f5233dc08302d6019c05c86b90f6a1b6c35b87b30d42009c85a808302d6019c05c86bb0f561ce4604902f161242ec8484537804e020c03386630cc21cfc33d87b70a6e325c60b8c8b02da3de46478a2120ae326c05c86b90f6a1d0c64390508f6f198c33084250842096229bc67b0e7e009c33186651442415c46780750a6e30bc6198681146e234c16f8c0d047e031229bc6610cc63de4041816b00ce02e435c87b50e86009c3328c3f076e14dc3db82df146e311c0b58083004e1ae43da86db210a04ac66d47b78d7a1e6c3bc86b90f6a1d0c0b580270106436c6044537874601d4041816b00ce02e435e879b0ef21aec3d586ef0d721ed436d80270662005c00c83a102a2127416f81b700ee302414e81c10a6e1edc66b8131178130fe35c87b50db61adc3d986a102d6009c0418067210630fc85ac2df213342d40a84c4787b6437261fc6610cc63de403a86bd0f361de435c87b50e8605ac01380831812)) (q (ReplayFast.packedGroup 6 0x3304386815d010e2eec26080d3094a2b0c513830b146528de013843f04b210f420f80c1017a212412280670cc619943db8bd7010a08d4386815d01722ecc06986bb0f561b440858a450546307a517c027087e096421e8439083e02f43a18849048a198c30e86650c4e28bc29b8bd9198a021411a870d02ba2edc26080d3094a2b0c5138a3386124062517ca2f1706009c21f8259083e02f442480670cc61994519870d02ba034c85d81450e7608d43cd8c4917461b4c8394a33945e2e0c013843f04b2107c4248bcb046a0512517c027087e096421c841f017a212412286630cca28cc611853717b2331411c8085145d28ce013843f04b2107c05e82450cc619843328a3302ba00d40fc8a37046a299e11c8c0c946f21240a24a33804e10fc12c841f10922f2411c81448e87009c4da8661048a21243a190929093009c0678fc517b91d0e013843f04b210f421c841f018202f43a18235010a019c331866501721aec3d586d11092291451b8bdd18561c340ae8a331775291601380670cc619945eb870d02ba2ecc01a80d302160a6c37a4a37804e019c3318665028a2f64662870d02ba2edc519c0d320e521263a18085046a009c21f8259083e019c05c86b90f6a1a4c21e8439017a28dc5198849198128de04280271066019c331866517ae307c657815d02f60f4c06980dd003601045ca4a33804e10fc12c8439083e02f43318665028a2f646628c23145f1c340ae8bb701a60a8c82f4743804e1d0c5c18fc5179523ee39a86a08a67009c33186610cca2f4c61e808b0a651d0e51088fb048a009c05e8439087e10f43a187b70a6e096411c884891f7031c0678fd49093021c20f802700ce02e435d87ab0e7205145ee8c2b0e1a3f6c5dd47b7804e198c330866517ae14cc6204743804e198c3308665179214cc6064537804e198c330866517b2310c299cb6f02b909660b7817317821c345ef414580ce021c6414027828a03340678c63064e009c0a280cd018e033c12c86630cc219946318c9319aa3f5416f8c87146233442d58cc1086e1eda12cc145019e031c06680270cc619946318c9316f63f5412282df01122124062843f087a30ac01388fb126d05163a18144828f198c3308258828b05140a386630cc23354218842d07b732cc7bc8cc0828b051429985370e8606cc1ed476b9ef2164a3a1c1470ed6161461346db893a150a29bc1470e86020c0338533028a14dc5c1905b01721ae43da86f90db6423c6498147004e020c331866505be212c0a8801501ae07740fd81ff03fa2e645bd8c0100be02923b5c1c50a651d0e0b58c928a6f14cc0a390c68a67051c0a28c62828f14dc0a3431185be0a8c4e741db8cc619845b44147828a076c18881b3028e0f6e0e781c5064a30520a3c147028a076c18881b31f9e426c65586670c0a020c0a1806718220f6c05c816d1fee3f0463443db8d721ed43a183db186e09245f543db8cc2198c7bc8c5f004e020c2d583db07b22ba419a844718ae0eec5334311828a199c0ed8605028e009c04180670cc61994299876b06222e0c83a8a4502d602e435d87ab0da228bc2fe86bf1466333416f8cdb0a8528be0ed8311170641d40418067004e051c0a286670c0a14cc522816b01721ae43da86f90db6050c51b43118ed6076c33190c9145e05ac0b48311119d28be2998b6d03b6415c041806701721aec3d586d10a6605143338605028e009c51786bf038a40346174a2f83b63024299476b8a66051433381db0c0a051c013876b170641d4522816b145d291633186611936322c61e85fd1ef22af2517c08300ce02e435e879b0ef21ae43da86f90db62e0c0a2866703b618140a38027028628bc21d8ccd218228de6259005146d28be3318665197a31042fe82df14651dae2998b6d004e076c0a286670c0a432421d81c5186630bc35fc6630bfa1a045784533828a199c0ed8605028e009c04180670cc619846298c5b18da28bc0b58f79047a02343b58c5f0172304435d87ab0da2291435f853318d11afe3318543096a12745fe453382d6020c033823d01721afc3bd879d0d7a1e6c3bc86b90f6a1d0c35b87b30d42009c34085330bc6112c224906907a929160a2808d0ed630440e980c317d5076e2c281da86233ddc5d641db828a41640a3c1450c4a18741c2814703b606cc2c941db83b6198c188814714d22e0c5224a69828e28b61c290c8828f076c1d680270cc619840a382510bea16742cd8a6b0d0629a20a3c1db0b0a198c0a383118a7e233a0a3c3ad028a020c0338147209a02e435b86b90f661ed435086db062228b416f8b6d838a305a516c0270106019c84c43118106019c0a2904d01721ae43da86db0d6e1ecc35081d3004e313c84c4147828a0c440a38ca7045a305a0a3c3110106019c05c90cf213e051a188c14518a630dc84f8a2c83b7051401386630cce19845f28b8303b606cc3028a2f062205ac4678c9b187a10dc2fe8abd991e16ac5744311804e05145f28b8303b606cc3338605145e41d41d6808300ce198c05c86b70d721aec3d987b50f561d3436d86f90e720c4451b82df193617f486a8af0946f009c04186630cca0544519801504ae0772517c6630cc219946278c6d146228dc2ee8a328623199c3028663187a30dc62585fd15e21a0462490bb086e310a0edcbe50186199421f81db119e) (ReplayFast.packedGroup 6 0x1aba1edc6670cd21064331866521022eec5af83f9143a2a1418489e087a7009c12c8b4887a300d401586290c3a189c09682b5023a04bc25b4259804e2cb45a68b29163608e402483f9019605667da80a0807b189430e803d00ee41b40b58169119e024e22a8bac80ef01dc5e9814704b101de0a388ce807b3ff401386290c3a0fcc15e815920da110434d803d167a323c60b8c9b175a16ac34b86630cc219944e889ff0292245201ec6290c3a0af41ed86630cca0b7c01e8c23176e3324035817b01b20a8c4ea8681198a06dc21d85430de612743bd86d5022500f6314861d057a0f6c1c2803d0a6e0a8c33e8bc2807b0b7c33186610cca207c41189cf13a20f4427a87b70b560f4c06c8c3319ba42ac0bd8543093a01dc08986d30f361a6437e801b03ba00f404981fb014a2e0234dc15921911a5e150813b18dd14de33e8c328883056483686290c3a0fcc15e8c3d181a2e8c62582a321920e145b18663189241dc188c68114050566314861d07e60af401386690cce0914188815917a62f645928bc917362f7403782a3088210f406280890a6e1d0a220cbc917360a8c30e8627028e2f5c2608bdf094a19fc4fd431187e611041888075070a10f45b182450c52187415e86690cc6199c062808908321a5c6479079192621f45b946978cc6198433282df1046212c428884321020f3c1518c22862318a430e82bd0cc6189c0a384c106221a5c6478c171916325c5d684a509ea27cc150832d18dd1a5e313861d028e130433282df0d2e420434d8c23195e331415184a513991a6e313861d0982199484084f5185e32e415189cd094604f466b46978cc619944e78937185e0a8c5e043118c52187415e80270cc619945968b21167a3d541884441848a18a430e82bd004e19a433186670cc22cc461e8c43181a2e8c03782a3088210f40628089107220b429bc419079e209a220cba30cc6187431381471882130462484a509ea27ca1f9c3f3088241b40938533804e198c312861d0cc2199459e8b4916ae0b7c2d58a311eaa11567e08592888328840138441024e2c92220c43f004e1154220812716a511560138127169111061f9812709ea009c331866516ee2cf21f9c027024e2cc21edc3db046a08cc60b43db94ce30f2185cc23053a31da0edc79b0d91051e21f8a20804f3f140a381db0cca093418f82a7004e2f3c18581cf17990c2e193814683b73f142998147004e18a430e866504860c7c19182b902121c345d581c71791057603380b900ce1aec3d586d11fc5051e01389b50616009c220869b17060f6c2c285370cc2198c7bc808f0796009c033861d0cce199431386971f72076c5eb9027019a1c340ae8085006e0fcc1f8841f086e0fd405c8cb30c0a051c26086b70bfa1afc34087b315b21d3429184548d2f20cc7e286968e7317f42294697804e019c3318bcd17363ff45f080cd086202e435b86bb0f661eac3a687390d2e435c198833b17aa0ea41c5849d094a150c5ef4833804e019c3868bcd1ffa2f84066843101721adc35d87b30f561a843a687390d2e435c19d906a8d2f009c5f08431179a0334333843717ba18145ef90710d7d14de12c84370d2d110629b869b17063f1422047b7945a2f0a3bccc5f186e16ac636469b86163f1429945379f8a14da34bc0270cc614fc12c45378b0a0c2c299c027179a009c0e28bc887b7413482d8c368617009c41980670cc61984332830b07b62f4c8208c9b011605745c880370a66021411b85ab191e3de41f98c8b083e10dc4248c93192e0eb40b889868a670f6c299823f18790f6e18583db0a6e2e0c7e28441011e42ca29bc3db004e198c33086650d2e14dc0478f7907e62f5c01b815c8a6f1a5c18583db1f8a009c5eb844100ea2fe2220c02720d90f6e18580271066198c33084410d36096429b8b8320921de46238c450b560f6a3bcc0c117061de438686630cca02f40ae803501a61a6c20f86f5053621246688bbb188a129404290188ef3009c5ee4537804e110434d8259018602f418586630cc2199482b869717ba1c340ae803501a607e480888490a6d1a6e06180bd004e20cc33186610cca419421b8bdd198205742d5803503f2311234bc61d061618941c285928883107c06080bd0616009c03386630cc2199406787790f6e096434d8b83209228bc386815d006a034c22083cb1ef2409c5d9808501721bd435d829b0d2d11062c584408d37009c3bc87b704b20c2c82b869a8f6f030c05e8027106642ac5b184370f6e16ac657469b819e107c06180bd00ce198c3308665145e1c340ae803501a607e429b83cb1ef2409c60f8bb3010a0a8c3484537883e009c41980670a6e021405c86bb0f561b4434d85ab1846289c5db469b80ce2f0c5138c328a6f107c06180bd00ce14dc6068ba3010e0a8c05c869b204528be067841f018602f4013883300ce198c330866517ae2f847bc903317b22c247df81f5010e2f1c5b081fb0172010c1fc900701411de61858fc50ef128b62d58ba2944f0a8c0854779819e107c013883300ce2f8411e8a2d17063ff4819843704b22f7c05c86810d6e1aec35e87b30f561e6c3a687390ef241c4850430b804e26d41858a208e8719a43318667011602240478b61083221f45ec430b8e86212401386630c3a199431380bd083e10e421f843d04b228dc5178bdd1856)))) (q (q (ReplayFast.packedGroup 6 0x22405442978c720a5a0ddc07303750fb604783ec87e3023c1f845bd8cc216f20fcc08d03f107c604681f083e702340f941f5811a07d2390c08d1ea107de04681f685e3199417844958c6e1252288c6630a21170633085c08a27198c28945158cc61452287c6630a1d0476038811c814f022405340ab811202aa2bcc6350af1126e31b849a892f18dc24b44938c6e124a24cc637093116fe33085be8b8719842e145bb8cc216ea14ac63905290a6631c8298852718e4149465f8c66197a17bc66505ed0bce33282f285df199417741578116055a0aac08b02a9145e3318516874301d41d0470d8796094a382c02720391bfe31c8f6c8df30d047b346f3804e2d5a377c02716a51b660138b4c8da7009c5a446d1804e2d12366c02716811b260138b388d7f009c59a46bd804e2cc235dc02716591ae60138b288d6f009c58d469b804e2c9234bc0271679087610e86788cfb157401d45378f421c12299c301044111562eb822088831bec3d586d102d601ac1518a10814b022405243d38a7e15042368514879b1dec393430b83860c2a1cbc677065d0c4637787ab0e450c2e0e38d4884b30964712829f1d590966151829d1c65094e193803c83bb1aac085c7b30db100f67e2803c80fb1a0c4f3403d80fa00f45c1858520d901f6185803d00fa096418581dc80fb009c59e825300e619ac3338b8302160894028807d011219a405383c508250c2e1cb830b06210e5e185803d17060f340138b351692199c5ab860508810c2e01e8b831ffa0f3483a816b08aa14cc08581fb00e618a430e812702760adc37a8175140e1be43da872105be0c2c1879035176d0c2e01e8073079a2e0c0b584550a6618a430e866b04a6199c085822500a2049c09d82b70dea05d403e8089014e42cc1fa841f072e0c2a085c24100e618a430e826307a60cb4011810b0de914ce0138b490cfa2d5a22ac03d1706009c33586150cc618a430e86651662094c5f38127174604ec099806901b2411c5088c3905260adc5c586cd009a0a043d9897b13061b0c0a480f284a704ec12943d380e60f6a1e6c58500790c2e30e8627027a12f409d82df046a05ac01e8b831ffa198c29e900303f6281c37c86ff0f6a1dec39086e10e8e0c3c1859087066e0f52185c4f521020a7c64042e380720e02129c0730c521874171810b824e0ada049c17d035901de1cc84bc807b19ac01e8077065e009c09d8b2480ef00f4013808300ee2cf46478c1718a601ac116830b04a6324c04983d303ba1aec0858c6e8127189430e816901250c2e1e6825398a6305c0ee8c6f192e233c0138b3d045a01ac0418c930a6e1aec085c7ab0da2049c5d680d90542042a0eec02702762cf205cc06f00aa01f203bc083007a009c0b58ca703ba01dc5a48c2318be3324660806b084e034405c86bb0f561b44093813b176e0c2c508407783ba00f403b816b010619ac197845504a614cc09d808d004e19843328b2d00d63fcc0fd81f702fe407a129c66b065e1154333860504a604ec220c0270cc219945988b4d05be16ac81d425384a6009c312861d0cc2199459a8779189e01bc42880c50876164a03bc03d004e19ac197807702762d2203bc03d0cd60cbc0ee80270882405c22a853300d61a5c09d807705923eac80f4697885a14cc653816b010604ec0138b5320421a0405c86bd0f361c94189829b00ef04a403b4533804e04ec59a4441807a19ac19781dd0c52187422082bd027601da220c1dd007a1104188853288ab009c09d8b5683bb00f40ee8455062219941258661011a07e40bf8027203e2cb21edc59d00f9077601e80270cd607741ed8b488a6f034421280b888ab009c1888b3488830964013900e87e71af405c43db82760cba0eec03d062207721e9c42120290c4609d82598cd60cba0eecca702d6020c0138b2d169a2cc459a806b01a2108416f817b01721ae43da86f903ba07ec0ff81fd16362ca40a3c0891fad01de0138663165a2c845ab8f5516a60a8c188403d804e1984332803d011a08fc0fc8077164a0f4c0a340778cca00f4330808d047e07e40138259167a0f4c01e81d304b22e845848bf30092305c0358077206e323c04190570cca1984046823f03f205d4645833707b62eb406c816900361a4c3da86b90172032c64943db804e049c59e4259810601dc332803d0cc2023411f81f903ea07ec7df8b0902d6051c12c83d38056008c1e8c3c100f909660138b49004e2d5c2168b2d00d609620a3d0c900ef199401e8661011a08fc0fc8fbf004e19a4314861d0cce189c20c8147087e10f403b8bdf17ae2f4c5ec8b2517922f745b083d107f20af45cd84c1054612944ef4077807a051c21e843f0cce19a47df84190cca1984046823f03f2074c01386630c3a189c03b8b3d191e324c5d08c9719160f441fc84f5175a13042528a7e828f1994330808d047e42b203bc08300ee198401e808d047e19940fa81fb03f23efc5848fe1028e40041e983d107b6308c5db8caf19822de466282390546036425280cb20310f6e31381470c3a130431482bd1fc2020c33386691f7e10643328661011a08fc0fc81750056008c0fa81fb1612074c33183db01b20fcc27a807d088204cc1e282a31712306c5b38c2702be0ff449244418cc6280c4f9852713f90fce6688cb9180a2dfc19b804907f2032c050801b20fa) (q (ReplayFast.packedGroup 6 0x195e32b8be4919319dc3398089011a098411146578fa62f5405d831f0cad20060a488c88caf047c33986770cae04a4400808901162f3a32bc08f011a0b54197812b023e0a5414c862d0b82195c5e68261101d2f3600f80310359195e04681a311c2195c34588da8caf076476d86571da9238634587f08fa704ac3e9480f8d161a244704801858a0b1c40047d3805e04745f08bd50176047c40787d3063e00bc08e8be1105a2d845f38bcc97bf022404682df1baa057c6ff4bcd81122f345ef8e0f02be37ba5e6c08b17be39b2407c02f023a047c5b08bd50112022c093812917ca05244078829179a346405d80310116071c0dd8e58901f022c0178127023a2d840948be502921a6c05d80310d162284407863905fe0a645f584d510ce195c68a81bb1caa071472f859d13fe086c1314beb8112022c1628bcc901f022c3eb88a1101e052407882c31bf12d7e31c8b5e97cf0c2446947e386121f8a5f2c68b0fad2f86047808b156311b428a479b807e01e4558879a97bf226c26988c4905320a4269883097bb1a0c41e4bd98c96197a5eacbd5005e04745e98bd790b621625eac85b05b6216242dc68310b52f4e32584e70cbd2f3e7308ddd02be38025e6ce091cca057c6f24bcb82fa1bd432881a9064e0cac136904505292f2602e80a8831b062c0c68630978f02141159042978703645d14bc19e1e0ecc78f4bbb847e082c5dbc17f03e1220e77183271dfd15a62a6856890d32eac062808b05e92176434885d06aa220a434c35706a221a25d9c5c30b920faa359c03f07f2027a355c4f507a900660ff809d0d66269a006c42d0b5608dc06583f9013e1aac37b872b07ae0f6400680191642052c0f14bad819e10845d141db809e076a5d5c08d04920312362c3b508f61b1403c4ba781aa03646c446c58d8a03d25d1c06921712e86031803a862715643288630862308d40bd82a3036e0c441894b9b8af2174c2ea80a89733038c08e4b95862e09d417742d985b20a525c8ceb1053e38a25c5c45b098a11fa5c4c10305aa0a525c1c46d0a212e062338fa096ff119c24943838b8a19e21bcc379004a0e0a5bdc05d08160cec1bd4b798e320a0a5bbc62d0af12dce28c846709292dbe13782f489ff14ac27f4b6d88ce12625b4c2d505312d9e08c865309812d8e232849696c3119424a4b5f85fe19e25abc2ff05292d4e3c68700969b0dc42bc4b498ca6046415b4b458bba16ca5a0c5510b752cf6329811909c612ea2a9c5550aa600ea287c4670a1d097612e80c496730bf433c4b3581e2059a598c70904111dbe0f582ee8e931d243b74b2d84c21812517c26905c928b60bf81f28b6b021c04285b484b328bc12c8a2d1d6d16d62a685b49653117427e4b2584920bb418f4b21810e10b43bf4b1b81120312584c02103512ba628d851495ab0ce41dc83a095870174053431585be0c5255ec6ad0e6d29a606780c7019a376a533cfe90d55291631c8635035d28de2ab85ba946701141d4838d11f601e2518c051014d28be12c8e3a945b0a8c1508f00944f038c0aa4a21853e3eca50ec0e904de0552508c0571eb1281e0b782a31f65280e06e8154922b06ac0d6827105290286065804b07fa028233ec5c71229157e2af867c868b0d141a1863093ff0cac33c49fb84da0a4a4f9c03f07660ff403c89e79562027a4f0c5c90b81277e122860104c5275610d8678939f08dc7fc421785be05ac0a641838436085c2e0862d0306154414a81ae939b155c2e049b589be11947d0498786660e2a4c1c5e9018924de19f837e924b09447af49158aa21702467c09d01e61b1c357481f903e03ca43ec3fd013d212e28e8494909300e40d7428d851a06ba421c10d1f9a06da419c03906f9209e7b481ac9047043440fcfe90d85044e25281128f731dfc85841db88f603d200dc1db00351ede16e831e8f6b147433c47b386660e323d7c33907760dfa3d5c57706fd118e19c837e8823172c111433f867e0cf431842bb80b6087c20880a8843b087c10e42b38566188c15d415d80e605720acc08102b111862308462828b10a40a247a9810a281a3d3c0cf214d1e8e0438c3e8f43020456a479f8cca3dea1edc06f07b50f4603a83d08f3b108c85e479b81023d5a3cbc6631ec901e60338078829b020c0a640a1810202820efc08503bd053e041814e82a3020c0a8438f80da0e3a1c6c06d07190276040809c87af021c1eb438b80da0e2a1c9c06d07250e460368390836f01ac0db411380d2044a086c0690219043e034810e822301a408843d5810e0f521ecc08707b1027e040809e83c702140f141e1810a07823c2c7af0f091a563d586948ec71eac3b146c78f561b1a3bfc7b320b91a3e3d9868e8e831ecc3cb472b8f661d0238cc72b0e311c2639587088dd71cac37547718efe1dc23acc77f0eb11d2e3bf874a8dd31dfc37447918f421e423a4c7a10e911e1e3d087868d331ee434c478d8f721e32394c7290f3d1df6394877c8ecf1ca43b347518e521d42399c7290e651dee3bd879c8ecb1e6c3b246938f6a1a4a397c7b50e5d18463d486108ef31e9c30846998f46184200dc69900351a5634a801a8d271a4c00d468f8d1e006a187c2df02d608d4187474781b201a47f246f580e61bd23a1c2fb1f291c9e17d8f908e4b02347c34723811a3e22108c08d04210fae04783ea8153) (ReplayFast.packedGroup 6 0x2fe45c80bf003a00ac41284ef09ce235c0e3885f10c61f14401886705fe1d0c14c88a1035a1a344378261070d22862d088c890bf009c4488633018201d4039802d003a0eb41d98ecb1d7e14ec1bf837b1182146c2bb89ff11411f1642f80f10f89235e41288b909de224403a802d003a166c2cb837f10ba2324431485d875a0ecc7844825917213bc45c8633018201bc016801d11ae217c27387c501e2200c43382ff05b20a643178629143a23842cb882506fe35746a98d150a7621740af8ae90a36339c206867891c30304039806f003a34dc689853b02be339405380a50a360872412c825018201c403782a10a82344246bc8b9018201bc27388d70a82357246bc8d7018201cc037802d003a150469b8d7306fe15dc0df8d2491b7146c5af48d79122030403a806f074a15046bc48d380ea234c1d683b31c21234e03a806f19f60e9467c48c98d1a21ba462cabd013d2306016801d0ae60dfa45fc07500de360c1d68f4090cf1934166886691730b6c2a548a9866628ca450c07500e601bc6978e7703963a7a44dc07500e601bc1d583b71a5d2246448889b1152030403a80710a82228429f48a98182192c2a0489191363d1c03888911c91228e3978358912301d444884a31e7d2246038889b00ea12e444848a188da12f244dc65d018201cc03784e70a823c846c081c71da1224645f86871169220643a868710c521e6407903e90e707140e08e7c90d717540d18b770525219e039807104da0ae2430c07500de35540e28ee290ab007401581af060606b23e1c6710f8520d6353873b075a20d2427c2fd05e10776065816d02be13d443e81dd0a151d1619983a707151b8621083f707aa0d6439887448d630cec1f5450b81ae057c0a741898a163ea20a6c1890375006616f81ff0d620534002801500311ac637086df1fb21ac43d480070139213627a8150803308ac00c484180d205c4821483d82de03545104831869218c240cc233036d200617c8b948dc71b8c0b247ff8cca0be433c47f988ca194c31847f186aa18262a685628c0f181c3048838850f065c14387150e2e1e1c3ac85650c1611fa3f6c3ff0fd71d2c3c4436f8aa2079c2de40fd84e603f414b436186c20dbc01d47e7811e02344e647db9d363ab42d58eb48faf15342b28b790f151f36044808d0baa068c11247c989da197a308c07f179e2154346884c80ff01fc3088bd68f8316ac752461180fe21343f380bb003e00c42cf859b0b2e210442a8263109e06b412b819508963a022a5c6490cbd13e640c80f10fbd12a617f829280ff23243e987ff17a601fa1c4c1950ad501fe03f88b90d0e23021c3c31f065d075e119877e80ff192403f40999e0e38fc1508ebc80ff1ffc32f84ed0ffe075c24e80bd00fe14ec41884ad011602643e688a11136148c0a48e671c3a0a8472d4099895a1ffc418807f0132075c32f84c3093a02f429d83870712231429588ec8713148c29388d2870f191c13584ad017602241c384a907123acc14f831f1d7912a622d808f011a022c2548e1d1c5a1d740ec81ff0f4a1f6c717854b13be170a1c4c0bb05420a8c18f8f06870f379c6d282a11b99075e05d81d5806206ea04cc49d017a14ec135808b0fe21f043f587ed029211742918e6709f2387414f8f8e80ff200405e808f011601fc1e9851280ff1ffc24e883d0cbe130c3f188310c8e09ac0448033003e0234339851b012e0dec03f88670fe21f5c450888106a2026c22d86111ba2076446d407f8a361f8c019801f0ffe127441e809706f612b4044868d0d0e1fe403f87cd10f222a4430809b0b42111445183531be101fe03f8890812f13bc32f407f893a02f4044807f0066007c046803101160e841bd80970f9221cc04d85a110d606b41ab81951b71025e1a884451cde390c76e8f311be205a406c806903aa075c1c383890132025c7e847f98b361fe241ec0bd011e022c31085410a2d20c6418868710791846047808d0cfa170446b854b06ae1844414c75908f91ffe16d87d30ffe23843448bcf10512f762b28bd58f0e1c525e7c30101120234130865690b7099c14247ff85b61f4c3ff885a979b193c03b49078bc61dec82147ff8ffe00c40fd801f20522f3405d803103760234738832d120e39e25e6c0bb006206ec046813b179a349c0e5832d1d312f36046832d179d241e0e2813b1a391ffe19681fb0112007c01883250ffe0b7c5e69029120d1ffe0fd801f00621ffa5e7c1c1037a34ea5e6c20103fa375a486c0bd011e022c5f085410a251ffe48690290ffd2436044808b040207f46d549079b6e07fc73f48fd832a239e2a68564900302ec047831f00791f6e40087da91931a2c34188ec91630f3c27b47e3811e022c28c87e2907311fc416c285101f1c643ad47ff811202340458da71c9607fc72647e388ce1452256c4ad005e04740948bd30fa7239c343890c8af715ec31847c3948a089232bc5d1044512b63e98657101e12b418280bb04c620b2256c80f17aa1f4c32b87c3060a19cc047808d023e20b42568bdd06121ffc162883903b21f8c30085be907302340458838895b00bc08e808f01160524256483982523972416c129072d203e3e988c9101d20a634189068fc720e418488fc895b20a43f18bdf08da12b428b482991a60c2441647e38a3220a418488ed09a622c23e1c7e30f85))) (q (q (ReplayFast.packedGroup 6 0x21fc2e488d88fcb1f9443588148bff17fc200481389be124a3f2c5d10fca173440885c5102616d43c7878511f921ae342881c90c70bec17740f788f603da430c035004206ba42ecbb30b79215631782b8908f1a8403c438f86660e3a40cc17b103120ae02f8106831303ac0c44823841615dc401c17f03591efe233851082b3032c21381588f7b18c419f87bb8ab600ea3d5c33507ee0f52392c31f05f20bd2386c1850e491a4e21b86918a1a14fa2b9c30310d5103e2e4855d07c216ea0f5c1eb044100ae106805d01490076038840f003a00ac2b983af075a391a2b9c07100de343c1d58d0c8653147424c42e78c32184c2604211874a36020bbc45d08f9007600e802b827e00aa05fc50d02ad01961738210809b269c7ec8bc6805b02040438dc8803b103c00e83af075a00ac0398ecf065a071477d401d881e200c077806f009a0eac1d384a31ade007445a84d7017d00761d180c100ea01c4016801d09720194450837a817f00ac16d88bc80cb01d403884b910ce148405f889d09a21354471404d8056103c40180d500de35fc211807300de34d4032832d064a35346b4822d01a20a8c0b78691059e1eea015c40f10060e8c038806f003a00ac4238d0301aa1c346ac83a50846354c1948171094a1efc6a28177008e013467388811a4105de2b987bd00de211c1d1880300e2340c06a870d1ab2103c21183a51aa60ca40b884a50f7e351442a86cf00e634ac59b86c900ca208c46087ab1a4205dc34983371aae101c4ff482380de01c468180731a560c9c27182b31aa20a8c415457380de211c1d1880300e2340c06a870d1ab2103c21183a51aa60ca40b884a50f7e351459b86c9005a00741bd837d091a15cc4ff47bd908e01bc2078d59074a354c04087bd19ce0fd441147bf80de01c468180731a5600b400e822d01a22e8c3df87bd07ea0dea194c84700de103c1948d5890ab211c037840f1ab2200c0388d0301aa110c194c32911c1211e20783ad00de1b241d1807500e60074015870d10ba31e475781c1038a3a1c77387ab0aee12340d6885513a920be7938f1d0b563b62377c0710281110e0b884a50219103e37788610dde103c401807100ea38c406a8f13019e110c78b8171084a0c9c03880751c6201cc755806505663bfc11c82a30f761a42221c6ef00ea01c47188f1300e63aac2908443108e218c18282a3056620ba431c0751105211e20780750dde01cc0e28eaa908b03bc0a046ef881e01d4196813f0dde3bdc1db8ef48ddf04fc377840e9047007405347cb96e60dea377c1c51135103e03a806f10063554510807500de103c43142bd8ca60af2207c40f09a2135416d88e2881f01bc03a80ef005222ac20781571a2d103e037807501de22ac3778ceb09862d0c368801d014e02942eb87cb081e208c45981491672211a411c5d710ce22640a48b391089103e03a806f081e35d41d88d6a8f971f3c43387ca8ddf01bc03a80711a1203543778d1702d2208c5bc48ab898601d40388b73112612e429080bf113b227426b88aa96f3011c0af80f48dbb1b1c36e41dd809e077255ec5d7014928ce3158498944301bc03a8d5500e2342443184a10996133c05f88e291a7193c260477d8a621df436b4803900604fc469480391a6200c09b8e069007200c03788d3075a288229ac6d70efa14d2401c8d300ea200a510c13719ed234e510807511a628cc70a83b71c2528ce1d783ad1c2d234e03a806f11a633ea510c1350e1b01d43868a21075e0eb478f4a219e2a0edc78949cd851624265ea856a8e1b01d40378d551ab60eac6ac46d38e1a1b4a47fcd7b07f633ba470c0bf11c6235e34188e8913701d40398ec911363b1a469ccff075633f2464c73b1fd63dc47fc800f021922fe315861f097922462d2854f0af1222e343890890cf14745b0485d9e260ea478647ab805a00743d54803826e3812221c86700ea0ca40378d55076e217422583a3088602fc401486180ea01cc4308eaa900701bc03a8d551e2a01cc7558c73005a00740e08e850aee21541bf837d1006123433c48818aee08640d6486790ce222c1948135027e0ecc1db83a3018201d4039802d003a22fc7998ec90a762dcc1bf85771101200e2e788029117219c1d983b706520e8c03a802d003a04d4464888b06fe2242464c0c109c622fc450cb730a7d222e44583b3076e01d4448c13f1e65222e1db8577027e01d40398ec911030704749486f87c616ea433c445017e219c26184d709a2132c44588bd1156147409a8b6090cf0ca4037807510c704fc6bb4329889602fc40183a5075a01bc1948d5300de0e941d683ab027e35c242fc33707a920960b48bc28ddf00a40ab4329805a00741d183290b2a0dfa194c3ad0756110c0378329117e356c060853f026a2dca221c0c100de198c29f86ee86530e8c42f848d088618dc194867889cf06642b54443874a0eb431b8443088a11341d1807300e201bc0328029003a1b246958d031aa6123c2468cf70f7a2094273885f0ffe19e418080a502aa339c68a804702be027c0b48fb490bf00b400e85cf0ae60df2412c44b017e200e34588fe8f8b173c2e283ec8f7b01bc04080870f7a339c2058d568f7f2e8c27187be89cf08ec1168d5f0c02351205fc2db117213b405f8387826e22e205fc8b909de02fc448802d003a2204469859706fd) (ReplayFast.packedGroup 6 0x1ffa5f3c52b15892f962758a7897c301841be4bdf8c9e18c25eecbdd05152f5e32887bc965b17445964829905218225e3c45b0fe30d543f8882990521e225e1c1bb0b252f062228f3a97670b04141447d89a20d5423e4b9594f21a1c53748e1962e23825c4c3550b3a29ba416c82d09052de63458af896a7099c1414b4597aa0a2a5a0c1d3100123be3d588ee9673116c23f4831868e20c2598c6330ffd2c5e34587a896271a1c49d47ab8d161eaa57dca890d0e2a6255dcb0f0d0e2bda52ac2f9145f09d418b82f09443168c1bd49f397aa0a224eac261138f0884482c2231203016c05348f78b361f363e688f58d0e1a2c55b48f391e22c543438afc91e31a2c3418afe91df253c343893e91c3272c34389b891bf0d0421a83ec91b3199459c48cb8c92164a463c64f0b2523062938aba917b22f43428683156522f655a8689156d22ee45d86850d0e2a9a45dcab50d1a2aaa45ac8b511761a143418b00917722d45818689160922d6343868d0d162c5a411c8230d0e1a3458948b3916626dc34289ba91671a1c34689c8915711bc01d48a78c9e12da452c7590f11228621c824b03f200e4866489d88e200ea44dc2b70ea7038c0ab460f8f5a1c443a982850c1e11fa44cc4390be9223e02a82269113133426b8a54910f11c4318488581a21ee2441cbc11ab521f621c860490ef28bc7c9903884bb0974113487386aa3e02438c5930b3e0e82436c54d0f490dd61ba81a5834a15e2431c9cb0d0a271a429ca3d0d0628ea426caf90d0a2bd241ac6331ee9208e57f868515f5205626884d312411ff67c6828a8ff31da40b147f7830a091c0fc47f393921a0c4e347e981ba041a3f2c4d109a6131453047dd858600723e6caa90d062aaa3e1c93f0f571a0c4a047a98d0626ea3d1c4d109a6265a00cc22f003103de02780f68f4319b43e14797819e20d2370c3350dc10c460b78310862b08d418a4145819e05120f5c5cb03d51e5606b8b788f27071c439477182da2132390c6370ff11c76065887c8e03090c06244ff88be13fa373c0cb13e519fe11a87a88bf710a43d145b5807e1e822d9c063104513ee21087aa86df172c1b7440185b61f221a4c2ff1711009e013879685db09bc43142578b8e2d02032c24900c9085618187cc840f01447ad41f585b62f4a0b2c2470e4100b601685c5040e171c47887e50b961fdc0cc8081010a1fdc10487070dd20592016c2070fca020c0438081010a00b427d81f51be6374c6d68257042a1fdc3fe871d03ee214c1768deb0cfe241210ac081010a021c6e985d5042a23c40cb8dbc84af13ec0fa8081010e17442e687e504ae06ac6de42578b9a174420041f58fca081c1a481f50fee1ff437381658fba020c040816483eb07d427d8081010a1f9410383490b9a06ac2008db083eb1f94103834904ae0fd40fa8023004a07cc06183ec83eb0f6c3f282070692095c1fa85b5007216cc1f680c303e916d63f2820706921c342e684fb010207cc0d8823f0802338c6d781c51b6516ce3f28207005a0d2427d825707ea020c040803902fe0fb421c84350b6636fc6dd8dc319c637046d383ad05da36dc340859d10ed16ce2e684010fc913ee3f2820704ae0fd41a480aa8803065c0c987f286930d2412b85d111be021c04085d10baa23c42da87930e9610042a387708693095c33980870102021447a87e90b9a23bc0cc82090e021c1c3af874b08060d341ab8353114a21b42d98349092611942338794869313a434588f683ef020c0428a2e805b081c3f282570ce6020c0438081010a148401688f50fd21734477819904121c04383875f0e9613ec20188c7069a0d5c1a988a510da119c2fd402d8fca081c0fb802d04ae14843b883f50102021404380ab1ba500b63f28257040e14843b8870d03ee1fbc2e683490c0606ac04080871b7a00b40de8dd887df092c062434984ae0fd405541f78fca081c12b85210ee20fd433a80830102021421b83ed07de00e40128349068214340fb80a91b5107de38681f703e6092412582f10c46164a3fec081010a14dc0c982088feb10ec2558ad48fdf237c34389048ee319cc0418087010217542e888f10b6a1e4c3a58771080613ec1a6835706a6232c453887108ce124c27488df0d1624023f4c8f50ba21fd23cac08711763d2c46342078fca081c34685b28f1f066410445b384ae19cc0438081010a23642e585c70fde23540cc82090e021c1c3af874b08060d341a9835710ca227c2d985fb89d6124a2d9c083010e116423384fd1185081e12b8207010e02142d985b5168a17ea2ffc17d037517ee3fe85d511e516ce12b82070f1e1e1434287fd0baa23cc2a6886a840f021c04080850bf616cc3ca87930e121d2c2ff82068bf7020404287e90bf6081a3f4c08701021c1c3a585f90801095e0438085102a171c2ea85cd0ba6221c44487e904ae2d144474257810202143ca870904ad205640a8081010a22142eb85cf0b921fcc47888ef1106095e12b82069107021c04287010f1a2d1447948158102021440a88831132173c2e488f50fee16d40cc8b310f2922664418081010a22243f485c50332221c1048b530b69220e2e885d71111205640a88990b96175c441888691331fa42e487f5110716d42a6878f0f0a21aa440c275056921ae0cb8564902b0204042819904121c043c685b50d1a)) (q (ReplayFast.packedGroup 6 0x36ba449c6330c6e224a227c6190c26042425e87cf0c6618dc3368cb7195a32c42278cc902de32244928327134a32ea227c70b195a1f3c7cd844f101132b63378619017a33e429d444f8c6618dc33680c5083e10fc21b8cb11976113c6448327134b316430285fd1125113e6568087197618dc31984cb01aa01a40b7823d1ff22eb406580d1089e2d0c5ba8c5900f6029413088939e9e2b5a404c6370c7224b44d280f115351f3e31b863911261f3c078880885cb09a40ec82e4918f231c1cc85a49c671be44654e31832e0b0413387d6855b164c0a682ad0c6138be25586f8829b09340a643f18b4e0f3c1f88f369067008c4194e2d80b202a2715c3b31de538a628e8371092526864d0803a9c4b10fc21b8a3697af259c5eb4e1d8846109c77c4e1588ca194c08c84bc9c2718dc33185190cf12cf6339867704450b862328b3c84d70c2413582e09163117c45848a18aae2282409c465102538462f38a369c1f147424d4e0986a6158a4dfc193032a26fa0eac1d50189010e02180789c0b09442fa4e0180660df26ffc03f0139036606c810c9bf306340f84df3886e1ac26f8c57f0c611a6e7e2869a871b0cdc214838c9bdf00fc03c4deb804200dc1be47338e661ad26f3c185048e06ea6f2c1ab012609b416482ff00be0a526d6c5c71b59376e21985e48a6717442994dd981e2216a171c06305c606c26ebc42108a5375663b803b01f20a526e8c10309d6125a1f5c43707d521f628e841c8bd321f42f485ba9b9f19dc24a479185fe1e426e6c47109791e4616489fa8b6315343c387910b62159246dc66311b537260318ccc9b8710ac21284331e89370606887389b7f05c42508cc89b7b10bc3a24dbb8846128c3a24db788520cdc1c546c580821b126d9c169021936c61908678822705c40894daf86660e9c23d83589b5b15442de47bf8a321efa6d5c2a31e09369e474903e938b216c474c80f1715238e0a489c491bb0a7c14e8e2a9117237444588d691bb1a2c46bc8d711c6166c46e45b18b6206440e982208edf0bf43b748dd91ba1a144744da5946615e26adc1af035a0c0c66dc26d16ff0b2c14a479788461e5a18ac16b062922862e28cda86eb175c1ba45b98b7222825a6c5d3169907ae17e81ea96130bec58448c98a322dfa0c1c20b0305105e03488c8882b105c33984149aab0ecc0228078904b020c4124d4980aa3e5a692c25b018934763c1856a9a2f03c481f4d0980c20dea681c11d04e60a5267ec227044a096c0fc4cfb8b7a05942c9441b8112023c20d4cf98116023c28a4c9b82360ae24d0c967193500660648018911322244d0446b88ce11ac7d44ceb8bce17bc0fc4c9797fa325c5704ce388de0d2a61cc653187133562f58cd50c0933761b384690931336e2f385bc910f193c44342f58116023417a4cd786123c1a101ced31cf6080c6e74ccd811e333266ac23f048a16f2668c23f03e11c76025871c961309bc14a4ac1806a2c2255fcac1157e2b4a666c33b0075332606a810c998b09841134cc1887a130265ec24903f132e62d581de93af0d1c1f548899112135c4eb4cb39ab63ba40e28eb0995f352c77883a91de9275e4eb89d909a6276a655c65112ce18c2653c04100f1318e19c8c768f27318c69087931ce907460c981d0993f064c81c4c9b8ca6221a4aec95f09a6257263bc27104e600ea4b3c277193525864b0896b09a2259a631cc7718c5326e13c803a992f149c5604c939e3e3c6c7588f051e2a356c7928e650476323e0b58144991703f414b82710075321e54583cf15c5320e22d8ab898ef072c0de8d2a956f194c23882790c6127ae55b8c7713d52d9e3298f9e93e32d9c27849a1934227c255bca79156e13445824c7789aa134c5384c6f823a0502631ce9d0f26351240dc0df01c218c231ec63d18c51f763ee881a98db0c64062490992120a0a634c63d0c7e2b6255fc3cf1501266622e845b157d15a6342899882ef15a40bb4c638c8619144fc4c5f86a60e223ddc64f0c6215662ac87ba899313245654c5b86c6126262bc0390359314e26f8b60989f09541024c4b88de0c4a577c68d15dd0136115804c98931ccc1ac48a5901e12023a4c199188d15a6452856887ff1d241ff4c47832e255a622c5250a4e2afa2d8c54d0b6108260cc84e704121c243c54831887220c48664c4383322d4a620c4d10fe130fe452856a90530d5c4144c3d95c61a0c602483984ce117441c4c3988de18c25d9c26703262eca1f6c43707d930de1a88f808037006c0794c2f8d162b8a15ec1190579296e1b2857893d72aac26b8a5a9343282426889da93270b044f847a38f46265c4dc84d113451e8e4d087a309ae264a4d0c99509aa2682444c9eb09aa27623f2c4370a81132e61787e51112132a619c27b05dd30be61b8c33185d30de54d8aa9099e295a619c4c909aa297a617ca6f098e2b22265caa10996296260fc3cf183d30ae11f8262984f1a3453a4c2385e20bcc046827a84fb022c04682f284f709ec13e803a975b021c5d648758186098a41dc63f0c8227d23eec83b0fba21d260fc4451e85220616788809837064c1414c17887a0e823dec665007609ec3de4c1186760fc2606cf3b1e7e0ea46c04c098ba223625e0c3531781230629288c0980b2b843438af2980319442ad863097fb14ac2928ac897e718dc2e78beb8a3a) (ReplayFast.packedGroup 6 0x18e4177c2c51351096e15f86130c3618cc31c82b704b626a4162898084b7186c15f8613056e18cc31b825b058227e212dc2c313d203c4488400d857e18d4309861b0c661864193800d0c0216942c18585056a1e842728ca11ec212da006c327057e186c5a482bf0056184c30c87a104b601040068ccb1942033c17783a300f21a8439a8399096e32d444984371b6e330a177c6350c6618e42d2826103560734601400d8056096c02088150f420c9c31a86170c2618cc31b861905de04ac27285a505e2097c130859309822f0c6f390b3086e008c01c841f014a0dfc00683cd17a21b5c7b88fed0d4e0d3c6588a5919390d3e3cb839107260d3c65143cd97722ec45d7830f819e22a2177c7a10c2e184c177859305e318d431983cc84b71e8419386350c66096c09e82f105de0c3c1e6c075077e16941cf8f8a861f185c309859285df0c9c30d86711bce09040dd82ef006a0552178cb3b0c3619c4319863905e22c8c1878de7135a2cbc59382df0502263c162897a861f185c3098b2b061e1b5441e8b1f095e164a187c29d079a0c3c0df8b2f17762c9a12dc7a10c6a184c3198619169e328409384bd097610ec1e08f8b0b4900ae30986190986152412d82bf089e1f3c093811914f61e8c1d18399096e0f2444980c3083e10dc29c843f0ea6231c193897f16762d2c5a18b4716aa2c8c11e816b00da021c6db87371fd640247fc80cb163201744c6802b014a2c9c59781fb02f219fa463c6350c2e186c33886330cda0cbc30287251bce231a4bfc4c3089e152412d87cf0c32184c15f811914f61e8c1cc84b7112614e43a9843f086e0c9c0e6859d0c6a185c31988c7135a2fdc5e28c0717e22ffc5fd823d191d224e31a86170c6603144498f8b21663d8446348938c2e184c338832f124a09342c948158c6618dc31c88151326268a40ac2c70c6e18e4162897e8f9f03bc26182bf0c2618640a084bd04ba0f043d1c6330c6e18e46d787a28f43186c3388031011a007c04482f50f4201fa12ec6130c3212ec25e843b0cde186c5a4831b018a33e47d3425b898603bc309861904b6205412e814113660f0423d8c79097a2a6a2a4c4c30f9d0976196881504b6130c309861904ba113c1ca84bc889f113c40484d3132d113e31986371c75097652b813b102a09742a48041124201e43508fe9089e0eec54e444f84ba010449080790d423fa439a825b16e2113c7268bb0889f130c6df8bd1064a113c4498c9496e3097412d8cb1177236dc06a84431b6632fc6678bdb0a77143429d4a9d84b618cc31b8e3b08f62ebc5e8832519092a6e31b8a9a8a932d2c2a488089537152454d4a57902a096c26186130c3201da4b2c32518a1248606780cd18c1205612e86370c6618e43d189210d1632b212ec25b0746007431c86330c6e1e8c26184cb0c26186425d84bd087609742c58815076e309412d83a3003a18e431986370f46130c26586130c3212ec25e843b04ba20541db82cf064a0cb444481c518a20a8c5dc489781aa043a40ac4c30c32184c31b8633099612f42c5813b163e2cac09d86330c6e0b3c192888905462cea12ec4c301de18d433886330cda050410380b91eb616945f6801f00ae31c423d825d12c9096e09481271cb604a40938b37008201c426186350c6e18e463c80cf00f21a8435387350eca20541a6847b09b2151463f8a57079212d421d8897153a03145f6825b0355295e3198637099612d41c78c72902b04a40938b37008231e406780790d521d44350873500e2130c31b8c711cb2397408c8a7b18ea12d45b88c7f102a151452b4c758bee31e430b86130cda186463984b7084632346db845318ea0fd41f6843719a9096e338825b065e313412681c51825397663c86370c66132c1d18b711cb231cc2fb84231b6e115c63a85450fca31fa72dcb37076e31e272cc6350c6616945b88c731c9b108c1c84cd599aa0312725c40b158526ce0a083c518e125464d9819512a12126031884906fd25a60cb819312d11fae18f82510c0a22d2202c4050fd615aa724c6871425391e30682829c87282471fc683141525960c986350c6e259271dcaa10d162a6a4cfc6330c6e18e455082c7133d36be1608888902b18cc31b86390f4603c440a893f09aa32b254ec6350c6e18e454e8197133d25960cb896491f723ec6db4cc79f92158a65bc633116932b652b80f11239326639a872c9923102c1c048c5819636dc1fc88c4991b36dc198833b0716108c65f4c3b87762cfa5e8c16f19912dc61dd8c7094b3033c6aa49978c6618e44cb400d97a230ec5b88c99192232340af800c8f9f32843e749218c6618dc31c892114b1265e4d486330c6e265c5504ca98c6618dc3e648ad887a12da27cc6330c6e18e427c88ac94f7186c3388a7a9943184c30c807100ea12f253dc2f50959265e07889309243265c078892091273e6c65686370c66132c1d188090f9e0354062841f087e10dc449853d09e629ec0b7810d0dae3dc47f687451b6e328465f8797078a2d1a53dcc91191a0cdc6db87370cf613ec1ea8c8507ea0fe45618b70912718dc31984cb0746035407781090cda0c9419381410c0a224c53d8c79197e36dc39b873b1f963dc41e2810f19460b0407b4a7b8cde18dc336844919520f142098c5508f629ea654c3a30bfa331c6db83c50e6e32a439789a5809e))))) (q (q (q (ReplayFast.packedGroup 6 0x290a18ac083001e034c37e90090dbe3d740a88431085a13cc6cc8f791b350abe0fc884f03e502de0b5830500d6020c0e982df10320bdc4e886f1204a40c47fc85df062902d608a8a9a816316342c88630801f003c3ce8da2801f003c1148035037608dc6c782311b2208f46ca8ba71b32003c05b80b50162034c14d82af1b0e25ec4548fb31b2e3dc42d986a71b3a362c1d68042974f162c007458f8b1e368a54dc03503751e762c2800e845b00a401780c4801f36341168d91047228ca004c3f5097d001615082a31535000e0b7806916e2000c00286a10d4a1cd47f48fb3001e005c3ce400596e201e41d6858b1b31000e0b7806916e2000c00480051f661b5c3858fed0f3b1e746cc858f1b46285e213823d1ff11d166ca816f0252361a186c30d02e628ca186c431046e02140368b71142d0b761d28ff4841f090413181fb0bb615fc211838516b62d6421b8d9b21761cdc39e90090cf61dec2c4820f1b1e08dc2d585fb028a17940f082dd061a052c6ca8d8903120ab2107c4371b360c041058de7030a083c6c58e2519fa0c5c6ca8745047a361c0b78144974308dc65c4417882e0e2a5becd551b2d2dc6067897a930f0e944c34b4d831a07e24bdc11119bd1ca60098392871f0a6c0dd41fd894604fc6cf41118e5236640888b4d1b4636540fe8d91065a28446c9813d1b2e367c1d385851b1a0a740938d87094605bc4bd86d71fda0e3a394c72916df162c6c64b4d864e07f46c84985864e3642421c4ab0a811ca64c283d08a8736741238d8f010a09046c8824f1b4601a411480c301a2109c2fe86c11eba1ca47ee85e10bc616ac3408d9b1b42150c279850d1b122e9c16f8150802b05bc03482a300223fe480c9025002a06da008c00f0022210a5a3ca9d1b1922162fe8884953726cc6c949e98646364a4c2c0551b1606fc4f447b780de03123ccc68317f908d604282351ff11d160e681c11b260aac6c6433f867e2e8214fc1cb1b2107f60fe8a9b1b1907f608885851b4504463cc81271b0e2d1c6c8813b1b262a746c6813d1b3e08c42188a111b2e0e9c3a287370e763fac8048f710e9e044414d829f1bce36546c7824d1f6e06ec6c5817503fa1edc4d3411180de043c0888ba702de05c40458d951b4209340628d9d086e26146e04b478f3210c45088d97027a367c3a2873b1ee204ec6c98b47053e28ca5a3c111167705bc519c3271b291e6651984a30f312cbe14d810e96470eb41d58cdf0f3304f46cf4547953a363406887410e9a1e647f58431075a115c1d684310f3a42ec1c885471b3614a43dc8da095d30ef42814a9d838a337c54dc1c313d129ee2118d9c94af03446ce4a33824e361a4f8c4271b391ee621b808f00e61a4c6c4816b1b2a09340624547802608c42fe80d1084601b436087b90ea21ca422b85e107ea0cdc6cd83310b4e0fb42a38da093d304ec6c949b3864636522c0c12d1b2515ee2c0857a9347268c6b883ad1e71268e1d283a91afd267e3e6899791c203c447749938ca612ea4c2c3fd07ee366a4bfc6350c7205f40d7497b894604421a7c34f19951e6e063879a92970164083491180ba18d431b8910928f018408349118676324246ec3f71bad231e1d983a9196122b606783b708ae292403c4893928e114a431cba3082e20f600b838a902f0afc46e8098902b14147e148138cc218c417485c0901b03a40aa450380ae3d6a203c4070a0637ca404c46517bd1f3e2e987ce8fbb023c044808d0116026c6e98da9079e052442847cf8a3a0dc420d47a386d6204a3a9c01f006206ba208c089011a104232bc08f011a022c48685170ce618ac2e046158112023432b45499a4e16ac69c44f9891e0dfa179c2f905e50bee046808b05f62dba18dc51d06e228cc5a642f1806e11cc0aa8ae8856f0234047867c834b17541bb81a484bb029c112419d8aaa06745a640c18c6a18dc62a87af18b1003615b80c10c6618dc18d800d156603c44a5400d84ba0adc31a8633001a13942d2400d80560034060825d09f20afc3388ccb18ca32842fe82f119b10c6e319863910c50ade12e80c109f2003415f86710c6619b431c8605056e205c178c32f04a22494062843d0ea50ade65480f10c6623ba12ec99701830adc1788671001a0afc19786130c3603047cf8119063601cc12e86130c360afc7cf866f0c2a18cc31b86190a92022c04780bd07a6162c4f845498c26186c15f8f9f00e60464006866d018a15241e6c60507990306178800d0c6a18cc33680c10bb618142d247a1811603123a9c6130c3220da17ac61b0ce219b4046808905ea088c03f40c1856e0bc4338800d057e0cbc30d86390d061f74060808b011a02ec39240c1801a19c415f832f0182031412682511862070c63540c18056184c30c80c10ea6336449288ac8ea70034095813d0a922d540e78c6a8a9303043098619124a3302227cbcf00fd0f3631a86330b490bc617884e5056d0bc6006802b18ca0adc3098619039e2d3c09383c109790ade345880885031a2c4c2425b81aa05c4086421982560ada006c327001a0afc01586350c26186c31c825b0256049c6658b4f019e0bc41408c03133e21840d580f1023a07ec10c82b516fa16d42c5834f875a32d2178c2bf0c6a184c30d8639101a0bc44c082b52166107c0e68c030b1605f40d78cb500c622a465242f18c66) (q (ReplayFast.packedGroup 6 0x66417281d90f1e057c144415d88ca38a20a9c4e316c1052e0788879090504b61b383770922322a089c3691c1d04462ea8578821f1b1c07a410583b209aa072c1a1020a0a5a071c40b182102ee06e8156816f09044d680e704c5001617f8cda8007000c0028b46805314140ab40058006295c0888cdf00ce00145ad8b5900e600a405d8229049e091c1268da31b1e36540428d9d084e17f42c58d990396362c0be85470b12178c2f081cf0d0216ac6c98da11b3602dc3dc82dd1b2d02de0318577051a0cfa014cd9d0006044466f8b5b16b2162c6cc84230b0a16242bf8da3046217f40e581cf1b16364c2a38aed0bfe0aac2f185e11b2a0a946c385a70d0218c40b78da1028a366c21b85092129000e6c8800316de044466f81c71b260cb46c84003800636646ce80e31b3600a46c7808d17f242cc6c680711b0e044466f8b3b028a08e40f88d94805336640888cdf1b3a03946c68029038e02dc6c340e583a636640888cdf1b3a038c6cd90bb0e6e19ec00180730afe09040ea85852166170c4008da3011608dc2d585fb1b1205140a5885081c7000c04790b301c900a6211811119be2dc403381c71b260c8c6ca87450546038c11a40039b32039401482610b0a368c0018d9c816b379c4d68224800700a40888cdf041e36841868d8f1bce082c6c581cd000500a606182630222337c05a8d8d005203ae4d680e78b2a3792014cd8b039a00a2072cd8d016b044466f81c700530cb46c9401588460e943d940039b260a6c15582a71b0e000c6ca400f8aa215e2003c06f0ddd00160038d9914f603946c88029016a361c0028d8d025a003c00a8a3281cb00145a34029800e366405a8d87000a36340888cdf038e07f46c94011886e0312002c0b51b0e00441268d9502de00146c480eb01d22d6c5ac85430c9e37c2008c0111b3a001c6cc80b51b0e034c01a811119be0eb41c8873b1ee22cbc0dd401192f602d46c3849d0022368409680051b1203ac074800f01a600dc0108029005e00d45ad8b5901ca05740b78d950a7a054c282831f064e0ac4153829f064236c46ea86311b1615c443040e5802236840028d89010e366c059c4370a75004601a80111b1a02cc126838f016a361c0b880071b32129400780d302261b5c7f680e4816736540038d9901a602d46c380b302261b5c7f68171094a003c072c12d0e524062059c0111b1a0a6c05a8d8702e2001c29080051b1203ac01a81bb11a6150a008c0b51b0e004415180b31b2900460038d99016a361c0b884a5001e034c0968011203102ce54e8d91016a361c15089e8800b00bc0028d9101ca00a452b80e7018900160028da30166363405a8d8702d2020c0038d99001e034c0178245025a039c3db8cdf1b3a071c2118d93021e2e7a073c0051b4602d46c381690106001c6cc8069001e107c21c843f0d82366c6d08d9d1fda0cdc2528b230715039652b80051b4602cc6c680b51b0e001c6cc82511b2a0a8c53d80e4800b04b40598d8d000a2a746c84005816a361c0598d8d000a039a087c2a31365039e00380e71b3102ce014802f006a02cc126812d03760a6c7f380e4816704b46ca857f0b0a02cc0038d991b46039e21880e5816a361c041816901a6003c5cf40b3800e36646d18431016a361c0b4808300d2003c0698037006a0a6c0728d9114ae06ec6f38f5d0d82030c6c78fdd1fda0b7c0a884f310ba43346cd83370ee20e4c36d8da0800f001c05a8d870b16363415182a11b2a0c946c94007800e10ec6d080b51b0e107c0b88d9d16e2034c00784351b36021c5cf40079b3a00dc05983a1001e2dc40f18da10956367c0888cdf045a043c1db8d910daa3dc40738fc70d4e363403c8007036d08b62c582ae83c72dc401b80b3074211c424e80b51b0e003c0698b5b16b205c42129019010600446c48d8d01d202c2059c0b316dd039e07381e28167044466f822d1ee21a9c0e2823f1b2202cc0f1423f87762df46ce422d816a361c11681711b421504087c0b51b0e034c24e810e845b02d46c380d31f65078e05a8d8700d2003c1168241048608fc6c68d951b1e05bc04280e3025a3fe2073c9f10b1d03961208035071d038e8128818816b02d40718da3048a36441278d8d038a070c2c08cde81c70bdc05a80e31b12020c07380e5001e2d6c5ac83151b2209040f183f31ede36621f9cd8d00d610c40968f5c83c7038c6c480b5062a36441218d95047e363c16f82411b1a05ec17b80c3001e034c01b90091fba078c0a885a70b5613cc8668d9a862b2a746c680e501ce2d6c5ac85891be10bde05a80c301c63624014802f02d636540888701049a337c6c882af838a36320f8c1c713d102de0948d92816b02dc6ca80b51b1a2a744c240b7816e039c0728b5b16b215ea05bc0b7025b2dc46ce40b79b4602d46c6806b01c60bdc30f8651016e27c42d38da31b1205ac1828083001e00dc0108029006a410c3bd85e50d02368411684371c4a170c33a85cb184607c205bc0e31b1205ac18280b51b1a01ac072800f006a0abc6c7817b05be02dc18a829d0cfe364c0fd812d19be07046c582d515810bde6d180e31b1205ac18280b51b1a01ac04180e701ca003c0698037004200d45ad8b590c62155c2a782af1b1e0bdc0bd82df062a19fc0f181fb0b56366c4f883f30dbe05440d684f31b163d8c0ca8da10d02) (ReplayFast.packedGroup 6 0x1a2c71f82650986138c27586f9074210ec287807504e209dc3168c170316170c0c3868b0fda20ec0f98ae315fe26ec22f82c30cb21eb43d2854d10862be20f9c683030f138c27586f9074210ec287862d182e01d40c585c3030e09dc0c08271004613b42618265070a07cc0fc827b06fa29cc53084a713b50df627184eb0df2305c1d0843b00ea09c40c582770c5a061c28780230302170c0f98385098613b40fc827b04ca11e41c8837d079e0fc454089e5094f191c2d443f1888a307c1f8852306a62b3a1e7c57115222c1c2918bc08723138c27586f9182e0e8421d807504e2062c13b862d030e143c01181810b8607cc26184ed03f209ec3ca868d0722190c5884391982e0e8421d8265070a1ee42d685a884f713b431685c30a1e28045758ae51c6226c20fcc50f1f0a16547ad8aef184e07e43468a9483f3111413d8523157e07e213dc4451d2e36040e08ed083e713b427184eb15c22bf45648a6f1412117c32381f315ee3e142ca8a8916023d6c1e78f4903f33b3474a81c11af507ce27584ed14de0994317854d0ef21e1c2b18e09069a2a243ca832880eb138c27586f909da01d437e88b480eb1edc27584e309da01d41d080bd0f3a0e44404845f0c7e130c479843b0186305c31682650c5e0e1442785230b521a34253869f03f207cc3ae827b165a1e9414f81a50a9a2a32427c7b709d6138c2768075074202f43ce83911012117c31f88f304ca18bc341830d09320d344218af90a9a331a421c5950d122c0a404c68b0fdb1a0c5654643965a18bc28e829f0b9e029420c439191e61be41d0843b0a1e130c13283850f72117c3f682f70722190c34f84a715121d747c2886d15ed1fb603a86f9074202f421d87b90186305c26183850a46202434f87ed1f0a2bea404c62f0c8616b41868a7912ce126414f834d03aa2a623f6c52308be0994317838500ea1a7c2d484a703f21d7413d87a5053e153454747b995921c6e3438ada8b5b18f43238a128b53117c29184a70eba1c6c3d28f4b0b5216b476f469f88be1a7a0eac523088a07523dbc4e309d60e8437c843b0a1e13b461e84e309d61be41d0843b0a1e13b43438c2f15e51ece64b8af28f3b03ec080803a822b04545eb47958a3a123c0808415157a104a03bc64f00ed0f7e31b880885e30f7c178478d884e37022f4c5c50bd100660b580188f1310a442f436d89d60db23bec423130d1dc61068c2a8e9710ec42140e5860603923a4c51d18b51d160638dee8a670984299473389c63852394c49f1b791b562e886d48a1f146428746fd8b8a3842378c06f1a911bbe32488708dbf09fc3a446d586023312242c27718010d0e19c8343093110f634b851d091a10f46b08d05090a358c2528a5d074a359a242c4bf1aca359c1fb8a7f1506149c542443d891a1bc428e848d0dde1b74246851d0ce611e421e83b3075a38e46f48f2902e212fc36a8f2b02ae0fe401b8a7f1506305c2938a37061910f623c848d0dbe121431b8ded087a3cb41d48e6b02ae03a479780b1038e3ae236ace690daa37a2377c9010dbe073437746f19c161b741d98e0c8ddf3a3c36e83b31d211b7e77e86dd07663c0a36eca5d14d6149c53246db8efa332221ec16d0da90fbe2dd85c1087a0fba36bc1ab035e05fc59e46d58a161b743ca40d982d20362360c1ff1bfd00a606e80288d5714347b146818c4221521d3c1730d02241a0f1c1e313460ebc1d583a71add078e0f186ab076a0ec46ba46ab9e620edc6b541e383c63cca33fc10302a50db6080836d092d063e0dc818e8bff10fc2fa45fb8bae23620f1c1e31e7907f618081fc8bd703c40b145e58aca2f542c745df832606544de45b38aae156c0fc45af8a3a124a27cc06109f116462a78bde8b1f09a4144458d85fe0b5c14986230cbd162618b82751691003e2e3800e88a7108c229458180960d64399809e8aff06643c187111c8e15922b8cad309c62aba2a3c2d317a5150e32a88b48a7709a4484452180ea318a282cd6f07f235b2101c09103fe080a220c2d50951100e21586aa87ff05ec220867e81c3038445543f38602174470943938aa6068c088431580b2029a186c30d062a13b42718ada862b0c3428e831509da2a6218ac30d062a13b45f242cd859a3e7218ac315061a14641c884ed088a2bcc29181d5116a0d4c2ca8b0e872313b45824315861a13b458a430d8caa23cc28c851d061a1a2c643430d862a0c3434584eb14e10e3e0cb8bdc861b147418683838d162a2a186c68b0ce60c342238b0307062be42a683531c121e043c4878d0e9616bc20185db01361814130896c87070c34223859516050c8e0e9880114790c3632a88b5061a165457c4315929223bc28e89270a3224e44a084e909c2248c49984450a4607543468353129a16544a2430d86a615343f68e08825b19cc33b812d16ee0a5a03bc4e500ed0bde64b8b0485cb17244374247832e091c14542dd9a8a3b9c1d98ee0859700d401081ac856319841c142af8bd6260a152c30318ee0a5a14fc37306510a3617f8b6884c70bfc3c8805f19b5091e5ea8566848300ec07c8d5a847f09b41658b668473065c3eb423585fe09b43c882c919b60cbc15a805f179500460478010845b148c56c420f95be311457841fd84c20cba0f8cd831b0a1a046b441e393460ecc6bb41d5879e0ffc45841b784d2))) (q (q (ReplayFast.packedGroup 6 0x7424c8519092e138c1948dd106da0b54393862308020a3403881a70ae602a43458a19143e24645158a3512b21114291809b0a7a37d2038c3490c5e040c00e84990a32125c27183291ba20db43118401051a064416a87270b4a1a2c5208a19143e28ac51a835303aa15ac52387810ebe1bf41e58f4a803b0db416a872705fe040c7ce86110692188c200828d032209cc314862f06c20d340318071034600741af87490862290450c8a1f088a101404884730d1a292a239c2610ba22cb4675822288631a2c1b6407182060a34031836d05aa1c9c17f8f9d0c220d24311840104e618a43178361086211cc00ec03b00e2208442b82c5003911ce1a4862308020b5439383670d162902218c103051a018c1a6836d05aa1c9c17f8f9d0c220d243118401032209cc31783610d16256442b81e1007628643a48a1f1232105e22283ff81361012038c63700761bc4038883f09d605021c0c5ed21390db616a87270692188c200885283c30db46ea835f03c10d86138834880a7014c7ad435d8d062de2190c96912a10c662d58ee48163125433480b085eb25ac341896c842f015410b8f5a8027218c009841685d7142421b89d685a7109c11885fd0bc5087e32984bd117e189c317821e849f1fb4564422f9e9a1262036c33300d9087e61c89a0842f01542cf83db116901b603684311fdd082e3ce849683df1a0c3448a9683c33d346e841bb80ee11bc44e41858aae18c20c0c4270bfa115a0a8c48b08ed051e41589470af104be169864d0f9104767a78b0115ae131455940ed95ea2b342938b0c819b128406c40c985d6203205bd09d072d02d65f38af8813b14942918a6280f718dc3da407389aa134c4af406f832a311a034c057070100660a180190492094412680c3027a04ec03786730b8a01a42e180730a822f6445a40738a222e0c310859307821be2037c24904a2155c2de4019827a049c099813b00de0c9c19080730032031448686730fcd00661f3831f0032145428b8673087e16fc2dd862d0c3e1574076807b057100661f3806f0c5611d4239868100f6006433985c080f706140b28f6b0b960144447407380de2954039809d0c4218ac317847508e6197c2f4872503de3dac02b807b00aa003c2d2409d87ce145428b8673087e28da039c0c500e621a4047865705ea19cc28086230c5a204a039c319018a21a43178cf880d318ac2db85148037109c4424019817a0f9c2898515124a18ac2e1400985fe381c5848069144e398c06b807104fe3e7414c8295095a060413980091dce26345dd89ad1bc63b5c757804702be05ec035801900e6356400d83310076018c78683331e26047425786c51e3d006e06b8083003501ce70380691612289c731808301ae3e7414c8295095a0024773898d1bc6057c4d68eaf17763b5c0bd806b00e609cc0c086230c5e01c413f8c7918f6015405c86f1025e24541988f1f06c2085c7864073808e01c40fd81a118ee0cc434a86af013a006606380b480130a640348f9d00123c0c7db8eaf038a02d2004c2991c0e2c240348a271cc6035c041827f045e05ac03981471bc6011c0af80c900323b5c0b28bb71d5e092c0358f2301e61b0c363810b0efe2c84357814f08623c6404f84f300123c4a039c29505323e7458480691c0e186c0d08a271cc612b403980b5824e3562039c16b045e035c041827f00ce010406680790d421a8c3bf8fcb01e604ac0af8f1f1bc603dc78689010a42102c78984291e3101a65848e071c6a01a406a80b5016e3b9c17f8f9d05320a540a3862d030209cc0fd8213043e20341ae8ed71cc63c7c042822b02d204f46ac8041019a082c1ff82df1d5e01cc0dd824f1e4616f40a886a30d9e3d7403c810d086210b41d1849d1e261be478c4151a0123f740f081510b5613cc78c8f791b923c4c78682a3886222a2105cf031f6e071475740b7816a263405b40b5816a02de17f8298816b381c6f180471c6a0354584827f016e07ec181829504e60554731815f016a3b9c06488ce816b2c2405b8303052a09cc0aa8e631f3a07ec71a821b041602d476b8eaf064e0ffc78140b79c0e378c0238e3501aa09fc1518ee7016e3abc1938f03140e1b3c7e580f302be398c50e8b568547381c6f18047010238d4584827f0192190c0bf8165176e1c8c1258eaf04523c0c791816f0546191c731815f01aa207c3a346479c0e38d406a8b091f862e7c21684330c8d190e6f18e07161209fc76b864302be398c0aa80e916ad191e790850d1e31190e0ff80c91c0e011c71a80d5119d0d7606a827f00b60224321806f2006081c518830303360e8c1fa8dd506620d74786804f01ee11ec62486ca8c87130c0848844842f020c02780f70d86042c347821702f63aba10bcfb71bce3c0c10b8ed68c370c0c14c83a30c3602e46ac461b86060a5414c81a11f3a2c24256861b02563c7a30dc3af076a3c4c2908f0c8be71e2439f8db6831306245018815092916b60cb853a822713ac08945a989d62e022b8c46509c6124a2b1c46502a6138c399879d0672124a287c01f1c01129e01b8025020d0fc60e988a0879f0ce439943918292345c7c685ea86fb17cc51b42899322246c0788a2484f7018c2bb87ae847309a411c414b86aa052a132c80f051107e6311861b0c5218bc5a641f382aa14520c3c0e91f5101d603a8277030e) (ReplayFast.packedGroup 6 0x5dc29289d9142a29c4184861a8a4b1a14292417794da2a9c0bb8af487f7165c26188cb0df21d2c28b882f041e177420a83fb0ae629422eec0630f5d112e3af80ed026e112a2b9c5250bba357c78883b31e4514965658af9178e2aaa225c0c31c0a15cc17f82d50192192431c8295053218bc314862d03aa3edc09e8327055a002437c8ad50a2e20bc107844b05ba1494538444b8bfa3ad40e28d5e841f2b1c581852b041d03b616a859705fe03b409b832f0e860a5414c8bbb086618bc31689ad00121b7412288990bfe17d42c189df0a2e02f40d0850906960d343ce844b0aba08b45868a0d19ae28fa36ec8cb0df21d2c28b882f045a112c36e40ed8ebe03b43cec68d0c111b7604e86dc81db04dc076422d988a08b410740ed818638142b982ff05aa03242cb86490c720a5431786290c5a075415680090df2112c28b882f01da1574622835515691d7e09b87428c131a1c53b4573818615020bbc7f102ee320a2aec6090f021d7c2ae89991881157654f8a2311c62a922a9c943125e2f1c495439381120c6e047841486270d5461f8872860704dc002422f8aa61404390419d86361f3c1b8851d0ba6107402d822f033a0292152c3130ab2157210ac303054a08540d18573052603fc1c9479589e23ac2240c60b09011b06046808904490a960d185d7052e0a943168a5a854b068c10a8297054a18b41ba4433943a10ca33ac4e308ca16ba282c6770cea36920f0ccdd03c20ddc28245279aae357c2d58d3c89af033c03c449b8f9e067424d8e2887270d9428441118ba62242072c1a306d6039207ec19716a5039618180fd0726044431680e4805f00bc293418181a2060223fc0c70d8103ae13080ea867b0d7455d42e98fc611fa0a8c33d02a1075617481d4848309040d7438f858e0e3a00dc2310035080e12a820280e701cc4b04393842a0e4a039c95d00e6135c4b1478986a629f23bcc62d0c4618bc1a588990b25134e1aa83531435133626f8b62816b230405a44c9899a134c264475d8602174448285328a4f0bf401b80210a4e0794062474981761e7a064c0c90867280c14a43a788660e9a3a3c4eb11911cfe04d8db48e4f175c03d47258bc6054a380c26704c91bc634186e38d16282a367c65511791b16136810316fd154631a86610aa22ada266caab099a2a8a34fc05702811a56271815c88ff13ac5b9847f119100e601c8025035902d605a8adc8b6718dc33184670c610c7612485b2856b0ad415c831d21450d8e28e849b092a124c1b185e28937147423484310bc60dcc24d468f8442187c111465784ea0c5c44d8a5488ff0d7c2f1426588b603c4132847e8c8f0e643994643972a18f634189ec8a4b1b74292852b14bd187e02d81ae89fb1b8c27e461b9aa21e6c6ee424b84960fee1fd83f907ee377a1fdcf0b07fa37821b6c36d11fe0fdc1fe8cec8497378c78c83fb1e1908be125822e8c23092c3d0421f8496087a105c24b041506ee12581ba816f092c05b40078496001a2b1c24b0ac5178e125879c822b092c08a42a584960a921c9c24b0725090612582408023092c00840e1849603822acc24b0ab116de12587ba825b092c09642af84960aba19fc24b067d157e125909c8abb092c65545538496154a293c24b186514861258d248a2b092c6ea451384963332288c24b18d914261258c768a0b092c64545018496259a27ac24b0f7913561258bf8895b092c5d5449984961c0223bc24b163511d6125892488e7092c7c5443d84963d4a062c24b018900ee125803a8863092c7a644178bae20d2202c68b13b110062ab8cfa87df18c41d4c24b0abd0a9e1538de6872f092c044894b00763d341c0c3630b5d0db62828ce886c30ea4760434986660d621a1c423115107860f08296865306f4595430d99ee34546738d531aae07746ae42598b9e2d7a125c8d70d1a1a1c481859b111507e628c8b6c83c318bc24c41b78386347a04cc7810f16404c3848719036d00761a98416800f092c1a4862f05fe040c16a828d003a001c24c401d80c615dc48a400785aa1c9c081800705fe3e741a483270c46100433987ea800f092c00384e309d6040c1a486230c5a0bfc16a8f9d06c20cbc37a801d0df2277c2c9401d86c20bfc08182d51f3a0a341a4862f0c46100400384eb065e1bd40f0824b04e618b400e80990b4a18042c940998aee0d2c7a9401d800e138c27584c302060d24317801d0c461004139862d0c520bfc16a8f9d06c20a343938637070a01d43a483430ce614641cb81f91f5214f437a80b9061a04ac194825906120db404c84f508790db67308e570542386a194c63d0d06325c4fc89e514021a7c507424b83c20d24139862f06c2040c14682d50e4e068401d874904960d0c1a083290ce618b4146832712020fbc0ea8b3c86530b541a4862308020ca2125c63705aa0d2431786290c4618b4200800709d60784081828d0346092a194c1fd1169092e2d281fd07020ab20f0c00709d60d24311840105fe040c16a8f9d0e4e01c603f8215179e1692003c3490c5e0bfc08182d51f3a1c9c24b800700e212b4508814080e3040c14683490c5e125c03184950a3a0b5439382730c46100417f836103c200ec1b3807083f316ec2e0824b1bf1075612481f880e30a3417f80708187030c18f407180c606b42d28ac308e500761a4862f0206)) (q (ReplayFast.packedGroup 6 0x1616a80b905fe18e40048791000a098c136823f023204dc10f861501cd002617f82d5000e0cbc166831f04a218142e6837905aa0b3417f832f0172030c18f82510c0a190c2e282490eba02ac12682290192001c24e81c3053201cc0958009043612ac46f81c714d205542a48dc30072209472a81cf1ca500e66fb82b91c46389c0ee8e1880131714339803907a60db415882b300120a8418589e28073173401c87c480e7078c05e8141096a237c07581c500e633c46bf8d831afa35c468c81dd19fd03ae07f80ea838704dc32181c3089501ce14e8072859b0bfc19780b905f609bc2888b090dfe04dc08f839f097222fc21f85390bd22cb43a4421b84360b341d683b3038a3bba166c1c5195d0ae672283b31c8100261868008856733cc6858d111a0e338468081dd1a19071e0e281c705b90ac60aa8d3319ea344c6988ce503ba34b210fc653057205f42c5821e838702f407f81c3038a35641d88d52817b02f415883b5076e3bc2158cd4b0762351a05ec0bd1a990a7614e83b11a7e351c0ff8ce8853b352c67781ff1a8109c6330855707bd078601b837e825b04b40f0425794261a1c50441d594ea294c2248a6e8173001c05c41ad8bce10020c1c1831a5505560aa8ed080ff0bec03f41559a6e0ecc76240ff81fe34cc1da8ec081ff0edc1d88d2c81730d8416a80b905fe18e40aa82b10b8a06b43c88441051a1bfc316827101fe113c28a82af0b76103c1f4851e835b075416a82ff09e206b402f80f904ae17142f3860484af0b542e282ff04c218040bb808d02fe200c26a851507ca095a0eac1d505aa0a7409b854a853b0bfc2e2800505b21d0c227862d055e16f45dd86048423200c0bb41558422055414680ff088209c413980b90b4a0adc2e3800f0a26095c1be85f1018908460aa81d583aa0a320c1ceab075a3aba0aac2d5042215d42b781a7033e055413782fb01720bfc31c8515030607b406285f107ca16ea108c1550b4a0b5c3248b09026e197a0d0cd73042235e20bbc5bd0b7e023c1d4415585aa05dc27885a5034e068c0cf80b9056e055417f86390a2a06b4265828f0306059422541838cc219f46d683470af505de16b854b05fe055416b832f0172198431c8177056e067c0d1856f0aea1c8c6d885bd0b8210e405b417782aa02e42ab82ff05ae0cbc09b800505b2030c2b984ad0b9606844e384110b820f84284415581722eec0bb81550b4905de0d1817682ab0cb41c3815482ef277c6d6415585fe001416c89ad0c5a05544ef8e330b8505562e581a1030616f404785f10a410536030837e817b38ac77d40b985aa0bfc05c80bc81d7154c69a40bd85aa0bfc31c831901d61e44254862f0c52188c05e832f099613c40a6844a817b0b5407586ff017a1e4422782ff053203fc25482710a2a09cc18c86010dea0a74193815502ee132c239839b0866078c19d8c93038e06fc691429d863213c2075c31905aa0bfc27880eb035b3e7418840eb86320b5407584f1099602f402f81ad0895097e2f68b2c835b05f42ca8585165a06b2075c31905aa0bfc0758f9d09e20c420bbc11f04bd03ae08f80bd02ee03ac18c82d504bf0c9c09b84cb05660a7420289da82ef02f413080f904be28b408f8177064e0bb40aa4177863202f430080eb04c2017c16685170a4a0a3c17f879f089e097c51682d5064e04dc23984cb0876220c0bb81c70aa73b0c1d98ece8a4f0ecc757452585aa047c19382b28a2f02f4130805f059a0c6427881e2859b15dc16642019cea37141008e9a8633166c05e430b8616070c0e2852686170c2c76983191dd90c2e0e3830a889732cc2258d35039e3a8a14ec517053a36ac71b429d85420a7471e451797223aea225c1c3038e3532219cd351d920eb476743fb8abe2cb21b0c2d506970bfc05c421b86c2086a188cd0302810b3662b837e842b26b47db832e817b02f441141f18d121a0c4bb41779a8634d46878d6903e20c4205cc0b902ed044616a82ff053203fc25482710dfe27ec088417782660a62088c111042a0d9403f8514817b22d405e82bf02ee0bfc05c834a855b073c0e681c71ce5086e1568d3282ef0bfc05e82bf02ee0a640eac1370b1905de05e82bf0c92197c2cb819105fe18e40ea83fb026e04ac3a18295059a10cc31786290c5a09cc13889ad0436160c4ef81a102ee083e11686850d1a29c20bbc245057e192432f84c30bea18bc21c843f1ed6145c3bc834d0896154c1078177102e1574506444b8d1a149210dc98d0b2e19242c986f90bba1d2c20a85170a3e27fc10d85d887f70c9c0ea42ad9a5a0e9469741d5817a0afc324865f05fe18e419781370e860a54166862f0c5218b40ea8fb70186381415686f908960fec0e1830b8616353c2d58d3a8ae73edc48a807f004a030c2af86ee86c30d841d983ad1d7d0d861b08ec68a93372c1d98dc6807f010401f80028897073c0e38e990f823a821fdc5491a610d2e2c6813905310c2636c86cd074a1b42116c60914d9083e116820e86071a144ee40bd817a22d2076c445152902f645c8303098602f42cb83090d1a03b2184c553123d03b63428940817b130c16a82ff0c72165c076844b026e0cbc3a18295053204f44c68bbb086618bc314862d032226b400483fb048a22642ff85f50b06277c28b80bd03f6068410d850913fe0d2c28f834d07ea) (ReplayFast.packedGroup 6 0xafc00e829d03fa0c1414788ef11e615340c286871476065c2f288e701e21e04554901307e6026410d41858a9a29340cb85e511ce03c43c087cd20260fcc81e80998292301200ec01d12d624fc0cb809914aa200418b82f90286074c16b832f04aa081438187070f0a1ba41c481630bd60d3407781f9155102664b5893f032e28ec04c87cd01e2163c38a878717120e2204cc24112d624fc51d859d013209bc479401d832e23bc343801d11ea03c40c2858914aa2b6c0a187f917150616526858f0bca1c5c305859d0eb211f453c401d803a0c5c17c82d7065e180c709401d8d0e3eb40cb856103560b2c120801d03861a1c52688ef180a017c29e81491f86394200ec687149a23bc53c8185030e007457d418787c61bf20c2c6610c6e23bc602805f0a7a0524728846b030e061216bc6510cad0ab604b88b484df19440d64097812e3e640dfc4ef0009025e32682bf012e166c2a3812f037e22ec137868514e226ec0e68aca84df2b1c4db8a6d039b065c18941bf91761a3434389c914ee065c0df41c9832a09ba0dfc3130d1a2b620dbc1bf055a06dc68d41bf839206fc0e68d2885ab05244d842cd84f2326a11ac223044e05fc11a42cb92f22c544a789cb0132293210cc355133502660cc809881db09d418b8218817302e458080ed14e90b0e28e8412843728ec81e89b883ab075410d41bb823201dc0dd81b90d0106163288184835b1bf437c81ac857332641a442b38a06050214ac8611055090608c84e30e6609041ce82770a02082c2f1869e851f0abc596428d82660f220e1c663051900ce00f803306fe106a0aac43102a901f634181c300fa075600280b78caa167445a407d80fa2c5c71886f080fb23c40ea829500fa0c0405b41d5962e150c3418655051e075214ac543052a2c5c478807d17e61a0c03e868b0aae179c4508a3d05ca074c15942958a862c5c34186f11f5e19042bf87ad0cb21954147c59d13d5078e18085d704c20a5203ec5610caa22d403e81d98b3a001203ec07d03b207ba03ec1d903c601f204cc09911cd01f615c828f03b2068c0c8807d04ce1a0c3eb8a928573068c2f38b2d03550a3e0ec8683133907660ec86830346195458b88b503221a2c3788b530e2a1e1c2ce856b06a629c2146c63708ce121417441a383d60b1c14781a283c70b1c0f141a383d6068c0ec828d0a85068e0f581a30f22086a0eac6550d1623bc3e681d504210ac60cc809b1b71003e330800e8127119c04940fd858203f20c7c55b031d0a86234838080b301641cb40b18c6e02c214cc23d074d0a4e130875c850318fc32c41eb83d61a0c14c829303ba0a041ae81970caa0ac413487d711e50a060ee835d0caa1a2c45a88f31c620a7450541eb8caa22d4341828105320a4c130853303d6074c15083f305620ace32a819710ee1a2c3d5814918790ac63458a3c85430e0c1508655032e14ec1ab87cc854309fc1448a25032e0d5c4e6429d859e0c5c0fe42998caa22d41498b17051b1b5418a828c852b2cb42ed85b085271a0c1c182930502068c34186df1f5e1a2c4a0809b052a1e2c38487190f1e40e419142958caa22d462f859d0c790a4e0d1828f8f222c5a140c1dd06b909ce1678db48347068c0ee835d0d063ebc345865513762a2c5058bb3116a38c438a8aff0a6e22840e9878f01362502137c19712a509665ea84e6849b0d5c2b542499bf638b46da41a38caa068a120c7330b162d9a007c2b7001e1544117420b88ca138c105423f8d061322117c37706ce08ba0c7c277031d08ee23284e30ca604647d34235862e32f210fc68b0c7a133c565421b858e2c5a10ac2af0c09084607886070c1e19620f9c0f1114a37620f1c2c512f907762ca854283b30b14163828083ab26ec1618a0a839f08ec0ac41c78ca618c425e82a90079068e34181a303870b1437141a383461a0c3458a8b0d060cf4345828d05aa38b4477896d032a1cfa0d6c5c50359068e00285a31169066e0b886da82ab19841f7411189c62d8a07fc68d13dd03e622d84c5105103ae165821081cf1f8c07340b78b9202da073c3a90b6503862e780c986d221f205ec7fb03b2216205ccf4903a902de330807a812700dc28c83e903e501fe4e18ae680e72bec341838280bf325c17b87b30a462b6a002c2d50696001201cc3450979001617f82d5000a18a414a86630c3a189c05c8137023e3e9a002c0b903ea00e43c8805f0346066c00280b90ca609b41318639000e24dc1c9826d0c72312c120405f807202e41318791116a1654049823e8073001445a85cf00be00e4038c5830c09017e45a826100fe00e405c839f08e500e601c82fb00e100e605c800505aa0bfc07085cf04b2236c03982950526017c10a80c9006a00e430085ed016d01ce05c864f05fe18bc31680bd00e60a6410a8ff10b25038605c800505aa0bfc07080e7052a017c064819f0b49039e16a800501c202e4316827304de16942bb843d19c60bc41ee80b905fe14fc03940e182221692064c639051e038407c85b6800b02e40fa8004801300242604005800a22d205ec137023e12f2004c125096d001605c81f50172001413080090ca60c9c11a4009817200241cf8009000a0bfc16a8007017201cc29c851f0c062d7a039c073052a18bc311883680e7047c09b84b88073193c2ac859280130014130807f08e5)))) (q (q (q (ReplayFast.packedGroup 6 0x395406e80bb140600a405f87e909e61bfc6d88ead057617cc1fc8dc4821b014c75483bb0095000609b8eb11d5e012c1d18001021a1a8409984d71a55043639a8fe90716005c08640cd9d5e04dc75880531d52012c08f8e2105be0e8c06680e387763aaa066c0cf02e20004120884680a73abc0298eb3084a04dc7588545023e388425080cd02e2395405d84f30a6204cc3bb8d2b0d4a2962066c0531d6604dc7588eaf023e38840668f710d4e296416f40538266014a06dca6701b1014e08f8e211d5e34ac52c86a11fd21cac0908e5501b2127406f404b826e012c7548eb100a634ac1da864300963aa406d8bd91d5e014c06fc53d09e634ac52c86a10e5613ec3f28eac81b73acc5ec8eb100963aa4099811f1a5638841da84a105b1012e09b804b1d62037c7558eaf0756038a025c137093a036c06f8eab00863ac415c8d2b075e051c0b08f711d5e108c0258fed0d521d146e280051295012e06d80df1d5601840218db707163ab419884090a2605342aa804b0495051e06f8eab0086342419d8ead042e091206dc0df1d56036c06e8e211caa051c24e80d91ee20b7c0b0c7971d5d051e02181e101b6388406f8eab00c2304c60a81471d6213c432d856d1035051e25182d9075e08d206fc0610086304c60a8463028e037c2a78887103619242658794828f00144a3404b81ba00140a3404381de11e475782cb1d62012c1128eab023e388418183051a56033c1468339055a040c4ca891d05e613643b087651fd21a9c06c874500861ff40b042f3893a12841d0843b1d650ab61128eab051a0ce4248848b1d5e0c1469580cf05963ac4025811f1c420c0c6098c150a8a3acc21d83a11ee612741798e5501b23dc435387450086371473a8089055a1c92179c0610116037427a8a02851b0c146958eaf05963ac402582251d56047c710830308f23aa44648a590d423fa417982f7093a0a32179ca590d521d44353876509b20a3c24e82f2860b012c029430387620edc7548d2b057301847ad4225823e089423282cb1d623abc1d58385009612f43258642851b036405d8e54844b0b2c7588eaf0756012c071c22505b1012e1658eb11d5e012c15c8ea911920c0c75583c901c60a32181c3c11a562964354875105ee0a3c75684bf0b060fd475a84270f4d0a3616582b911923aa402583a31d623abc23c828d1d560f046958a590d4e1d9426c82f78a8a3e8c759428d85720b2c1c2828c85730e8c1658eb11d5e11e41b4835f078a0eec6958eab048a0ae4112c4a3023e3882025c2cb044a3aac4da849d07463ac47578479062a37140258ea906be0f1469582b98f2e085c7b887651d5a13642a28eb305d2092e72a811f01b23882025c77d00960ff415c4225936a0e8c757847907820eec6958ea91192011452c84bf062a1a8c756824b0e5e089216fc1331a550b2e27582df07ea138c16542df9d5e123c75482df08f2138c09c8d2b008a2964351872f06920d64755833505e71be475642df876604e469542cb891e3aa4757847905963aac09c86f91a563ab41d9804504a729641fb833504a50b2e2478ea91d5e11e41d2833302720c546958dc5008a29641fe825391461a8a122c3151b8908d67ad8d2a844b0cd41ac4217875e23ec3a24213848a42920e7c27b02b906f60658893013d06ce0958e2082f70ff42c04121817613cc28684fb1d59038e25181211c4101364018e9a809308d419740278cd2175402680270aee084c20e40278cca198402687f70cd6198c31486250c3a189c1fa85d503f60bdc1b28a110d361ae435d806b01c6089c35b86d3009216e401386d90de605b40e740e38cca19843fb86bb041a06f435f404d8c4a0dd433586630cc217540268225173611540718252809b19a42ea8577083a26342ea86690aee106c0fd841303660bcc0268599040d013633186611ef23f841e5869b0d7a1afc36c87051ff61aec379842302f610e42af869705be05ac02641b38cc6198433485770baa104c7bc83cb131a176c18181b3042e1b3434d86bd0d7e1a5c18487051ff605ac16543038bb6198c33086690aee1754815841285e7161410b86f2805f00bc062815703ca0bca17fc75909010bde31a85790cce18c2178c2c713010bbe16082ee85d314341f54085810a273a16bc4f30a7907b652a880103da184417483e705ad0ba637e82e885cb065c17242ed85ca26fc0cb895485d303b445a42d7859e0b5a172c9bf12e10b4600282d10ad208b2168c22d0582007418140ed8c9a0b440768f9885b30b6453142dd8c1a21aa16cc68714bd0b361d6803f807e01e2165c085046e01b20dbc6af1fd600520aec1b70f2502d6418876a80ff01fc05a8ad081fb11942d7834d02ba14744338af701de19fc4dc81970ad61e2c38c80fd0516007450442ad896612c47b4428f88420fdc3d3426f874a114a0ebc08503ad09067f48735094a10bc41e844284372c247be81ae80ff02d403f41e1804207820fcc431092d05462448151079102f605e88f883ab1f8c11d41a1981a06841d683b31e69070e331851b082d06ee32982cc830b0b1c3d4401d830a165400e4185830a22d200ec185003a0cf20c2c59b0b2e06120c3c945138203c45564185803a026642686870d1a2c3200ec2ad03b2007204bc00504c606ea00ec097003a07543e9401d812e2384156809703aa) (ReplayFast.packedGroup 6 0x3a6c73a84a102f2066c23084fc802734ac0678012802f00046fe80171caa057c00540178796006400b86931d65006600c84351d6200046fe8eaf0016057c72a81271c4200a43488eb28053032c21284a101b500667588eab1d5e0eac7558eb1000237f4757800b02be39540938e210d263acc2a284a3084605c4120810d0ec21a0c26d40179a56031c009ceb11d5a023c0008dfd1a5601040338eaf076e15142128079115a1a8435386a90e6a1d043b2875108a20fd400b80131d5211ec39484d91d56237c25f85a716e6160c75a80c50452376c296889f0efd005e75684390bf23ad2009ceb11d5e151469583b7084a00046fe804100f21aa43a8845107ea1a9c3b288ad0bee1ac42798b7300260de400c8eab03ba127c26d40139a563ac475783b7000237f402080790d421dd42a28425115a0eec755849f0d0a14ba005c00b1d3a01fc695801700d2018c0008dfd0026035c72a80d51c4215dc01485b503f607fc02640299a56018c0458eaf182630540c183b700860ce413d8eb11732121c08a400b80fe00046fe801301aa388400b804b00a607ec00583a30306010c19c88750741002e03f8d2b002e01a403180011bfa004c06b8e5501160354710800b01a63abc065804700521d141fa83f90d4a3ab419d851305d205fc7598e9b084a084c1938eb51d4e05cc042407f800201fc6fe4069800237f4034807f802603540f040698096027c029cd2b000237f400980d51c423abc2da83b702563ac2009c01700963abc0008dfd008e01a4758807f00a6004c69580290e8a16d41fa86a303f63f2c07a80f308f209fc04f857705c5027e0fd809102ba30ac100401987ea08b41bc86f9089212740ee84da8027005c5748eaf002e01a4758807f00a600046fe80471d56004c1fa809f01ea1b0c365810b0ece0064759849f0a8a136200cc33b000237f41748df307da3954279850b02d60064753409f80fe005c19d801307ea015c23c83c506f5004e7578eab0846005c0348eb100fe014c06580011bfa011c04f86af0d6a1b1c3a880f508a211e426283c500260b62029c3ab00a63aaa03fc0691d62005c75780cb000237f40238ead07f2027c35786c701ea01fc695810f0746140a087c017000237f40238eaf1d623ab41fc807f1a56032c04f86b50ea2108422884c5118a2ba4755407f876e00a2034c01700963abc06580011bfa011c09e8d2b00d23ab41fc86b300521abc1d181830d8e1c2c19c87f501ea03cc7598479024209ec1d084f11cea05742cb819710ea01fc0e1837880d304f469580171d5e032c00080910172053c7558183059a1a8405c814f1d5605843f28eb2802f3abc75486e71a56005c1d88060802f3abc75486e71a5600046fe80610e3a1abc36380cb08f6076c00b817a80973abc06580011bfa011c09b8eb100963aa41d8847b0e3a05ec3578017021d012e09b8eb10bee3abc0008dfd008e012c75683f9084206f41db8d2b00ae0f6a025c04b067204dc75885f71d5e00046fe804700a601a47598545084a06f445683f51a5612fc02b83bd0f9501a60258053067201a45748d2a80d3023c0008dfd008e1d1401483f5097e0ba40b6404b826e3ac42fb8eaf019600046fe804701223aac1d58423037a0fd41fc8ead011e0cec10b840705d20bac6f98e55092a13cc0348d2b00960b32034c33b00ae288403442179d5e3aac2118eb1075617dc7598545115a115c695874d048207860938e20826f04f475780011bfa011c69586e71d5204dc3a280290d420fd41fc8ead011e02e40a78eab02c23acc0598df302db3954279804a82c309040d9414f87721be209bceaf1a561b9c75480cb182630541d1818300a61fd47568eb30d661abc38581210b0e15f42cd8075867213c424380750c6104860008dfd093a12bc12d8e2081730f0c24e80011bfa02e40298e2f095e3acc710817119923dc4353874501c502e675780b91a56138c00940b9893a0cec75580b9019600046fe804700f21aa43a884230d421cd41c5801703661e5c7b88423011e00046fe80d917a2110c72a8ea71d660044174847504860fd475a87391d39004e5bd8dc5019602e419d8eab084604f4093849d1d56023c71084b9117e10dc0088229002620940b78e551d4e143435584ad0abe217205cceab0756060c030c13d1d61014e1d180b900a6018205cc3a31d66048428180b882430e8c19d84350df2048425f84f30a0e3abc24e80011bfa109409b8e210336113406d81479586371209bc3a3000212bc0218b6100ae0dea090c3a30df2127421a840b1d5e3714065842501b63884281804281b702040008dfd01aa05c45d182290c2102e6695805307461be424e80011bfa010472a80b907ea102c75780431b8a032c710815f01b6027a05cc4bf0f7e0de4757859703ba165405c4053874638bc0298eb0809700046fe815f01ae1a84351810b0d5a053c0008dfd02be05b40b58eb31d4e10dc25684990095043606a84a50a6a110a071c13d1a55033652c8a49051d02ee75883ab1d5d01862818d2a80a70edc757404b9d3611fc74e40439d5e34ac1db8183095e3ac2014c745018e279a000c0531d523abc025811f1c42000421180e28003033475981371d62000424e84a31d5610ec2a04001819a3acc0298ea900c23abc02583a30086304c60a810d1d5600040b781691d4e)) (q (ReplayFast.packedGroup 6 0xa7c25f85830b750066059827704f20c042e580190d8200ec1e78110803302cc31680af01720adc00c40b9822202cc13b8279015e198411781ae816f0a0c02740b38cc2155c39040af86021b12056c5cf116900de1678037023606ec329858b1b9900de13c803708e2007427284f902721b2401840a5836e0282051c17d0c3d027e12c8c4280ab089c02a86d6813b131c59c409391421692010c51d033a0dc42e981010041022e34180b7043d0216003823e80ff1a3450640758d1a27da037c063104d01ae00e82f113f101a6343804280cb03c4030c1970516091c17f871680b7040407d80930a02039a029c06b03ad01461678588807311bc01c404f962e26e42cd88b2809b13b400b404b8d1a010a023ce070cba385a021c85303ea28a445c84ef142a13b400b80051316165c0e68a38808307b403e403f852220aa01ac35105b100c631a8590805301bc4b98193138100965c2802b18050086052841c803f03c449d40198062023400f808f0362172c2e0401791ee22ea008c13302b9002e4dc82c114110006008801900020eec7544001802e3ac400883a3000237f40148d2b0082002c756847b04a63aba00bc011077e0062008c0291a5600947548527006a3acc00880251d5200a46958019002e04847b886a70041005e0128ea900163ab400b8011000200946fe8ea91d6211ec0148141022e002c75680351d6610ac19a8d2b00820d64396872b07aa100c27981571ca900d600880290032000425a84ab02810046757800b1d5a009475480291a560ecc52c80cd0d421a8c395801109f602747594025805234ac00c8339008612741d08eaf083e10ec75980251d620edc01f402580320ce4021849d0742305c012812b003210ec75980291a563abc0678eb5083e0004033800b1d5a021c7108171008e00d474e85fd04620a645cf8ea702ba0a6c0618b250aee018c032821a808f05c40148d2b019e3ad4033800b1d5a021c0008dfd1d361f6c04282370d4a21047ae8ca70ef619ec6ed85e10a56111c1ec4035803210ec7598e2102e200a469580cf1d6a019c0058ead010e011c3528a170069011e00c843b1d6638840b880291a56033c0008dfd0082019c0058ead010e329c1938ea7047a0a642fb844710ea1dc40fd81591b89010e0008dfd005234ac033801900163ab404385831d6a3abc0678043008e3abc0058ead0032160c75a842d005234ac75883b700963acc01fc545007d012e01480430032000425a8140808f1fd42578eb31c42048406a81710e162eb450b82311d4e0c9c74e40439d5e00642c18eb5067200a4695800b1d5a304c60a83a105b2161c2be843b076e3acc7588075004a13b40958e2102e22eb40e7823d006b0c9c753402980322ba400c83c1000237f4754800b1d5a3abc1fb813d1d6211ec1d88029149e081c20a40299d52002c7568eaf027a3ac41d880011bfa013c23d86e109e60fdc00c8b631c1e0bdc52840199d5e3aac01a8eb10032049c69583af000237f4020800b00523ab201fc00b1d5a00046fe8041019e033403c8ea90d521d4422883f507f2051a01ac12b00333aac71080350032128c0304019806a0064710800b1d5a3aac01f8db7027a02ea01fc0011bfa03540058ead066e10a439b873b0cf63dc41eb8897088603645e8829b1d663954753808b08ea2c943ed40359a56060c0008dfd0082002c7568eab1d5e00a606780790d421cd41c640199d5e0fd40058ead07f20fdc6e28ac31d51005e1fb8eae802705e45d040118cf60b5c27d400b80263abc00b800b1d560efc37c400b802606cc2118013002e00940058ea9003234ac52c86a11fd21a94067806708863acc05980111caa08a404181691ff100960008dfd01aa06ca00cc13d0025005e0058ea90026005c3508a5901c5005e24e800b1d52004c39a8fe90efa3aac25581211d65002e00980011bfa392c6e280b9029e3aac757800b0196057c72a813d1a56060c01f86a10256388412080b31d65004e00b8dc50026014400c8eb31d6200046fe80a708163abc75483b10a8a11ec01284d909420782012c0011bfa1d847f48dbf03c1004e00c8eb30796004c7574019800237f400b8dc51d6200941fa840b1d5e3aa400c8d2b14b21a8c39789a51d56050425a80de8033009400b8dc508163aa475783f51d6200046fe80191d56269439687351b76078200cc025002e371400c80a307a100660008dfd002e3714012840b1d523abc1fa80191caa035c05280011bfa3ac423d804f0762014402d8d2b1cea2964351872f1f960d6c0cb80f6804b005c6e280ab00523aa400b8dc503f600d4012805100b60fb46958e750b4e004411481e71d3605e40ef86fb0d4a008201ac017014e3712014c017028d008652c8eae8033005c6e2808f0002006475984370a1a031405f8fc3006a008401b80e91612029c05286ab0ede10340f282fd08ea090c1b7868e8033006400b8dc507963abc0098eb10a8a00046fe8a3108163aa4707847b1251006600b8dc507963abc00980511d621514212808f000237f451883f508163aa4027847b07620064228874f1fd61c2c39887630e5236fc1ac835b09ba3aac710833100fa10d451386510a020ad200cceaf1d62005c6e283cb002628c42058ea9076200046fe804f07ea400c2a28425028602bc05680d11d3a049c106898d1c42) (ReplayFast.packedGroup 6 0x19b430c801b169616142d28b550bfa01fc59b802d01b60f0c5938221169e03646f38b0b05562f34045402d969617f41188b4301a22cfc00a869d0e79006e00986350c6618e4033802d196216142d28cbb074601fc0e58c7317ee036c0518aed01ae32745ba8c8917620ff40b7801a805b161400986350c66169401683c901be108c03b892100fe04fc4548c7081bf01dc4908cd30546328a016c0770ce219b406d82270442244401680cf83962ffa016c02d014b072c603402d9bce007411881cb17f62fb40a282a705562fc40b78b9c802701dc338866d18c22ccc2c58585019e316463583ad014a03945b580130442379c00e8c4d054e0aac6288ba5047a05bc016814501be3152009c0771666162c62c858518d631840728b6b014a2fa470e86350c2e18cc336863905da039c1878c55122231742dd90bb0e1a1cdc61a90090025039e31c86350d12177a072c07718c202945f486350ce218cc33686390122038e11380d4814b01dc31a863901b6028c0d58c5516d607ec05240df9222317206dc06312fd035e03b86350ce219b431c817d0556379c34781aa807f18d431c88610c6e128c015803f1639020e09383c1078e04cc5d48c7318fa128c041407780fe01da012c02517d901de06b8cb6804b127431a86330c32169403b84e50246009206bc32d0c6a18e413081ab0c66035a06cc6330c72065c3f940d797da035605d82ec81a731e41d68c72819b190c2cd820e811f01fc64f870f20260412046c08d011e278205bc68b016d032e02790390085031e1b4841481871bc412b40bb8d0600a2036c655116a1954345868300da25b401d80978b2a0cf2036c0c7018601b4345801d0d06006400b809703b2013c1088940812f1a2c00c801711da194c32a801d098627ac167809703fa013c3d5839107f602ec04240c78d1600743418acb0c7e022c32c40c38d12007406180c70cb2014463440c38186031e028808a8187007432c863b10020c5c0f688810e1a1614596406d8d16010a016c02d00d9006e016801a817f00b43bf4083810631f205ecdcf052d01fe03f88b5004e013403f88b2817711b41ca8539096d01fe0ec807e81730d4c10c407f8b3602f2013c2c700fe09fc043802680ff0074160827f017501d627688b8804f01d445c802700ea22e400e80bb00ea22e434580b880eb007426180bd03ea13b406180c700ea2814027801713b227d40cb835510e61d5c4898787019501d600e859b05a201d405f807f01fe065c346835510e61d5c3c389170197159c3068264818f02f42cd82c11165030e2cb80bc817f1a344c440bd91c20b1c00e82c1017739240054027803a0b041628027001502e600e8185141102ce343808481631a344d740af8d0a021202ac20700a90216617808515e5021e27788b8810b166c578868d15c5020e0158b8e810323a4145406b803a274c160898e80bb0bbc035402f84fa00ba02dc0e500b61f8c17d87cf0ff61f7c15b88cd111a02f43ee405b82060dac02d819f034e13ac0fc405b8a0a04b2025c5c51142179c0e98c4f0c0900b60168683005a1a2c475403583163342016c02d006a016c45c81bf00961a1c468404b917213b427781f50106020402587730dd601740428895166a1f42042c8b909da02bc22f81f5117213bc276804b0ee61bac3b687550106020459a85970f8e11f43ec405d80961db43aa880b100a201c22f847d0b2e2042025c083010e2ca47a58894806b00b447288c311d600d40fa88b6806b22e4041808709fe1db43aa84ef09da219400b8873010900b6041808100b622e4025804d006a013c0fa84ef09da22dc4328017005a2cc428d87d510fe2cd43b48c36806b012c02680350d0e1f8201ac2f9005a2cc4709851b00ba00d4057c687115d00d645c84c3010602040788b350dca1d542418b8b09de07d401a887a809b06fc45c404b917206fc057804b015e0134058805d009d02c6041808103ee1c7c3748b350d0a1f82026c04d117102be2cd87ee810b165c46a405d8d0e207202dc90b0d0e239201ec01d00f900ee3d5868b0d0601f400e88ed00762bfc47e87870f62016c01e808505022b2a02dc68b0d0601f401d8aff11fa1e2c38c854d0caa22d400e81fb0ac2013c0d58c9f071e068c02180f117e61f3201ec2c9012d00ee34586550082010c0ca88b500fa00740fd8561114216740e98005009e06ac29d887703460d340a48f83187900e619c8be0806f17444ea403185aa263a013c68713950066013801900b60c0439982e10d8a10ec8618733073a194c23286371ed21d4c430833f0415009e3998027077600c2013c02709c6046402d86530602119431b8b630926040433986690d82097401c818d0bc500c601382e10e6610ec271801900b60c0423288331bd6143c19c85630bc600ec33980b100ba0af424c8226804f138c08c84650bae19d4425837306021b0402d865308ca123c25e89930876430c2328637006e0a9200cc05b00321194018401989c619a43d18625034a009c331805b0032007423286370926304401e80af038e0aa41cf853f132502be7ad86c880b70c0402d8e130475016e0ea82770ce6158a00cc0b304ee09e40578019011e00ec1a08732803302cc2e5862d0b8202342dd801904ea194c170805b1fe102be08080198b960c0470987330b9602cc31684650032))) (q (q (ReplayFast.packedGroup 6 0x1f41808bcf04c2181416782af009100a6341805900fa01b43d68711003a158401d89750082256c02b80292072255a02bc05700b200ec4ba85c500fa15843c882630bce03aa02cc07d00da1eb43c1856111ce06443c880ba80af00ec0f8405386a20332004c00900dd011600485fa80670024604403180121ffa017c0091ed100860048678802b005427488b8802b02b42758015005e008403e833c805f00bc089810301de16a400989b50066013c487898f135200c447187730dd6059c04880e1116900ce02285a906d2044c01982c3079600bc081851d09d6124c22c80ef00260b9402984f70eda1c4c145858f00d5014e2d489b500bd01162758020807f272c1348a4c80670da428e84eb0926189c180807a805f02b40048bea802b00241b4851d09d6044c07d849302021884315862f002a17240468155019200bc0f48fbc805f00542e480c902260404275851d06d2124c07d8747136a05dc01790030b060542017c009002a172408980fb02020da428e80c909d6124c315808d0c4218bc0aa80090c4e08740c74015801213ac1b48015005e1474249862f0c56189c31081130e8e00cc0dc80b51f7a031a019c2a101f6178c02c831a805f00241b484eb0e8e14742eb841b06c6124c317862b0c4e18840dc80b50825008624d8020805b0c04288802e8057146c009401b86aa0332009c01b0056004c019804e802701d404380cd002622e426180ed003a02bc0598935002e2b7c02185a102962b72009c013005a3012019c59b016100b6059807503ea021c066802b009e24d44fe80171572099c078809d0eb61c6403f828480570014043801b8026301200ac1030225004e3418084801b016c0024009801204ec03f8013001a01dc33683cc801b003409d8008801b01fc006801381060022006c00d0b0631ca006cc79019a00341d28c70801b002433786350c6e19b402b837906fe0cec10384188013004c2ce80cd001a00545a18009167e0e945a540098c6a18dc00686390012212403b86350ce218cc336863901c62c9a004c0770012004c3368605087e17bc23b400d801a005600980770cda01c2006c0cd001a231c06686350c6e0de4016400d80ee004c33686050c6a18dc3378033001210fc00985ef018900260158015007e12740048b1f169e006c59b800d024a2c7200dc009002a2c7c0158131169d002603b80130cda181401f801b093a00ac0048ccb09ca12bc0988125019a034c0068b96801300fc3098619001203342728399096d002603b80130cda181401f801b093a184c30c83ad0b06002425b8b9302620034069403f802a00ac00980770cda18142fb803f07460114033892100a62ee45df8bbd084a0efc1e18bb1175e296435086a90e6a1d443be845711ba09bc2948bb507fa02fc21c8b5d045211da029c12b005604a403f8c7c808b00540158b1f02562d3a01fc02b002601dc33686050c6618dc2c1803f09e22d3a01fc0cd0c6618dc278834e805b327465183ad167d0056084801300ee19b430280150037160c17340158056004c03b866d0c0a18d431c801b10c2161400a802d0c6618e44d48637154201dc415893101e22c745c681c5170d00b6319863900ba18dc31c868313562a8c1088932802b01dc009866d0c0a160c2c2802d16a20054633402d894a01dc62c8b43038a307200dc01300ee19b43028585003500ae00986130c6618dc30c84c30056042425d803e805700b400986330c6e2ee408f8b970056127401fc59d099500b60168b5119522c7c01f811f163900fe3198637005611ec24e849f167e132c1dd8b42805b004c1db80258b3a033200ac1c51859004e01280130c6a18cc03f801b005a00545a58b370b4a00fc0228b430b060e641df8b55169e17f40514045869a0e1409f83c8807f2cfc61d83c316862d3c01f8129163d005631c866d00ee19c431a81ab0d1e05d4011822310c218cc49081c5184a302c2d283a3045607ec31a86330c6e011460c8a590d421aa437b87350ea2077c00a8c1d0b060e641df8c31185217f43c6818101162acc58580f915ad011631b863904f6244460e8c212176041c7f68045170d00b631c80250cda01dc33886350026006c0d5868f02ea008c111886100fe18cc31b8c61166630d46078c4d124216941d1802d18aa03044888c5d2176041c7f68b8d008b1aa4653402d80ee0114016834318b100b61d182330c6a18e40d581fb00ee160c635842700f21a8437b86ed00a6269c40c830712c9009603b86350c7200940d5817f1f5607ec5228063005a31845998b6b01423152016c02502fe291403186350c7206ac0fd8fab002600b40e28c2516ca3064050c3fd07661e6a016c639004a3eac0bf8a4500c618d40d581fb0c662d2c58c8b3f01420ff435a81b70b4a1d445a183a30f1a160c5aa40258026006e00d8025164e07145f1402583960ca200dc07716662fa40e08c0e8027004c31a86330c72162c00d81ab004a2d2c593858516aa17f43f981c9032625ba012c58b014a006c00980250059029631a863307461692012c585019a18d431c81ab0786033c01285fd0149009603f81cb18060094051c6330c6e0472016c6350c72162c00d81ab0026161401680df196100b631a86330b4a0e8c05281cb17ee2fd400a873d1fd61dec3a782d30d0e060200dc1fb002601dc31a86710c66) (ReplayFast.packedGroup 6 0x7600085970b3e001400488b91bf6129c09c814d1a4201e474140198002165c45c84c3000a00247438295008d005600085970b360262007c0010b2e166c00581970131001e0008597001600140048007032e003c0c3801301e22c4a009c009002d003e00380090d1a005c000800b032e03b42cb8a05000201fc00581970b2e167c45c84c3000a099c41c882d00a60c840078a86800f1a3400080ed0b2e002c45c84c30012001c0fa8017140a2b14380893a800f004c03f800b168a0004009800b1172130c0048007002d004e00085970b3e002c45c84c300121a3400b80f103ea24ec496801b187e3dfa008c0010b361a1c0058009156a03c44a6400d80360162005c0010b360014459400980ea0002003c2dd004d001602680008007065c51f4001916a001c0008005004600242ca801517e6000c32881ad11e60cf4470805f0039000e01d80010012001c5f9800d11e61bf41e580130016117c00188e0801b000401180070012165406a833d17e601fc02840098b3a01cc2ca833d000e000401180d5001200ec01b856b0f16238400880250e3208240198b4100cd002600380010046165419e807f001201ca005c001000a0172004c04f0049000e0008005009213dc3b6871300520152000c001026a001c4cf80030042001c45a802d00020afc47085cf001600ac018803d0e2e1d6438790130f9a3ec42ce800d0012120a006c8b5111201c44f58043011e0062005c8b5000e23843e6802d0186002c2ce800c80430b3c0004003916a00b405580210022000a010c007133d00467d888ef013601ca000c007116a00b4000802f0355000600388e1116a00b400081931f61000645a802d00fe00d44778fb1000e1f344cb8dfb1f7a36d404a828b0e2e1ba438a853702b600e4000801104aa18041028e871d1a08cc0108427093a058c08f88251c3d008603f85cf17de00fc745804900560cac010403f8b9e01fc5f782d7005600841958010807301fc0da806304061c340b281ed1bcd00d603f8007116a00b47d887cd00e623bc4cb809b0491006613583f111e5003e0158044801b01c403f88388017099c13f82f500821f0c00b800b0c8a117442d81f303261c5438785370d3200242d1833d0096153447940098036025a003c1d9116900160068005005a22d2002c039000a001c0d54005801e00340038039067a00fc0068007007200b4002833d0032002402d82bf009e015c5f98051006a23ca02dc005001a00b40038039067a0064004805b00fe013c02b8a110ce9016e00284e3003201fc74480771a41015e0068072809f00cc0278e42806b003401c8019005a171404982710bce00d4302404f806e00cc027809f05e900967d88073007e23bc01b83fe800b003401c833d000a147433f84e30cea054c1a680ef00b6238445a803f0d0e173c018856b004a27ca028c8e100521f5a01fc8e1116a066401dc02d1f6100160068039067a006400281110206040401d80a911de3ec44708073006e0ac2002c019000a0d340068039067a23bc01d8fb111c201cc0cc83fe8077003401188b480730034017c59511690076034805680331674007c8b5001b138445c4009825e0b84399843b001215c4037806a8013138c00482e10e6610ec0288189059e046434a836b06ee0d9c159800d07da124401f400d80120034329801908ca1984007802f0351002600e8103001100762a380190356007401c806b0ca61194028881500da289c25d80dd091a044200ec0390a3a006400e8bc91c5a044200ec8ef00760cf400e819911c100ee00c8fb0803b00e428e801900d619dc03d8a2f003a00ec139407b803a05241678e4e807304bc323805102a600642b884e30e660d3401c805b11c23ec419e801d03321a1c29d80568013194c00c846504da001462984df099a19a400480bc807b00a4142403b8076026c01e405d80ba093a024c7990082148c02440798766033203bc3b7019901c626880cc80df13cc29f406d89e63ea2009c3e3002501ae28c801280cf0074065406380fe074202fc07f0471002e00e800a80b301fc2d6405580fe306a01fc541156214fa013c027050d00de1a980cc805309a4133802880671114066402d979e09842e886050bde17b4062402387e616740118019053a14f402c801d000a165418082610ba200b4010872700aa0b3c0fe80371aba3bac256831d038a17a43fb8000805b00741678c8080470fcc2ce82610b2a1744011860504a2160c0168033063d00b67f880050602015428e80cd005a01640d0848d092237ac1928c6e805b119427188a6804707f41808135027e008c39386271095008e016829300be1b540538023007d017e0bf803f99d62cb2016c3f3179e097c0164025804a00fa006c02500190176012871a80170094005405b804a03f202cc02500bd015e0128a4c8093009456d4041804a2c1201ec025143d00ee01289588053274c012c1dd0caa0cf401e8025000e01f403687ad0f0600a40d181910aca183438880b6804b01f401d806d0f5a1e0c0148025049a06440d14025804a00a40f7403b8d9e0096012806d0f5a1c4401483a3000a07ac0c8803b0082347405c903909a500ee03687ad005234741aa878311ce1e2468e40298a860124014803b0112175c13082148093150c03e806d0f6200a432a81e311e500ee2a180290bae)) (q (ReplayFast.packedGroup 2 0x442cb859b0b3e004c03f800b00062b3400d80608007000403f800b1b4e27140408197000603b450640058002165c0028009001e001c0c386870016002400f8016800f0004004800f000e167c00580050d0a0a240068016801f0004007859f00fe165c00280090032005400e8861109220ac701801b002d) (ReplayFast.packedGroup 1 0x20b6c000800b0012167c2cd8597000a01fc0018017127a2bd400d8064800700040fa8001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27907 : (runProg 6 (evenMask 217) (s27907,get4 s27907 0) p27907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h104 h115 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u51 := (R u115 Z2613 115)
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
  have good : Claims4 f s27907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4256,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1082,Z5486,Z1082,Z1082⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6384 u104 104),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2911 116),Z7128,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4528 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1302,Z5723,Z1302,Z1302⟩,⟨(R (R Z2161 u46 46) u58 58),Z6560,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,(R Z7517 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z481 76),Z4723,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5850 u112 112),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2322,Z6748,Z2322,Z2322⟩,⟨Z3527,Z7735,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),Z5318,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z6100,Z1763,Z1763⟩,⟨(R u116 (R u115 Z2644 115) 116),(R Z6875 u104 104),(R u116 (R u115 Z2644 115) 116),(R u116 (R u115 Z2644 115) 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4314,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R Z5541 u127 127),Z1124,Z1124⟩,⟨(R u7 Z1981 7),Z6426,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z7217,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z4564 u112 112),Z270,Z270⟩,⟨Z1349,Z5759,Z1349,Z1349⟩,⟨Z2196,Z6606,Z2196,Z2196⟩,⟨Z3351,Z7582,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z574 76),(R Z5000 u78 78),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 (R u80 Z1635 80) 96),Z5964,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2401,Z6796,Z2401,Z2401⟩,⟨Z3608,(R Z7760 u104 104),Z3608,Z3608⟩⟩,⟨⟨Z907,(R Z5375 u112 112),Z907,Z907⟩,⟨Z1813,Z6184,Z1813,Z1813⟩,⟨(R u116 Z2703 116),Z6898,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4376,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z5575,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2024 u104 104),Z6468,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3022 57),Z7266,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4620 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1396 20),Z5794,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2241,(R Z6656 u104 104),Z2241,Z2241⟩,⟨Z3390,(R Z7607 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5041 u78 78) u112 112) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1698 65),Z6000,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R Z6824 u104 104),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3661,Z7827,Z3661,Z3661⟩⟩,⟨⟨(R u20 Z973 20),(R Z5407 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u116 Z1854 116),Z6224,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2770,Z6956,Z2770,Z2770⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4476,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1223 96),Z5678,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2100 57),(R Z6514 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7353,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4664 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5821 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2271,Z6714,Z2271,Z2271⟩,⟨Z3447,Z7689,Z3447,Z3447⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z5256,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1741,Z6040,Z1741,Z1741⟩,⟨Z2560,Z6848,Z2560,Z2560⟩,Z3725⟩,⟨⟨Z1047,Z5456,Z1047,Z1047⟩,⟨Z1903,Z6292,Z1903,Z1903⟩,⟨(R Z2848 u51 51),Z6995,(R Z2848 u51 51),(R Z2848 u51 51)⟩,(R (R Z4119 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4278,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5492 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1956,Z6400,Z1956,Z1956⟩,⟨(R u57 Z2941 57),Z7133,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4543,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5736 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2166,Z6574,Z2166,Z2166⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7527,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z493,(R Z4730 u127 127),Z493,Z493⟩,⟨Z1566,(R Z5859 u127 127),Z1566,Z1566⟩,⟨Z2332,Z6757,Z2332,Z2332⟩,⟨Z3534,Z7741,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z853 65),Z5324,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z6120,Z1770,Z1770⟩,⟨(R u116 (R u115 Z2648 115) 116),Z6885,(R u116 (R u115 Z2648 115) 116),(R u116 (R u115 Z2648 115) 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4332,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R Z5552 u112 112),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z6434,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z7223,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z296 u72 72),Z4580,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1373,(R Z5772 u112 112),Z1373,Z1373⟩,⟨Z2212,Z6626,Z2212,Z2212⟩,⟨Z3359,Z7589,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5014 u78 78) u112 112),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5976,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2408,Z6807,Z2408,Z2408⟩,⟨Z3613,Z7769,Z3613,Z3613⟩⟩,⟨⟨(R Z911 u84 84),Z5388,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1822,Z6194,Z1822,Z1822⟩,⟨Z2731,Z6920,Z2731,Z2731⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4390,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),(R Z5583 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,Z6484,Z2044,Z2044⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z7284 u104 104),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4636,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1421 96),(R Z5800 u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2245,Z6672,Z2245,Z2245⟩,⟨Z3417,Z7614,Z3417,Z3417⟩⟩,⟨⟨Z609,(R (R Z5053 u78 78) u127 127),Z609,Z609⟩,⟨(R u65 Z1704 65),Z6008,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2471 64),Z6833,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3675⟩,⟨⟨(R u20 Z981 20),(R Z5416 u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z1866 u104 104),Z6244,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2806 126),Z6965,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4076 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4490,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),Z5685,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6524,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z7362,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4670 u112 112) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,Z5832,Z1484,Z1484⟩,⟨Z2282,Z6723,Z2282,Z2282⟩,⟨Z3456,Z7693,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R Z5292 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,Z6056,Z1749,Z1749⟩,⟨(R (R Z2585 u54 54) u58 58),Z6852,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3733⟩,⟨⟨Z1056,Z5464,Z1056,Z1056⟩,⟨Z1914,Z6358,Z1914,Z1914⟩,⟨Z2854,Z7001,Z2854,Z2854⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4291,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1107,(R Z5505 u127 127),Z1107,Z1107⟩,⟨Z1969,Z6408,Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7145,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z247,(R Z4552 u127 127),Z247,Z247⟩,⟨Z1328,Z5748,Z1328,Z1328⟩,⟨Z2180,(R Z6582 u104 104),Z2180,Z2180⟩,⟨Z3318,(R Z7534 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z518 u12 12),(R Z4957 u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1577 u32 32),Z5869,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2344,Z6761,Z2344,Z2344⟩,⟨Z3564,Z7747,Z3564,Z3564⟩⟩,⟨⟨Z864,(R Z5339 u127 127),Z864,Z864⟩,⟨(R Z1790 u51 51),Z6136,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u115 Z2659 115),Z6890,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4344 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),Z5562,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z6446,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z7250,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4588 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1385,(R Z5785 u127 127),Z1385,Z1385⟩,⟨Z2226,(R Z6634 u104 104),Z2226,Z2226⟩,⟨Z3376,Z7593,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z582 76),(R Z5027 u78 78),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1659,Z5984,Z1659,Z1659⟩,⟨Z2423,Z6812,Z2423,Z2423⟩,⟨Z3635,(R Z7798 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z915,Z5395,Z915,Z915⟩,⟨Z1829,Z6206,Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),Z6947,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4408,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),(R Z5656 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z6498,Z2052,Z2052⟩,⟨(R u121 (R u115 Z3059 115) 121),Z7317,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4647 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1427 96),(R Z5806 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2253,(R Z6680 u104 104),Z2253,Z2253⟩,⟨Z3425,(R Z7624 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z625,(R Z5201 u112 112),Z625,Z625⟩,⟨Z1723,Z6018,Z1723,Z1723⟩,⟨(R u121 Z2538 121),Z6839,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3696⟩,⟨⟨(R (R u20 Z992 20) u52 52),Z5427,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1885,Z6258,Z1885,Z1885⟩,⟨(R u126 Z2813 126),Z6974,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4087 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4503,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1270 121),(R (R Z5692 u112 112) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6538,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),Z7489,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z459,Z4683,Z459,Z459⟩,⟨Z1496,(R Z5836 u127 127),Z1496,Z1496⟩,⟨(R Z2289 u112 112),Z6727,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3503,(R Z7707 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),Z5301,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z6066,Z1755,Z1755⟩,⟨Z2593,Z6859,Z2593,Z2593⟩,Z3739⟩,⟨⟨Z1070,Z5471,Z1070,Z1070⟩,⟨Z1922,Z6366,Z1922,Z1922⟩,⟨(R u115 Z2863 115),(R Z7011 u104 104),(R u115 Z2863 115),(R u115 Z2863 115)⟩,(R Z4228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4308,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,Z5530,Z1114,Z1114⟩,⟨(R Z1974 u104 104),Z6418,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2952 121),Z7175,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z266,Z4558,Z266,Z266⟩,⟨Z1340,(R Z5752 u127 127),Z1340,Z1340⟩,⟨Z2187,Z6598,Z2187,Z2187⟩,⟨Z3323,Z7567,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z529 76),(R Z4977 u78 78),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u96 Z1581 96),Z5954,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2380 126),Z6775,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3570,(R Z7754 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z882,(R Z5362 u127 127),Z882,Z882⟩,⟨(R u115 Z1799 115),(R Z6152 u104 104),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u116 (R u115 Z2695 115) 116),Z6894,(R u116 (R u115 Z2695 115) 116),(R u116 (R u115 Z2695 115) 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4356,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R Z5566 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6456,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7257,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4596 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,(R Z5789 u112 112),Z1391,Z1391⟩,⟨Z2237,Z6644,Z2237,Z2237⟩,⟨Z3384,(R Z7600 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5035 u78 78) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1689 65),Z5992,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,Z6817,Z2438,Z2438⟩,⟨Z3645,(R Z7808 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u115 Z958 115),(R Z5401 u112 112),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1846,(R Z6214 u104 104),Z1846,Z1846⟩,⟨Z2761,Z6951,Z2761,Z2761⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4416,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1206 u32 32),Z5670,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2083,Z6506,Z2083,Z2083⟩,⟨(R (R Z3095 u52 52) u58 58),Z7328,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4659 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1436 76),(R Z5815 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2264 u12 12),Z6698,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3441,Z7649,Z3441,Z3441⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5233,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1734,Z6030,Z1734,Z1734⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z6843 u104 104),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3713⟩,⟨⟨Z1032,(R Z5447 u112 112),Z1032,Z1032⟩,⟨Z1895,Z6272,Z1895,Z1895⟩,⟨Z2821,Z6986,Z2821,Z2821⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4516,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5707 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R Z6550 u104 104),Z2136,Z2136⟩,⟨(R (R u126 Z3210 126) u128 128),Z7501,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z469 76),Z4716,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5842 u112 112) u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6740,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z7717,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R Z5312 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,Z6080,Z1759,Z1759⟩,⟨Z2611,Z6866,Z2611,Z2611⟩,Z3754⟩,⟨⟨Z1075,Z5479,Z1075,Z1075⟩,⟨Z1928,Z6376,Z1928,Z1928⟩,⟨(R u64 Z2886 64),Z7058,(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4266,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,(R Z5487 u127 127),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z6386,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2917 116),Z7129,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4530,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5725 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6568,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7523,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4726 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 Z1544 126),(R (R Z5851 u112 112) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2323,Z6754,Z2323,Z2323⟩,⟨Z3530,(R Z7736 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z847 65),Z5319,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,Z6108,Z1764,Z1764⟩,⟨(R u116 (R u115 Z2645 115) 116),Z6878,(R u116 (R u115 Z2645 115) 116),(R u116 (R u115 Z2645 115) 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4316,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1126,Z5548,Z1126,Z1126⟩,⟨(R u7 Z1984 7),Z6428,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z7219,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z292,Z4568,Z292,Z292⟩,⟨Z1358,(R Z5760 u127 127),Z1358,Z1358⟩,⟨Z2198,(R Z6610 u104 104),Z2198,Z2198⟩,⟨Z3352,Z7584,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5001 u78 78) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 Z1637 96),Z5966,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2402,Z6802,Z2402,Z2402⟩,⟨Z3609,(R Z7762 u104 104),Z3609,Z3609⟩⟩,⟨⟨Z908,Z5380,Z908,Z908⟩,⟨Z1818,Z6188,Z1818,Z1818⟩,⟨(R u116 Z2704 116),Z6900,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),(R Z5576 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,Z6472,Z2035,Z2035⟩,⟨(R u57 Z3030 57),(R Z7267 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4623 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1398,(R Z5795 u127 127),Z1398,Z1398⟩,⟨Z2242,Z6658,Z2242,Z2242⟩,⟨Z3412,Z7608,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z5044 u78 78),Z599,Z599⟩,⟨(R u65 Z1700 65),Z6002,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6825,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3663,(R Z7834 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z975 20),Z5413,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u116 Z1858 116),Z6232,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2771,Z6958,Z2771,Z2771⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4486 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5679 u127 127),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u57 Z2102 57),(R Z6516 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7357 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4666 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5822 u112 112) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u76 Z2272 76),Z6717,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3451,Z7690,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5270 u112 112),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1743,Z6048,Z1743,Z1743⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6849,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3727⟩,⟨⟨Z1049,Z5460,Z1049,Z1049⟩,⟨Z1905,Z6350,Z1905,Z1905⟩,⟨(R Z2850 u51 51),(R Z6996 u104 104),(R Z2850 u51 51),(R Z2850 u51 51)⟩,(R (R Z4120 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4279,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1103,(R (R Z5493 u112 112) u127 127),Z1103,Z1103⟩,⟨Z1957,Z6402,Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z7137,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4546,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5737 u112 112) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2171,Z6576,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7528,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4731 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1568,Z5860,Z1568,Z1568⟩,⟨Z2334,Z6758,Z2334,Z2334⟩,⟨Z3545,Z7742,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),(R Z5333 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z6124,Z1787,Z1787⟩,⟨(R u116 (R u115 Z2649 115) 116),Z6887,(R u116 (R u115 Z2649 115) 116),(R u116 (R u115 Z2649 115) 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4334,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),Z5557,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z6436,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7224,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4582,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1375,(R (R Z5773 u112 112) u127 127),Z1375,Z1375⟩,⟨Z2220,Z6628,Z2220,Z2220⟩,⟨Z3372,Z7590,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5018 u78 78),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5978,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2413,Z6808,Z2413,Z2413⟩,⟨Z3620,Z7770,Z3620,Z3620⟩⟩,⟨⟨(R Z912 u84 84),(R Z5389 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1823,Z6196,Z1823,Z1823⟩,⟨Z2735,Z6921,Z2735,Z2735⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4392,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),Z5584,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,Z6492,Z2047,Z2047⟩,⟨(R u121 Z3047 121),Z7308,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4639,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u76 Z1423 76),(R (R Z5801 u112 112) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2247,(R Z6674 u104 104),Z2247,Z2247⟩,⟨Z3420,Z7615,Z3420,Z3420⟩⟩,⟨⟨Z615,(R Z5054 u78 78),Z615,Z615⟩,⟨Z1706,(R Z6010 u104 104),Z1706,Z1706⟩,⟨Z2507,(R Z6834 u104 104),Z2507,Z2507⟩,Z3677⟩,⟨⟨(R u20 Z982 20),(R Z5417 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨(R u126 Z2807 126),(R Z6966 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4492,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5686 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z6530,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),(R Z7365 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4671 u112 112) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z5833,Z1485,Z1485⟩,⟨(R u76 Z2283 76),Z6724,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3458,Z7694,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),(R Z5296 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,Z6058,Z1752,Z1752⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6856,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3735⟩,⟨⟨Z1058,(R Z5466 u112 112),Z1058,Z1058⟩,⟨Z1919,Z6360,Z1919,Z1919⟩,⟨Z2855,Z7003,Z2855,Z2855⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4299,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,(R Z5508 u127 127),Z1108,Z1108⟩,⟨(R Z1971 u104 104),Z6410,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2949 121),(R Z7153 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z259,Z4554,Z259,Z259⟩,⟨Z1336,(R Z5749 u127 127),Z1336,Z1336⟩,⟨Z2183,(R Z6584 u104 104),Z2183,Z2183⟩,⟨Z3319,Z7548,Z3319,Z3319⟩⟩,⟨⟨Z519,(R (R Z4959 u78 78) u112 112),Z519,Z519⟩,⟨(R Z1578 u32 32),(R Z5870 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2345,Z6766,Z2345,Z2345⟩,⟨Z3566,(R Z7749 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u20 Z875 20),Z5353,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1791 u51 51),Z6142,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2665 115),Z6891,(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4353,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),Z5563,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z6448,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7251,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4590,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1388,Z5786,Z1388,Z1388⟩,⟨Z2232,(R Z6636 u104 104),Z2232,Z2232⟩,⟨Z3378,Z7594,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5028 u78 78) u127 127),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u1 Z1663 1),Z5986,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2425,(R Z6813 u104 104),Z2425,Z2425⟩,⟨Z3641,Z7799,Z3641,Z3641⟩⟩,⟨⟨(R Z916 u84 84),(R Z5397 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1831,Z6208,Z1831,Z1831⟩,⟨(R (R Z2743 u54 54) u61 61),Z6948,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4411,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1177,Z5661,Z1177,Z1177⟩,⟨Z2053,Z6500,Z2053,Z2053⟩,⟨(R u121 Z3060 121),Z7321,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z387,(R Z4648 u127 127),Z387,Z387⟩,⟨(R u76 Z1430 76),Z5812,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2254,(R Z6686 u104 104),Z2254,Z2254⟩,⟨Z3427,Z7633,Z3427,Z3427⟩⟩,⟨⟨Z644,Z5205,Z644,Z644⟩,⟨Z1724,Z6020,Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z6840,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩,⟨⟨Z1023,Z5429,Z1023,Z1023⟩,⟨Z1888,Z6260,Z1888,Z1888⟩,⟨(R u126 Z2815 126),Z6976,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4504,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1271 121),Z5703,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6542,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),Z7490,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4691 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1497,(R Z5837 u127 127),Z1497,Z1497⟩,⟨Z2295,Z6731,Z2295,Z2295⟩,⟨Z3505,Z7708,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z5302 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,Z6068,Z1756,Z1756⟩,⟨(R u116 Z2598 116),Z6860,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3741⟩,⟨⟨Z1072,Z5473,Z1072,Z1072⟩,⟨Z1923,Z6368,Z1923,Z1923⟩,⟨(R u115 Z2864 115),Z7024,(R u115 Z2864 115),(R u115 Z2864 115)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4310 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1115,Z5532,Z1115,Z1115⟩,⟨Z1975,Z6420,Z1975,Z1975⟩,⟨(R u121 Z2953 121),Z7179,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z267,Z4560,Z267,Z267⟩,⟨Z1341,(R Z5754 u112 112),Z1341,Z1341⟩,⟨Z2188,Z6600,Z2188,Z2188⟩,⟨Z3324,Z7568,Z3324,Z3324⟩⟩,⟨⟨Z535,(R (R Z4978 u78 78) u127 127),Z535,Z535⟩,⟨(R u96 Z1584 96),Z5956,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2382 126),Z6793,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3589,Z7755,Z3589,Z3589⟩⟩,⟨⟨Z895,Z5363,Z895,Z895⟩,⟨(R u115 Z1803 115),Z6172,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u116 (R u115 Z2697 115) 116),Z6895,(R u116 (R u115 Z2697 115) 116),(R u116 (R u115 Z2697 115) 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4366 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),(R Z5570 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z6458,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z7259,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),Z4607,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1392,Z5790,Z1392,Z1392⟩,⟨Z2238,Z6650,Z2238,Z2238⟩,⟨Z3385,Z7601,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5036 u78 78) u112 112),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u65 Z1692 65),Z5994,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6818,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3647,(R Z7809 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5402 u112 112) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1847 116),(R Z6216 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2766,Z6952,Z2766,Z2766⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4420 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1210 96),(R Z5671 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2086 57),Z6508,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3105 116),Z7329,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4660 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5816 u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R Z2267 u12 12),Z6700,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3443,Z7656,Z3443,Z3443⟩⟩,⟨⟨(R Z650 u78 78),(R Z5234 u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1738,Z6032,Z1738,Z1738⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6844,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3715⟩,⟨⟨Z1038,Z5452,Z1038,Z1038⟩,⟨Z1897,(R Z6274 u104 104),Z1897,Z1897⟩,⟨Z2825,(R Z6987 u104 104),Z2825,Z2825⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4519,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u121 Z1279 121),Z5708,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R Z6552 u104 104),Z2151,Z2151⟩,⟨(R u64 Z3219 64),Z7502,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4718 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1533 126),(R Z5847 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6741,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,(R Z7723 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),Z5313,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R Z6084 u104 104),Z1760,Z1760⟩,⟨(R u116 (R u115 Z2640 115) 116),(R Z6869 u104 104),(R u116 (R u115 Z2640 115) 116),(R u116 (R u115 Z2640 115) 116)⟩,Z3756⟩,⟨⟨Z1076,(R Z5480 u127 127),Z1076,Z1076⟩,⟨Z1931,Z6378,Z1931,Z1931⟩,⟨(R u64 Z2887 64),Z7085,(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4267,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5488 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6392,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7130,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4531,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5731 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2163,Z6570,Z2163,Z2163⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7524,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z486,(R Z4727 u127 127),Z486,Z486⟩,⟨Z1553,(R (R Z5852 u112 112) u127 127),Z1553,Z1553⟩,⟨Z2325,Z6755,Z2325,Z2325⟩,⟨Z3531,Z7737,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),(R Z5320 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R u116 (R u115 Z2646 115) 116),Z6880,(R u116 (R u115 Z2646 115) 116),(R u116 (R u115 Z2646 115) 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R Z5550 u127 127),Z1127,Z1127⟩,⟨(R u7 Z1986 7),(R Z6430 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z7221,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4575,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1369,Z5765,Z1369,Z1369⟩,⟨Z2207,Z6614,Z2207,Z2207⟩,⟨Z3353,Z7587,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z576 76),(R Z5004 u78 78),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5968,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2404,Z6803,Z2404,Z2404⟩,⟨Z3610,Z7765,Z3610,Z3610⟩⟩,⟨⟨Z909,(R Z5383 u112 112),Z909,Z909⟩,⟨Z1819,Z6190,Z1819,Z1819⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6914,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),Z5581,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z6476 u104 104),Z2041,Z2041⟩,⟨(R u57 Z3031 57),(R Z7278 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z4624 u112 112),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u20 Z1403 20),(R Z5796 u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2243,Z6664,Z2243,Z2243⟩,⟨Z3413,Z7609,Z3413,Z3413⟩⟩,⟨⟨Z602,(R (R Z5046 u78 78) u127 127),Z602,Z602⟩,⟨(R u65 Z1701 65),Z6004,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z6829,Z2459,Z2459⟩,⟨Z3665,(R Z7836 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u20 Z976 20),(R Z5414 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u116 Z1860 116),Z6238,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2800 126),Z6961,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4074 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4487 u112 112),Z88,Z88⟩,⟨Z1235,(R Z5680 u112 112),Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z6518,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7358,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4667 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5826,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u76 Z2277 76),Z6718,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3454,Z7691,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5271,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1744,Z6050,Z1744,Z1744⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6850,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3729⟩,⟨⟨Z1051,Z5462,Z1051,Z1051⟩,⟨Z1909,Z6352,Z1909,Z1909⟩,⟨(R Z2851 u51 51),Z6997,(R Z2851 u51 51),(R Z2851 u51 51)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4280,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1105,Z5496,Z1105,Z1105⟩,⟨Z1960,Z6404,Z1960,Z1960⟩,⟨(R u57 Z2946 57),(R Z7140 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4548,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1316,Z5740,Z1316,Z1316⟩,⟨Z2173,Z6578,Z2173,Z2173⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7530,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4732 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1569,(R Z5861 u127 127),Z1569,Z1569⟩,⟨Z2336,(R Z6759 u104 104),Z2336,Z2336⟩,⟨Z3550,(R Z7743 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z856 65),Z5336,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u51 51),Z6126,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u115 Z2655 115),Z6888,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4340,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R Z5558 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z6438,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7235,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4584,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1378,(R Z5778 u127 127),Z1378,Z1378⟩,⟨Z2222,Z6630,Z2222,Z2222⟩,⟨Z3373,Z7591,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5022 u78 78) u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5980,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2420,Z6810,Z2420,Z2420⟩,⟨Z3632,(R Z7771 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z913 u84 84),Z5393,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,Z6200,Z1825,Z1825⟩,⟨Z2738,Z6926,Z2738,Z2738⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4396 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),(R Z5586 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,Z6494,Z2048,Z2048⟩,⟨(R u121 Z3048 121),Z7309,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4644,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1424,Z5804,Z1424,Z1424⟩,⟨Z2248,(R Z6676 u104 104),Z2248,Z2248⟩,⟨Z3422,(R Z7618 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z620,(R (R Z5055 u78 78) u127 127),Z620,Z620⟩,⟨Z1712,(R Z6012 u104 104),Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z6835,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨(R u20 Z984 20),Z5422,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1876,Z6252,Z1876,Z1876⟩,⟨(R u126 Z2809 126),Z6968,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4499,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5690 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z6532,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),Z7366,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z436,(R (R Z4672 u112 112) u127 127),Z436,Z436⟩,⟨Z1487,(R Z5834 u127 127),Z1487,Z1487⟩,⟨(R u76 Z2284 76),Z6725,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3498,Z7696,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5297 u112 112) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,Z6060,Z1753,Z1753⟩,⟨(R u116 Z2589 116),Z6857,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3737⟩,⟨⟨Z1064,Z5469,Z1064,Z1064⟩,⟨Z1920,Z6362,Z1920,Z1920⟩,⟨(R u115 Z2857 115),(R Z7004 u104 104),(R u115 Z2857 115),(R u115 Z2857 115)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4303,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1109,(R Z5525 u112 112),Z1109,Z1109⟩,⟨(R Z1972 u104 104),Z6412,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2950 121),Z7154,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z261,Z4555,Z261,Z261⟩,⟨Z1337,Z5750,Z1337,Z1337⟩,⟨Z2185,Z6590,Z2185,Z2185⟩,⟨Z3321,(R Z7552 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z522 76),(R Z4962 u78 78),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1579,(R Z5871 u127 127),Z1579,Z1579⟩,⟨Z2346,Z6769,Z2346,Z2346⟩,⟨Z3568,Z7750,Z3568,Z3568⟩⟩,⟨⟨(R u20 Z877 20),(R Z5356 u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1796,Z6144,Z1796,Z1796⟩,⟨(R u116 (R u115 Z2693 115) 116),Z6892,(R u116 (R u115 Z2693 115) 116),(R u116 (R u115 Z2693 115) 116)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4354,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),Z5564,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z6450,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7252 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4594 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1389,(R Z5787 u127 127),Z1389,Z1389⟩,⟨Z2233,Z6638,Z2233,Z2233⟩,⟨Z3380,Z7596,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5029 u78 78) u112 112),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u1 Z1666 1),Z5988,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2426,Z6814,Z2426,Z2426⟩,⟨Z3642,Z7800,Z3642,Z3642⟩⟩,⟨⟨Z917,(R Z5399 u112 112),Z917,Z917⟩,⟨Z1833,Z6210,Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),Z6949,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4412,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,Z5663,Z1182,Z1182⟩,⟨Z2054,Z6502,Z2054,Z2054⟩,⟨Z3071,Z7322,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R Z4651 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5813 u127 127),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2256,(R Z6688 u104 104),Z2256,Z2256⟩,⟨Z3428,Z7643,Z3428,Z3428⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5206,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1726,Z6026,Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z6841,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩,⟨⟨Z1025,(R Z5430 u127 127),Z1025,Z1025⟩,⟨Z1893,Z6264,Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z6978,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4095 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4510 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1274 121),Z5705,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z6546,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),Z7491,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4711,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1498,(R Z5840 u112 112),Z1498,Z1498⟩,⟨Z2310,Z6735,Z2310,Z2310⟩,⟨Z3512,(R Z7713 u104 104),Z3512,Z3512⟩⟩,⟨⟨Z811,(R Z5309 u127 127),Z811,Z811⟩,⟨Z1757,Z6074,Z1757,Z1757⟩,⟨(R u116 Z2599 116),(R Z6864 u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3750⟩,⟨⟨Z1073,(R Z5474 u112 112),Z1073,Z1073⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,⟨(R Z2875 u127 127),(R Z7028 u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4311 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,Z5534,Z1119,Z1119⟩,⟨(R Z1976 u104 104),Z6422,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2954 121),Z7185,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z268,(R Z4562 u112 112),Z268,Z268⟩,⟨Z1346,Z5755,Z1346,Z1346⟩,⟨Z2189,Z6602,Z2189,Z2189⟩,⟨Z3326,Z7578,Z3326,Z3326⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4995 u78 78) u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1590,Z5958,Z1590,Z1590⟩,⟨(R u126 Z2391 126),Z6794,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3594,Z7756,Z3594,Z3594⟩⟩,⟨⟨Z897,(R Z5372 u127 127),Z897,Z897⟩,⟨(R u115 Z1805 115),Z6178,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u116 (R u115 Z2698 115) 116),(R Z6896 u104 104),(R u116 (R u115 Z2698 115) 116),(R u116 (R u115 Z2698 115) 116)⟩,Z3824⟩⟩,⟨⟨⟨Z35,(R Z4368 u127 127),Z35,Z35⟩,⟨(R u7 Z1149 7),(R (R Z5571 u112 112) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6460,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),Z7261,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4614,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1393,Z5792,Z1393,Z1393⟩,⟨Z2239,Z6652,Z2239,Z2239⟩,⟨Z3386,Z7602,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5039 u78 78) u112 112),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u65 Z1694 65),Z5996,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6819,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3649,(R Z7823 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z971 20),Z5405,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1848,Z6218,Z1848,Z1848⟩,⟨Z2767,Z6953,Z2767,Z2767⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4470,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1212,Z5672,Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z6510,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3117 116),Z7333,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4662 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z5817 u112 112),Z1447,Z1447⟩,⟨(R Z2268 u12 12),Z6708,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3445,(R Z7662 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z651 u79 79),Z5248,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1739,Z6034,Z1739,Z1739⟩,⟨(R u121 Z2550 121),Z6845,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3718⟩,⟨⟨Z1044,(R Z5453 u127 127),Z1044,Z1044⟩,⟨Z1898,(R Z6276 u104 104),Z1898,Z1898⟩,⟨Z2827,Z6992,Z2827,Z2827⟩,(R Z4111 u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4524,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u121 Z1280 121),Z5713,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6554,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3220 64),Z7512,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z476,(R Z4720 u127 127),Z476,Z476⟩,⟨(R u126 Z1535 126),(R Z5848 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6743 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,Z7733,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z840 65),Z5316,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z6086,Z1761,Z1761⟩,⟨(R u116 (R u115 Z2642 115) 116),Z6870,(R u116 (R u115 Z2642 115) 116),(R u116 (R u115 Z2642 115) 116)⟩,Z3757⟩,⟨⟨Z1077,(R Z5481 u112 112),Z1077,Z1077⟩,⟨Z1937,Z6380,Z1937,Z1937⟩,⟨Z2888,Z7097,Z2888,Z2888⟩,(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4275,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5490 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1955,Z6398,Z1955,Z1955⟩,⟨(R u57 Z2940 57),(R Z7132 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4539,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1312 u58 58),(R Z5732 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2164,Z6572,Z2164,Z2164⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7526 u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4728 u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1565,Z5858,Z1565,Z1565⟩,⟨Z2330,Z6756,Z2330,Z2330⟩,⟨Z3533,Z7738,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z851 65),Z5323,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,Z6118,Z1767,Z1767⟩,⟨(R u116 (R u115 Z2647 115) 116),Z6884,(R u116 (R u115 Z2647 115) 116),(R u116 (R u115 Z2647 115) 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4328,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,Z5551,Z1128,Z1128⟩,⟨(R u7 Z1987 7),(R Z6432 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),(R Z7222 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4579,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1372,(R Z5771 u112 112),Z1372,Z1372⟩,⟨Z2210,Z6620,Z2210,Z2210⟩,⟨Z3355,Z7588,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5011 u78 78) u127 127),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5974,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2407,Z6806,Z2407,Z2407⟩,⟨Z3611,Z7767,Z3611,Z3611⟩⟩,⟨⟨Z910,Z5386,Z910,Z910⟩,⟨Z1820,Z6192,Z1820,Z1820⟩,⟨Z2719,Z6918,Z2719,Z2719⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4386,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),Z5582,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z6480,Z2042,Z2042⟩,⟨(R u57 Z3034 57),(R Z7283 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4635,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1409 20),(R Z5799 u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2244,Z6670,Z2244,Z2244⟩,⟨Z3415,(R Z7613 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z606,(R Z5052 u78 78),Z606,Z606⟩,⟨(R u65 Z1703 65),Z6006,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2462 64),Z6831,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3668,(R Z7843 u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u20 Z978 20),Z5415,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u116 Z1864 116),Z6240,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 Z2803 126),Z6963,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4075 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4488 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),Z5683,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z6522,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),Z7359,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4668 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,(R Z5827 u127 127),Z1475,Z1475⟩,⟨(R u76 Z2278 76),Z6721,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3455,(R Z7692 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5275,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,Z6052,Z1746,Z1746⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6851 u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3732⟩,⟨⟨Z1053,(R Z5463 u127 127),Z1053,Z1053⟩,⟨Z1911,Z6356,Z1911,Z1911⟩,⟨(R u115 Z2852 115),Z6998,(R u115 Z2852 115),(R u115 Z2852 115)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4288 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1106,Z5504,Z1106,Z1106⟩,⟨Z1968,Z6406,Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z7141,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4551 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1322,Z5741,Z1322,Z1322⟩,⟨Z2177,Z6580,Z2177,Z2177⟩,⟨Z3317,Z7531,Z3317,Z3317⟩⟩,⟨⟨(R Z517 u12 12),(R Z4950 u78 78),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1574 u32 32),(R Z5862 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2342,Z6760,Z2342,Z2342⟩,⟨Z3563,Z7744,Z3563,Z3563⟩⟩,⟨⟨Z859,Z5338,Z859,Z859⟩,⟨(R Z1789 u51 51),Z6130,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u115 Z2658 115),Z6889,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4342 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R Z5559 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z6440,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7245,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4587 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1384,Z5784,Z1384,Z1384⟩,⟨Z2224,Z6632,Z2224,Z2224⟩,⟨Z3375,(R Z7592 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z581 76),(R Z5026 u78 78),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5982,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2422,Z6811,Z2422,Z2422⟩,⟨Z3633,(R Z7777 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R Z914 u84 84),Z5394,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1827,Z6202,Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),Z6946,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4400,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),Z5653,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2050,Z6496,Z2050,Z2050⟩,⟨(R u121 (R u115 Z3058 115) 121),Z7310,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4646 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5805,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2250,(R Z6678 u104 104),Z2250,Z2250⟩,⟨Z3424,(R Z7623 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z621,(R (R Z5056 u78 78) u127 127),Z621,Z621⟩,⟨Z1714,Z6014,Z1714,Z1714⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6838,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3691⟩,⟨⟨(R u20 Z987 20),Z5423,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1879,Z6256,Z1879,Z1879⟩,⟨(R u126 Z2812 126),Z6972,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4502,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1268 121),(R Z5691 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6536,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),(R Z7372 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,Z4679,Z440,Z440⟩,⟨Z1495,Z5835,Z1495,Z1495⟩,⟨(R u76 Z2288 76),(R Z6726 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3501,Z7705,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),Z5300,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,Z6064,Z1754,Z1754⟩,⟨(R u116 Z2590 116),(R Z6858 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3738⟩,⟨⟨Z1067,Z5470,Z1067,Z1067⟩,⟨Z1921,Z6364,Z1921,Z1921⟩,⟨(R u115 Z2858 115),Z7005,(R u115 Z2858 115),(R u115 Z2858 115)⟩,(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4306,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,Z5528,Z1113,Z1113⟩,⟨(R Z1973 u104 104),Z6416,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2951 121),(R Z7163 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z263,Z4556,Z263,Z263⟩,⟨Z1339,(R Z5751 u127 127),Z1339,Z1339⟩,⟨Z2186,Z6592,Z2186,Z2186⟩,⟨Z3322,(R Z7558 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z523 76),(R Z4963 u78 78),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u96 Z1580 96),(R Z5872 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2347,Z6772,Z2347,Z2347⟩,⟨Z3569,Z7751,Z3569,Z3569⟩⟩,⟨⟨(R u20 Z879 20),Z5361,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u115 Z1797 115),(R Z6150 u104 104),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u116 (R u115 Z2694 115) 116),Z6893,(R u116 (R u115 Z2694 115) 116),(R u116 (R u115 Z2694 115) 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4355,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z5565 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z6452,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7253,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4595 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1390,(R Z5788 u127 127),Z1390,Z1390⟩,⟨Z2236,Z6642,Z2236,Z2236⟩,⟨Z3382,Z7599,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5032 u78 78),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u1 Z1672 1),Z5990,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2427,Z6815,Z2427,Z2427⟩,⟨Z3644,(R Z7803 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z943 u51 51),(R Z5400 u112 112),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1836,Z6212,Z1836,Z1836⟩,⟨Z2751,Z6950,Z2751,Z2751⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4414,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1195 20),(R Z5665 u112 112),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2055,Z6504,Z2055,Z2055⟩,⟨(R u64 Z3090 64),Z7323,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4652 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1433 96),Z5814,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2259,Z6692,Z2259,Z2259⟩,⟨Z3430,(R Z7647 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5207 u127 127),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1729,Z6028,Z1729,Z1729⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6842,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3712⟩,⟨⟨Z1028,Z5444,Z1028,Z1028⟩,⟨Z1894,Z6268,Z1894,Z1894⟩,⟨(R u126 Z2818 126),Z6983,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4096 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4511 u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u121 Z1276 121),(R Z5706 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,Z6548,Z2131,Z2131⟩,⟨(R u126 Z3209 126),Z7494,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4715,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1499,(R Z5841 u112 112),Z1499,Z1499⟩,⟨(R (R Z2316 u46 46) u61 61),Z6738,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z7714,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),(R Z5311 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z6076,Z1758,Z1758⟩,⟨(R u116 Z2602 116),Z6865,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3753⟩,⟨⟨Z1074,Z5478,Z1074,Z1074⟩,⟨Z1925,Z6374,Z1925,Z1925⟩,⟨Z2878,Z7040,Z2878,Z2878⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4313,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,Z5540,Z1121,Z1121⟩,⟨Z1977,Z6424,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7205,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,(R Z4563 u112 112),Z269,Z269⟩,⟨Z1347,Z5758,Z1347,Z1347⟩,⟨Z2194,Z6604,Z2194,Z2194⟩,⟨Z3333,Z7581,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4999 u78 78),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5962,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2396 u78 78) u112 112),Z6795,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3595,(R Z7759 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z899,Z5373,Z899,Z899⟩,⟨(R u115 Z1808 115),Z6180,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u116 (R u115 Z2700 115) 116),Z6897,(R u116 (R u115 Z2700 115) 116),(R u116 (R u115 Z2700 115) 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4374,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z5574,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6464,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),Z7262,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4618 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1394,Z5793,Z1394,Z1394⟩,⟨Z2240,(R Z6654 u104 104),Z2240,Z2240⟩,⟨Z3388,Z7605,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5040 u78 78) u112 112),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u65 Z1695 65),Z5998,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z6821,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3651,(R Z7824 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z972 20),Z5406,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u116 Z1852 116),Z6222,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2769,(R Z6954 u104 104),Z2769,Z2769⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4474,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1217 96),(R Z5673 u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2095 57),Z6512,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3120 u128 128),Z7343,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4663 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5820 u112 112),Z1461,Z1461⟩,⟨Z2270,Z6713,Z2270,Z2270⟩,⟨Z3446,Z7686,Z3446,Z3446⟩⟩,⟨⟨Z657,(R Z5251 u112 112),Z657,Z657⟩,⟨Z1740,Z6036,Z1740,Z1740⟩,⟨(R u121 Z2551 121),Z6847,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3719⟩,⟨⟨Z1046,Z5455,Z1046,Z1046⟩,⟨Z1902,Z6284,Z1902,Z1902⟩,⟨Z2839,Z6993,Z2839,Z2839⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨Z194,(R Z4527 u112 112),Z194,Z194⟩,⟨Z1288,Z5717,Z1288,Z1288⟩,⟨(R (R Z2159 u46 46) u58 58),Z6558,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 Z3221 64),Z7513,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u76 Z480 76),Z4722,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5849 u112 112) u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R Z2321 u61 61),Z6744,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,Z7734,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),Z5317,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,Z6092,Z1762,Z1762⟩,⟨(R u116 (R u115 Z2643 115) 116),(R Z6874 u104 104),(R u116 (R u115 Z2643 115) 116),(R u116 (R u115 Z2643 115) 116)⟩,Z3763⟩,⟨⟨Z1079,Z5484,Z1079,Z1079⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6382 u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 Z2898 64),Z7114,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4252 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27907 ok27907)
