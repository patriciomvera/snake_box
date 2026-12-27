import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s42087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 891813891356016662) (lf 57349)) (node (lf 2214846487) (lf 1053947874981527616) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608588390430) (lf 8633895980591412068404) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66526963769417) (lf 1144031961552978006) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 9740205143286557491204) (lf 3522881) (lf 1071957877524906022) (lf 9740205143286557491204)) (node (lf 55528894341157) (lf 1053959967663112203) (lf 55528894341157) (lf 55528894341157)) (node (lf 116561924366530) (lf 1144014369366540342) (lf 116561924366530) (lf 116561924366530)) (node (lf 140202699579551) (lf 1103492969715548186) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9731940489) (lf 3285391) (lf 9731940489) (lf 9731940489)) (node (lf 96768634470564) (lf 7822239225953552613400) (lf 96768634470564) (lf 96768634470564)) (node (lf 5167947789) (lf 963875880085143616) (lf 5167947789) (lf 5167947789)) (node (lf 129207784521898) (lf 828744803935240200) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 100615985504407) (lf 981879285827190828) (lf 100615985504407) (lf 100615985504407)) (node (lf 169328347856932) (lf 8633895976193365557292) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916739) (lf 8265105227498765598796) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 666609716570521612) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1204357) (lf 3490073) (lf 101165405241370) (lf 1204357)) (node (lf 12819095703) (lf 9328951368) (lf 12819095703) (lf 12819095703)) (node (lf 9371810785588483047582) (lf 8043699249423435006004) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610245066907) (lf 123153356193888) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9887797105876965343236) (lf 3162443) (lf 7674737344151785357360) (lf 9887797105876965343236)) (node (lf 10847144912193109417990) (lf 123154362990688) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 8265105215404137693238) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1585320401054597152) (lf 134702523793446) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 5570224147) (lf 3219847) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 954846689523990552) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 954875276826345544) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538449985582) (lf 7305649318299359805448) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 18143619751945) (lf 918833289358835764) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578662) (lf 1008900880974020652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531272257522401300) (lf 1053954470105088076) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2089087) (lf 7674638245168773726220) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 936849888300892192) (lf 1409359877)) (node (lf 10805829785) (lf 1008918473160097803) (lf 10805829785) (lf 10805829785)) (node (lf 1153027620231053472) (lf 8265123228703135580212) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1810645) (lf 1103463281693196296) (lf 1810645) (lf 1810645))) (node (node (lf 385035) (lf 3359063) (lf 999907981276201030) (lf 385035)) (node (lf 1515685) (lf 9060679782) (lf 1515685) (lf 1515685)) (node (lf 48933703852041) (lf 1144014369366769718) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778806339) (lf 16443179096) (lf 6778806339) (lf 6778806339))) (node (node (lf 46732801122309) (lf 123154362793995) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 954846690732048408) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 1008923970718318664) (lf 14966972615) (lf 14966972615)) (node (lf 2105553) (lf 1071957875511640072) (lf 2105553) (lf 2105553))) (node (node (lf 720660063086346376) (lf 1053941277911760948) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7010591510958326464662) (lf 8265096202707324796972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 8634058127770183745620) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708313116862) (lf 7305631310497920057364) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 765702102512386084) (lf 13221666949)) (node (lf 2885984291) (lf 1008922874092453972) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1053941276905127988) (lf 14161633475) (lf 14161633475)) (node (lf 105785658223678075989245982) (lf 1103463281961631756) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1695879) (lf 3318163) (lf 8191291226307494019142) (lf 1695879)) (node (lf 129204227498147) (lf 774702705502683160) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416439491) (lf 8043699256020504772672) (lf 120410416439491) (lf 120410416439491)) (node (lf 65427854647335) (lf 5460866824533992112136) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14295408773) (lf 1008889888475185176) (lf 14295408773) (lf 14295408773)) (node (lf 3691421747) (lf 83569729634328) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 128649974808648) (lf 15101206733) (lf 15101206733)) (node (lf 2023651) (lf 999873890375893000) (lf 2023651) (lf 2023651))) (node (node (lf 10805797013) (lf 1053942377423388726) (lf 10805797013) (lf 10805797013)) (node (lf 12819259547) (lf 1008900881376870444) (lf 12819259547) (lf 12819259547)) (node (lf 53332287348821) (lf 1144030862041350228) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 6051252714582900473878) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548869) (lf 3326223) (lf 999900282413105174) (lf 548869)) (node (lf 4228112411) (lf 112159246352456) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 864790091347263540) (lf 12953575583) (lf 12953575583)) (node (lf 103971162662587912732344344) (lf 1008926171352268890) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 684626317392527492) (lf 3227973) (lf 891803991590617126) (lf 684626317392527492)) (node (lf 99517413499043) (lf 119853479051275) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 918834386253217846) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9371954918371161129118) (lf 1103486373048336416) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 10805715081) (lf 3391859) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 864774696171208728) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 981890278594658368) (lf 121509793849541) (lf 121509793849541)) (node (lf 876589) (lf 675614716802023432) (lf 876589) (lf 876589))) (node (node (lf 6715326495144419672198) (lf 94567060504620) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 7822284272944942678060) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 963882478497087564) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 675616915825278988) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1204359) (lf 3277083) (lf 828753601639006240) (lf 1204359)) (node (lf 1318945) (lf 128651921014856) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 918833288083767348) (lf 175926223028256) (lf 175926223028256)) (node (lf 999920078253867162) (lf 1053965466160939104) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 112709673787525) (lf 3342667) (lf 1071953475720118320) (lf 112709673787525)) (node (lf 12282355879) (lf 9328967780) (lf 12282355879) (lf 12282355879)) (node (lf 117661100425350) (lf 963870383869182006) (lf 117661100425350) (lf 117661100425350)) (node (lf 141302345490593) (lf 134702523826218) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 83569729404952) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 112156897542216) (lf 6375989323) (lf 6375989323)) (node (lf 16040943791) (lf 7674593206973476683784) (lf 16040943791) (lf 16040943791))) (node (node (lf 10330573015638421454868) (lf 963869282075574283) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 101717107957911) (lf 94566053642284) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364884) (lf 112158239932492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884563509310) (lf 101164465717260) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 7305793446681575456800) (lf 2483134469)) (node (lf 10805780625) (lf 112159514984524) (lf 10805780625) (lf 10805780625)) (node (lf 5033730115) (lf 1008905279289163828) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034767) (lf 1103472077786349576) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 647215) (lf 3227993) (lf 122058139484248) (lf 647215)) (node (lf 1450121) (lf 128651921129578) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 1053942376416755766) (lf 1663051) (lf 1663051)) (node (lf 7181459523) (lf 1103492972534120516) (lf 7181459523) (lf 7181459523))) (node (node (lf 99516071190675) (lf 774702707851493400) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460911) (lf 8043744270026546003992) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412361) (lf 117655797940296) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753461969072) (lf 8191210127429340741640) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 828750302635262088) (lf 864791193073483830) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076653869361651826838) (lf 9371900847131911159852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 8634085149367948017748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249067201) (lf 7453250299084138692628) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 188423) (lf 3359031) (lf 936838888352776228) (lf 188423)) (node (lf 11208532131) (lf 116557293076564) (lf 11208532131) (lf 11208532131)) (node (lf 46734143692867) (lf 864791190724673590) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025195679) (lf 1103503963892465676) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7600842271574581133446) (lf 3490145) (lf 1071967769371279434) (lf 7600842271574581133446)) (node (lf 15771984035) (lf 6715425574329711493144) (lf 15771984035) (lf 15771984035)) (node (lf 8634004080183119200394) (lf 8633995066380284166208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 5903624711100845686792) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 83571944243224) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 83570937610264) (lf 3691405331) (lf 3691405331)) (node (lf 1008921229322190992) (lf 8053899336) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 14832328845) (lf 105562176553024) (lf 14832328845) (lf 14832328845)) (node (lf 12752142490) (lf 94564845912108) (lf 12752142490) (lf 12752142490)) (node (lf 53332287348809) (lf 9371927891819419615318) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 8191075027137100775446) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3277077) (lf 882787996242837526) (lf 286731)) (node (lf 6375858207) (lf 117656804573256) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117023) (lf 963869282075738164) (lf 140200686117023) (lf 140200686117023)) (node (lf 1558297154224275530) (lf 119854821310554) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 352267) (lf 3211591) (lf 882806693443436586) (lf 352267)) (node (lf 99517413499013) (lf 1144034161180262490) (lf 99517413499013) (lf 99517413499013)) (node (lf 56629748359235) (lf 9371864823832450269238) (lf 56629748359235) (lf 56629748359235)) (node (lf 53332690018385) (lf 134700912541728) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 14027071633) (lf 3375481) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 8043645190834743672856) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301325) (lf 8634085138372831739968) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 6051252706886319079432) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551422750854) (lf 1053936877918584839) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 864785693166534700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 981896877006602316) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 6272631652368769122316) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1335435) (lf 3211553) (lf 8191102054232423186464) (lf 1335435)) (node (lf 53330676293657) (lf 954875280248963148) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744825) (lf 8634031088580233429044) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305051) (lf 139646433280100) (lf 15101305051) (lf 15101305051))) (node (node (lf 11610988677) (lf 3260753) (lf 104465953390654) (lf 11610988677)) (node (lf 12416589991) (lf 128652189450340) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964805) (lf 981884782378696758) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013431976714698912) (lf 1103490772168654896) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 7822338305145354944536) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 1144026463994478664) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 7305703361494888349704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715094462613) (lf 1008905279020367883) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 8043699245025388494892) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 8043744303011894837332) (lf 1761367) (lf 1761367)) (node (lf 141304358756543) (lf 936825694213242892) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 7674737335355692335136) (lf 9463472261)) (node (lf 15100813457) (lf 1053954472319729740) (lf 15100813457) (lf 15100813457)) (node (lf 6644359235) (lf 9371954894725486215220) (lf 6644359235) (lf 6644359235)) (node (lf 69825498701903) (lf 1103486371437723656) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1302673) (lf 3391835) (lf 936853182003937342) (lf 1302673)) (node (lf 58826892337187) (lf 139647037456504) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291179273090748661770) (lf 954868679756546112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128658095751330) (lf 1103512763743715396) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 117110136283283) (lf 864774700399067160) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766673) (lf 963853891194765336) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 119853613269064) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 8191237149027105013768) (lf 811091) (lf 811091))) (node (node (lf 10404368998033136959498) (lf 954863185621057590) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526455) (lf 8634040091381441675308) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 1053958868151599188) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 101165002588180) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3244351) (lf 792724799788285990) (lf 1237127)) (node (lf 11476983971) (lf 1053958868151468043) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 918834384642572342) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862863) (lf 1103490770289606676) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 3288473613) (lf 3457381) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 7822230218754297856024) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 8043735284817523802176) (lf 1679437) (lf 1679437)) (node (lf 13355938164155175485482) (lf 7305577260705321746440) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 47832447000599) (lf 1143997877296545816) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 139646433427528) (lf 5704933443) (lf 5704933443)) (node (lf 2007221) (lf 6272559594774731063308) (lf 2007221) (lf 2007221))) (node (node (lf 14832279693) (lf 954868683179196480) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 1053936877919060012) (lf 1564735) (lf 1564735)) (node (lf 48934106505241) (lf 1008923972329013334) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326217) (lf 747680007421476886) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548899) (lf 3227927) (lf 936831191771381782) (lf 548899)) (node (lf 14966595743) (lf 123154362794056) (lf 14966595743) (lf 14966595743)) (node (lf 17114325167) (lf 1053941275965325364) (lf 17114325167) (lf 17114325167)) (node (lf 12765570287405265141786) (lf 9371999951612480929882) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1400971) (lf 3342663) (lf 936849889374634032) (lf 1400971)) (node (lf 56628540137507) (lf 123154362843232) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687883331) (lf 954863183406465078) (lf 56630687883331) (lf 56630687883331)) (node (lf 1585320401457315920) (lf 1103489671851704356) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 8633941001194523066392) (lf 4228243495) (lf 4228243495)) (node (lf 990904631520952460) (lf 105561170149440) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438324271) (lf 7453205256490795139080) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48929945346069) (lf 94567329103916) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307680295) (lf 918828887084433452) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531272257522516036) (lf 8634085144969901506636) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2105589) (lf 828755799320117260) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597603) (lf 3195173) (lf 792721501253402656) (lf 1597603)) (node (lf 10625756967207516225560) (lf 963882476215304203) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197695649) (lf 963869283015376948) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101305045) (lf 128650914381926) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046280383705464964) (lf 3424597) (lf 107764488273988) (lf 7527046280383705464964)) (node (lf 12416589989) (lf 139646433263623) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964745) (lf 1008906380142968886) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153045214430625952) (lf 134702926594110) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 29138736029715) (lf 9060286475) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369121227842879504) (lf 9371864807339775852568) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040730831) (lf 1053958868151468104) (lf 16040730831) (lf 16040730831)) (node (lf 1958065) (lf 891813890416492552) (lf 1958065) (lf 1958065))) (node (node (lf 88520954912905) (lf 98962757812235) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841239) (lf 918828890037256236) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 963886876543598676) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773386943) (lf 828744804740546580) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10000375941) (lf 3260721) (lf 936836689329520672) (lf 10000375941)) (node (lf 123708011454617) (lf 963886877550231636) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235326147) (lf 1144013269855141940) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451407) (lf 1103496267042521096) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1433739) (lf 3162463) (lf 936856480538820676) (lf 1433739)) (node (lf 10994736874783047434250) (lf 7822194189957278826520) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129206509478091) (lf 1053947873035092032) (lf 129206509478091) (lf 129206509478091)) (node (lf 1603336999258325028) (lf 134703731114058) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 99516071190661) (lf 954846692946640920) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581233) (lf 9371927857734559154200) (lf 1581233) (lf 1581233)) (node (lf 12396644407632368042000) (lf 123152148201544) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023669) (lf 8191246156226359771144) (lf 2023669) (lf 2023669))) (node (node (lf 14698111123) (lf 100062269456395) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 8634058105779951190060) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951382) (lf 116556286443604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 891794095985967124) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852209157) (lf 3375425) (lf 909828290939273254) (lf 40133852209157)) (node (lf 15235113123) (lf 981902375571374166) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 100062269603894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245099679) (lf 1103490770423824406) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5435957257) (lf 3441003) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 8633886957998994522136) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996941) (lf 8634031095177303195712) (lf 5167996941) (lf 5167996941)) (node (lf 129207851638955) (lf 8781316786604770230280) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84023517546408279848181766) (lf 918828887084204043) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466531) (lf 8633886968994110799916) (lf 1466531) (lf 1466531)) (node (lf 5839151123) (lf 8634031101774372962380) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 120956615032972) (lf 105559827677191) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823350956063) (lf 9371999926323713490988) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332287332377) (lf 1144031961552814166) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260685) (lf 7305703369191469744150) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 909828289865531414) (lf 90117)) (node (lf 4228128799) (lf 1053947873035026443) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 7822284277342989189172) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332287234073) (lf 1008926170010091610) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 9740205143287027277830) (lf 3547567) (lf 8191210143922015158310) (lf 9740205143287027277830)) (node (lf 10773132750418740527108) (lf 117656804851798) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284410613892) (lf 7822338321638029361206) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9371954918371161194702) (lf 134700509888538) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 10805715085) (lf 3309935) (lf 10805715085) (lf 10805715085)) (node (lf 96768634470540) (lf 819738701776470040) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912724082885) (lf 963875880219361344) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071985919098699946) (lf 7231799291609604079624) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 118208171548823) (lf 981879282806915083) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347856916) (lf 819749698234925100) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916691) (lf 963882477154910284) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 8191020978444014092300) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335429) (lf 3162395) (lf 882790195266093082) (lf 1335429)) (node (lf 14966579351) (lf 9060532296) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 8265060178308352278580) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 1144037459110953056) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81000834017446539126980612) (lf 3195211) (lf 891809489148756016) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 1144037459715145824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 963870382527004726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212113) (lf 1103489671985922086) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 963853888912949272) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 963882476215304264) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 738665111585325064) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 48930482233365) (lf 954862086109429812) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512784544503578646) (lf 94564711465004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 117112149942421) (lf 112158239916108) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438225983) (lf 792710506137124876) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 101165807894560) (lf 2483101701)) (node (lf 12953329823) (lf 112156897542151) (lf 12953329823) (lf 12953329823)) (node (lf 1153027619828400288) (lf 981883681524891700) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1810637) (lf 1103464381204840456) (lf 1810637) (lf 1810637))) (node (node (lf 385031) (lf 3424599) (lf 1071965575314260038) (lf 385031)) (node (lf 1351817) (lf 8053899275) (lf 1351817) (lf 1351817)) (node (lf 12101460473106039095364) (lf 1053942375477198902) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 6778806307) (lf 134706147819630) (lf 6778806307) (lf 6778806307))) (node (node (lf 10182836929063844724740) (lf 9060532235) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106114751783085) (lf 8634031073187070640152) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 117654455763016) (lf 16040714439) (lf 16040714439)) (node (lf 2105521) (lf 7305766411889671651336) (lf 2105521) (lf 2105521))) (node (node (lf 828750302635278484) (lf 1053941278180196404) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651925158) (lf 954857685714108460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 981901275053113428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1148553160883421374) (lf 720657310145576980) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 101166076330020) (lf 13221798021)) (node (lf 2886000675) (lf 116554944118791) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 9371999930721760002100) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195735) (lf 1103466580496564236) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1433759) (lf 3342687) (lf 999907975236354118) (lf 1433759)) (node (lf 15772000427) (lf 8633850929201975492632) (lf 15772000427) (lf 15772000427)) (node (lf 129207314800843) (lf 8265060184905422045248) (lf 129207314800843) (lf 129207314800843)) (node (lf 13208400242012121219142) (lf 7305541231908302716936) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14295670933) (lf 83569594793991) (lf 14295670933) (lf 14295670933)) (node (lf 3557187619) (lf 1053925882802765848) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556881) (lf 8053882952) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 1071931485487562760) (lf 2023635) (lf 2023635))) (node (node (lf 10805797005) (lf 1053942377691824182) (lf 10805797005) (lf 10805797005)) (node (lf 12819194011) (lf 8634085127377715462188) (lf 12819194011) (lf 12819194011)) (node (lf 48934106603593) (lf 981902373222563926) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 828750302432985110) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 1071957876451164182) (lf 155655)) (node (lf 6375596059) (lf 116553870278663) (lf 6375596059) (lf 6375596059)) (node (lf 17114341567) (lf 8633941016587685855284) (lf 17114341567) (lf 17114341567)) (node (lf 103972048106303450790821912) (lf 9371954915616207143002) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 1138699) (lf 3260741) (lf 936839987864404006) (lf 1138699)) (node (lf 12148121765) (lf 119855827959898) (lf 12148121765) (lf 12148121765)) (node (lf 116561924366468) (lf 918834386387435574) (lf 116561924366468) (lf 116561924366468)) (node (lf 9371954918370892693662) (lf 1103489671583268896) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 11879456905) (lf 3424627) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 7527136356769936703512) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 8634058116775067467840) (lf 112713566560397) (lf 112713566560397)) (node (lf 827469) (lf 8191029983444245594120) (lf 827469) (lf 827469))) (node (node (lf 7895918115861830975622) (lf 94564711235595) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 7896071249239915102252) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 9371909871923351961676) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 6272586616372495335436) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335431) (lf 3293467) (lf 7305658338692754096160) (lf 1335431)) (node (lf 35736342749209) (lf 9060679752) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926222913568) (lf 9371864822732938641460) (lf 175926222913568) (lf 175926222913568)) (node (lf 999920078253801626) (lf 9371999954911015813216) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 11611021453) (lf 3178833) (lf 882809992917844030) (lf 11611021453)) (node (lf 819750800901554310) (lf 128649974808583) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117661570228358) (lf 9371909859828724056118) (lf 117661570228358) (lf 117661570228358)) (node (lf 123709890896033) (lf 134701583630378) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 1053925882802536472) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 112157031759944) (lf 7449731147) (lf 7449731147)) (node (lf 17114718415) (lf 747672310840082440) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573015638421454856) (lf 981883680853491723) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015777091751) (lf 1144008871808401452) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 1053954471044661324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358953151) (lf 882782498684698636) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 7674728328156437577760) (lf 4630618117)) (node (lf 12953329817) (lf 112157031759883) (lf 12953329817) (lf 12953329817)) (node (lf 6644342851) (lf 1008905279423381556) (lf 6644342851) (lf 6644342851)) (node (lf 69825498701915) (lf 1103473177297993736) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 81605370723245044590002182) (lf 3277145) (lf 130854232637528) (lf 81605370723245044590002182)) (node (lf 1515657) (lf 128650914381835) (lf 1515657) (lf 1515657)) (node (lf 50033081294923) (lf 9371999931821271629878) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181459491) (lf 1103496271069052996) (lf 7181459491) (lf 7181459491))) (node (node (lf 117108257235091) (lf 810731504870522904) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460909) (lf 8265105198911463276568) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 1144031961552699464) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 7305793433487435923464) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 100064618414134) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8043744281021662281772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 1008922872817385556) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105569) (lf 882806691967041556) (lf 2105569) (lf 2105569)))) (node (node (node (lf 319495) (lf 3424567) (lf 999889283538681892) (lf 319495)) (node (lf 11476967587) (lf 116555078336523) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 8633941017687197483062) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025162959) (lf 1103472078591655956) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1187857) (lf 3514795) (lf 999913472794493008) (lf 1187857)) (node (lf 8633859947400709554314) (lf 7084360455804573614104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 918839885153534016) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7449960523) (lf 6124985639985762959368) (lf 7449960523) (lf 7449960523))) (node (node (lf 30238247673875) (lf 83569729011723) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282405043) (lf 1053925883742339096) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 139646433280072) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 10805747853) (lf 918839882200645639) (lf 10805747853) (lf 10805747853)) (node (lf 12752076954) (lf 1053936877919043628) (lf 12752076954) (lf 12752076954)) (node (lf 66526963769431) (lf 1008923970986836054) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 7305649325995941199894) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 7674737329858134196246) (lf 548875)) (node (lf 10805829787) (lf 117657073008712) (lf 10805829787) (lf 10805829787)) (node (lf 12819292335) (lf 981883680853655604) (lf 12819292335) (lf 12819292335)) (node (lf 1558297154224275482) (lf 1144034160576069722) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 614411) (lf 3227975) (lf 891806190613872682) (lf 614411)) (node (lf 810742502000967812) (lf 1144034161448697946) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834058006599) (lf 8043735279319965663286) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332690018337) (lf 1103512761327796256) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14027202705) (lf 3408249) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 8265006119719660945432) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989769924) (lf 1008911877701107776) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438324327) (lf 828750301493461000) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1253401) (lf 1053936877918584843) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 8633941012189639344172) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972369429) (lf 9371927886321861476428) (lf 48933972369429) (lf 48933972369429)) (node (lf 25233924214) (lf 738667310608580620) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1597579) (lf 3244321) (lf 765699903489130528) (lf 1597579)) (node (lf 53330676293649) (lf 954875276826345483) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691323553) (lf 954862085102796852) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853205) (lf 128650914381924) (lf 14832853205) (lf 14832853205))) (node (node (lf 13758472325) (lf 3342673) (lf 1071961177267748926) (lf 13758472325)) (node (lf 1450151) (lf 9060679780) (lf 1450151) (lf 1450151)) (node (lf 40136939708425) (lf 9371927874227233570870) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214564941984) (lf 1103496269726875696) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14161240211) (lf 83571943604235) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 918817893578801176) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 963886874261880904) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712696787118) (lf 7674638242969750470664) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 88520954929289) (lf 1008905281906409524) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802102669479) (lf 8265060173910305767468) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 8265105231896812109908) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310388959) (lf 999876089399148556) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 891800693055733792) (lf 10000343173)) (node (lf 15101075617) (lf 112159246712908) (lf 15101075617) (lf 15101075617)) (node (lf 13356277955) (lf 98962892423220) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701855) (lf 1103489669972656136) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1433745) (lf 3440987) (lf 7674737355146901635140) (lf 1433745)) (node (lf 10994466657705893576714) (lf 6641602569237720039448) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99740291233317385788735498) (lf 963875879145504832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6778806341) (lf 1103496271203270726) (lf 6778806341) (lf 6778806341))) (node (node (lf 10268876933) (lf 83571943997464) (lf 10268876933) (lf 10268876933)) (node (lf 12953460909) (lf 9371909843336049639448) (lf 12953460909) (lf 12953460909)) (node (lf 12396576851988690042896) (lf 119854821228616) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 7453376393276635529224) (lf 811059) (lf 811059))) (node (node (lf 1302683) (lf 963870384875814966) (lf 1302683) (lf 1302683)) (node (lf 106115288719513) (lf 963864886311043116) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804653068439) (lf 116556286427220) (lf 135804653068439) (lf 135804653068439)) (node (lf 3187075) (lf 7305793440084505690132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 3277119) (lf 855785095410728998) (lf 1368199)) (node (lf 12013854883) (lf 116557293224020) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 954863182198407222) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862815) (lf 134700107235348) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 5435957261) (lf 3359079) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 8043591147639215128600) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 8265096213702441074752) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 7674512142180183867400) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 47832447049751) (lf 810742494416699403) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499315) (lf 8043591158634331406380) (lf 1499315) (lf 1499315)) (node (lf 5704933395) (lf 8043735291414593568844) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 6493920523659648335884) (lf 2023543) (lf 2023543))) (node (node (lf 87971266199692) (lf 963875882433953856) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738356211759) (lf 94566053888044) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526426882073) (lf 117654590095446) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 8781397859094644441110) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 999881586957287446) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 6711476231) (lf 10671579287) (lf 10671579287)) (node (lf 17114325151) (lf 98964100153396) (lf 17114325151) (lf 17114325151)) (node (lf 122610379350219) (lf 1144034160576233562) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1663115) (lf 3408201) (lf 101166881636400) (lf 1663115)) (node (lf 56628540203047) (lf 123152148201483) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 8634031089679745056822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457315872) (lf 1103496268921569316) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 864774699392434200) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989720716) (lf 1144019866924908608) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438291535) (lf 7674566185375712411656) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 18143619768329) (lf 819754097288069172) (lf 18143619768329) (lf 18143619768329)) (node (lf 30239992635415) (lf 954857684640268332) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531272257522515988) (lf 1008918474770874444) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2105565) (lf 765688908372852748) (lf 2105565) (lf 2105565)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 855785095008075808) (lf 7158066364012550996100)) (node (lf 10625756967207516225552) (lf 981896874993221639) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 869299194036617376) (lf 8634040095779488186420) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101305037) (lf 139646433427558) (lf 15101305037) (lf 15101305037))) (node (node (lf 253969) (lf 3473749) (lf 1071964475802632260) (lf 253969)) (node (lf 11879620745) (lf 139646433263627) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852101) (lf 100062404050998) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859683) (lf 134703329247300) (lf 1859683) (lf 1859683))) (node (node (lf 46732801122323) (lf 112159246352395) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 7896161310237346398232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 116556286296136) (lf 13893198023) (lf 13893198023)) (node (lf 17248936145) (lf 936849886690279432) (lf 17248936145) (lf 17248936145))) (node (node (lf 101715631349909) (lf 98965375451188) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642742935) (lf 9371864818334892130348) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 9371909876321398472788) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061708850118878) (lf 675621313871790100) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 11074117765) (lf 3309873) (lf 999887084515426336) (lf 11074117765)) (node (lf 8265006124671624741008) (lf 981901276059746388) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13624729795) (lf 1053941275965571124) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451359) (lf 134699301928968) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1695883) (lf 3211615) (lf 999906875724726340) (lf 1695883)) (node (lf 11745468587) (lf 7895981166252251250712) (lf 11745468587) (lf 11745468587)) (node (lf 120410282221763) (lf 105561169920064) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029808365607) (lf 134704133767248) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 117108257235077) (lf 954846693215076376) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450129) (lf 1008889886126374936) (lf 1450129) (lf 1450129)) (node (lf 123709085573325) (lf 1053965465221333064) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007267) (lf 909801897425715208) (lf 2007267) (lf 2007267))) (node (node (lf 1794203) (lf 100064887078966) (lf 1794203) (lf 1794203)) (node (lf 12953526425) (lf 981879284820557868) (lf 12953526425) (lf 12953526425)) (node (lf 1108003719927611542) (lf 1144030862041202772) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293443) (lf 8191246162823429537812) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9739988966106397196292) (lf 3408193) (lf 936849888703545382) (lf 9739988966106397196292)) (node (lf 8338730055520019054755) (lf 1008923973335646294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 100062403821622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699612367) (lf 134700241453078) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 3288604689) (lf 3457387) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 810731503863889944) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448837) (lf 954868682172563520) (lf 5436448837) (lf 5436448837)) (node (lf 130857656139978) (lf 5903633718300100444168) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 84023517546408279781031942) (lf 918828891312324652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466515) (lf 810742498980167724) (lf 1466515) (lf 1466515)) (node (lf 6107586627) (lf 954875279242330188) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 7305577262904345001996) (lf 8121147447) (lf 8121147447))) (node (node (lf 120957017686156) (lf 105559827677195) (lf 120957017686156) (lf 120957017686156)) (node (lf 69823216672815) (lf 1144008871808794668) (lf 69823216672815) (lf 69823216672815)) (node (lf 66526426865737) (lf 1053959967663243350) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 792716003695263766) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3260687) (lf 936849887629803542) (lf 155653)) (node (lf 6375612447) (lf 105562176946240) (lf 6375612447) (lf 6375612447)) (node (lf 12953575607) (lf 8265006135112823734324) (lf 12953575607) (lf 12953575607)) (node (lf 66526963769369) (lf 1008926170144309338) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 10268778629) (lf 3178821) (lf 882796792335859750) (lf 10268778629)) (node (lf 11611185315) (lf 1144031962157006934) (lf 11611185315) (lf 11611185315)) (node (lf 112163408068740) (lf 8043699250522946633782) (lf 112163408068740) (lf 112163408068740)) (node (lf 8265145767599913156766) (lf 1103473178908606496) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 11879456909) (lf 3482023) (lf 11879456909) (lf 11879456909)) (node (lf 95119165653132) (lf 8633895965198249279512) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510062301387) (lf 8634040102376557953088) (lf 121510062301387) (lf 121510062301387)) (node (lf 876645) (lf 7305586267904576503816) (lf 876645) (lf 876645))) (node (node (lf 118209782161559) (lf 1008900880973791239) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387137825643986964) (lf 864785691287486508) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698602707) (lf 963882477289128012) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 8781316788803793485836) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597573) (lf 3195163) (lf 7305649331493499338784) (lf 1597573)) (node (lf 14966841503) (lf 6845693963) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 918833286741590068) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410684874907) (lf 123153356210272) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 9887797121270329483274) (lf 3244363) (lf 936845485422542896) (lf 9887797121270329483274)) (node (lf 11745419427) (lf 9060532324) (lf 11745419427) (lf 11745419427)) (node (lf 963883583311200390) (lf 963870382661222454) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 141302345490641) (lf 1103490771497566246) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 1008889885857742872) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 981896874993221704) (lf 7449747535) (lf 7449747535)) (node (lf 17114718443) (lf 828753600028393480) (lf 17114718443) (lf 17114718443))) (node (node (lf 48929945329673) (lf 954862082686615563) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512780695877238806) (lf 94564845682732) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330671253) (lf 1144026463994675276) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640414) (lf 855785093665898508) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 999900283084193824) (lf 4630585349)) (node (lf 15100813471) (lf 112159246549068) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 8634058110177997701172) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1103466580228128776) (lf 1826911) (lf 1826911))) (node (node (lf 385055) (lf 3490135) (lf 111063023157322) (lf 385055)) (node (lf 12416589961) (lf 139647037456486) (lf 12416589961) (lf 12416589961)) (node (lf 12101460469257547055112) (lf 100063612026934) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7181492323) (lf 134702925807678) (lf 7181492323) (lf 7181492323))) (node (node (lf 10182981044251920580612) (lf 9060679691) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879702701) (lf 954846691940007960) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 117654589980744) (lf 16040845519) (lf 16040845519)) (node (lf 1712305) (lf 7674701293364533772296) (lf 1712305) (lf 1712305))) (node (node (lf 828746454143238280) (lf 98965107179572) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 8634031084182186917932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 9371927890719907987540) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105599) (lf 7305649324896429572116) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1105927) (lf 3506485) (lf 7674737337554715590692) (lf 1105927)) (node (lf 3422871587) (lf 116557293060180) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 7527136373262611120182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195727) (lf 134702523580428) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1695903) (lf 3408225) (lf 1071965570348023878) (lf 1695903)) (node (lf 11745452195) (lf 774702706844860440) (lf 11745452195) (lf 11745452195)) (node (lf 129207314768067) (lf 918839883811356736) (lf 129207314768067) (lf 129207314768067)) (node (lf 13208400242012121219110) (lf 630578720528236552) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 117110136283269) (lf 83571944226840) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187603) (lf 83570937593880) (lf 3557187603) (lf 3557187603)) (node (lf 14027432081) (lf 139646433263688) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 8781650052977196253192) (lf 2023603) (lf 2023603))) (node (node (lf 14832378011) (lf 100064618807350) (lf 14832378011) (lf 14832378011)) (node (lf 12013887643) (lf 1008900882584829996) (lf 12013887643) (lf 12013887643)) (node (lf 66526426882133) (lf 981902373356781654) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 7305631311597431685142) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3195157) (lf 7305766419586253045782) (lf 548871)) (node (lf 4228112407) (lf 116557292929096) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117047) (lf 918833285130944564) (lf 140200686117047) (lf 140200686117047)) (node (lf 1794139) (lf 119853613351002) (lf 1794139) (lf 1794139))) (node (node (lf 106507) (lf 3342661) (lf 999890383050309670) (lf 106507)) (node (lf 11611185285) (lf 119853613269003) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 8633995060882726027318) (lf 1630279) (lf 1630279)) (node (lf 9371950412022486253726) (lf 1103490771094913056) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 14026940553) (lf 3506547) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 7822284261949826400280) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301381) (lf 9371927879724791709760) (lf 121510062301381) (lf 121510062301381)) (node (lf 827437) (lf 7305604282303086018568) (lf 827437) (lf 827437))) (node (node (lf 7896026202252887867526) (lf 94567328940076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098979476296319140) (lf 8043645201829859950636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569875) (lf 981896875664425036) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 7305631306099873546252) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597575) (lf 3326235) (lf 7674593220167616217120) (lf 1597575)) (node (lf 53330676293663) (lf 9329115208) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691389105) (lf 8265096207105371308084) (lf 106115691389105) (lf 106115691389105)) (node (lf 990912328639266970) (lf 1144037459111116896) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 13758505101) (lf 3211601) (lf 891817192172601406) (lf 13758505101)) (node (lf 12416508069) (lf 128651921014884) (lf 12416508069) (lf 12416508069)) (node (lf 963883583311200390) (lf 981884781036519478) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 141302345375905) (lf 134702523875376) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 83570937364504) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 1053954470104891464) (lf 6375989319) (lf 6375989319)) (node (lf 17114718383) (lf 7305676339897124077576) (lf 17114718383) (lf 17114718383))) (node (node (lf 88520954929301) (lf 1008905279020367879) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091735) (lf 7822338316140471222316) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 9371999943915899535436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358887647) (lf 7674737324360576057356) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 882793493800976416) (lf 2483200005)) (node (lf 15100813465) (lf 1053954470104891399) (lf 15100813465) (lf 15100813465)) (node (lf 5033746499) (lf 8634085131775761973300) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001999) (lf 1103478674856214536) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1187979) (lf 3342681) (lf 7674737351848366751806) (lf 1187979)) (node (lf 828759099600830600) (lf 128652189565034) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979623499) (lf 1144014369366933558) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772442819) (lf 134703328460868) (lf 15772442819) (lf 15772442819))) (node (node (lf 12147925139) (lf 810731505138958360) (lf 12147925139) (lf 12147925139)) (node (lf 11879686289) (lf 963853889852588056) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395921) (lf 1008926169741606984) (lf 53331750395921) (lf 53331750395921)) (node (lf 974931) (lf 7674728314962298044424) (lf 974931) (lf 974931))) (node (node (lf 1270031589404983306) (lf 918834384642424839) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416639157) (lf 963864884968865836) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 9371954912317672259668) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105537) (lf 891813891221798932) (lf 2105537) (lf 2105537)))) (node (node (node (lf 581639) (lf 3473719) (lf 828755801064947750) (lf 581639)) (node (lf 12013838499) (lf 1053958868151468039) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 864791192066850870) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862871) (lf 134702523645972) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1140957193) (lf 3539297) (lf 1071971067906162768) (lf 1140957193)) (node (lf 1417261) (lf 810731500642664472) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 9371864829330008408128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7181459531) (lf 828743704423596040) (lf 7181459531) (lf 7181459531))) (node (node (lf 47830433718291) (lf 1053925884748972056) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482931) (lf 1143997876692516888) (lf 1482931) (lf 1482931)) (node (lf 5839167571) (lf 128650914381896) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 6051198665889813790732) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14832378005) (lf 918839886160166976) (lf 14832378005) (lf 14832378005)) (node (lf 11946770586) (lf 94566053871660) (lf 11946770586) (lf 11946770586)) (node (lf 53332287348761) (lf 1008923971121053782) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260681) (lf 738672808166719510) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 891795195497594902) (lf 286739)) (node (lf 10805829783) (lf 119855827861576) (lf 10805829783) (lf 10805829783)) (node (lf 12819292319) (lf 1008905279020531764) (lf 12819292319) (lf 12819292319)) (node (lf 1558297154224209946) (lf 1144034160576086106) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1155211) (lf 3260743) (lf 855785096081817648) (lf 1155211)) (node (lf 1368103) (lf 123154362826848) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 8265096208204882935862) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332689952801) (lf 1103478676735262756) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 864774698050256920) (lf 4228243499) (lf 4228243499)) (node (lf 936861435992506508) (lf 105559962189888) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 61030076833871) (lf 7231844327605877866504) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 18143619768341) (lf 94567060668460) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296204436) (lf 864785694508711980) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 46734814781461) (lf 1008918473428697164) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161176) (lf 828753600296828940) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1335443) (lf 3277089) (lf 828759099197227040) (lf 1335443)) (node (lf 10625612834976808763408) (lf 954875280517398604) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197744801) (lf 8043744285419708792884) (lf 141300197744801) (lf 141300197744801)) (node (lf 14832853197) (lf 1144042956669141092) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552835717) (lf 3375445) (lf 891820490707484740) (lf 112711552835717)) (node (lf 1515687) (lf 8053882891) (lf 1515687) (lf 1515687)) (node (lf 48933703852103) (lf 1008906378800791606) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746397716005126304) (lf 134701986283568) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7748434236364146507923) (lf 100064618266635) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 8633995044390051610648) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448519) (lf 1008922871206674504) (lf 14027448519) (lf 14027448519)) (node (lf 2105583) (lf 792708307113869320) (lf 2105583) (lf 2105583))) (node (node (lf 101715631349911) (lf 98962757812231) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802102669463) (lf 918828888695078956) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775721031) (lf 963886875201421396) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388927) (lf 1071933684510818316) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 8191246169420499304480) (lf 11074084997)) (node (lf 106113677861009) (lf 112158239719435) (lf 106113677861009) (lf 106113677861009)) (node (lf 13624713411) (lf 1053941275965554740) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 1103490769484300296) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1695889) (lf 3490139) (lf 891820484265033796) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 774702703623634968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 1008911876090298432) (lf 113813212455107) (lf 113813212455107)) (node (lf 6778806309) (lf 134703462678598) (lf 6778806309) (lf 6778806309))) (node (node (lf 12147957909) (lf 83572212432920) (lf 12147957909) (lf 12147957909)) (node (lf 11879686289) (lf 8265123213309972791320) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 1144034160575987784) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 7674737322161552801800) (lf 679987) (lf 679987))) (node (node (lf 14698143899) (lf 981884783385329718) (lf 14698143899) (lf 14698143899)) (node (lf 12416639129) (lf 8265123224305089069100) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 1144030862041186388) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 882786896731209748) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3309887) (lf 882806693175001126) (lf 1630343)) (node (lf 15235080355) (lf 1144030862041055239) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021381) (lf 963870381587365942) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610245099727) (lf 134702523662358) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 2214731785) (lf 3457383) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 8264952076524132401176) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 954868680830386240) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 666607517547266056) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84022336846697872777953286) (lf 864785690750451723) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 8264952087519248678956) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 8265096220299510841420) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 828743704692031500) (lf 8523817079) (lf 8523817079))) (node (node (lf 120957017735316) (lf 981890280943468608) (lf 120957017735316) (lf 120957017735316)) (node (lf 69823350956087) (lf 1144008871808647212) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287332425) (lf 1053959967663226966) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 765694405930991638) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3293463) (lf 1071939182068957206) (lf 1106053)) (node (lf 12819095707) (lf 9060515912) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833775) (lf 1144013269854912564) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610379350171) (lf 123152148234336) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1155085) (lf 3424585) (lf 999900284157935664) (lf 1155085)) (node (lf 10846928735012479320070) (lf 1053965467167572064) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 954863184614424630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457250336) (lf 134701180977188) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1812127763) (lf 3539321) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 9371810764144247308312) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 1053947873035337792) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 720650713075810312) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48930482233367) (lf 864790093561856052) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 963864884029227052) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544182333624451366932) (lf 9371954907919625748556) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007261) (lf 828759097855049740) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1089541) (lf 3162407) (lf 882806692772347936) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 981896874993221643) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1153027620231119024) (lf 963869284357554228) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843421) (lf 1144042956669255786) (lf 1843421) (lf 1843421))) (node (node (lf 385041) (lf 3490133) (lf 936857586492899398) (lf 385041)) (node (lf 1450149) (lf 139647305891940) (lf 1450149) (lf 1450149)) (node (lf 44535120437257) (lf 1053942375477182518) (lf 44535120437257) (lf 44535120437257)) (node (lf 6913040483) (lf 134703463465030) (lf 6913040483) (lf 6913040483))) (node (node (lf 29138736029701) (lf 117656804573195) (lf 29138736029701) (lf 29138736029701)) (node (lf 1369129474381430800) (lf 8265096191712208519192) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14966972619) (lf 1144030862041055304) (lf 14966972619) (lf 14966972619)) (node (lf 17248936113) (lf 101164197281800) (lf 17248936113) (lf 17248936113))) (node (node (lf 101715631349897) (lf 98962892029959) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802505322663) (lf 7896161321232462676012) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 8265123246295321624660) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153061708850118846) (lf 8191029990041315360788) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 13221601413) (lf 3326257) (lf 828753601907441700) (lf 13221601413)) (node (lf 1335331) (lf 981901273039798283) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 98964100399156) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 1103503963624030216) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1302663) (lf 3244383) (lf 1071964470836396100) (lf 1302663)) (node (lf 129204361732267) (lf 8043555118842196099096) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206375243971) (lf 7822338327135587500096) (lf 129206375243971) (lf 129206375243971)) (node (lf 56631493189671) (lf 134705073340504) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117110136316053) (lf 963853892201398296) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460881) (lf 1008889887468552216) (lf 12953460881) (lf 12953460881)) (node (lf 14027448525) (lf 123153356161096) (lf 14027448525) (lf 14027448525)) (node (lf 2007251) (lf 936823495189987336) (lf 2007251) (lf 2007251))) (node (node (lf 14698143899) (lf 100064618659894) (lf 14698143899) (lf 14698143899)) (node (lf 864792845495992472) (lf 9371927868729675431980) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108007568553853078) (lf 1053958869091172436) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3318163) (lf 936830092259754004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760533807327459983364) (lf 3440961) (lf 101166210547750) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 117656804704342) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 1053942375476953142) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699612319) (lf 1103475377529241626) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 5436088337) (lf 3506539) (lf 5436088337) (lf 5436088337)) (node (lf 95119232770189) (lf 9371756720948718764056) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 9371900858127027437632) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139946) (lf 6051207670890045292552) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 100615582834835) (lf 954857684640038923) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 7527091331768779194412) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 9371900864724097204300) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 7453151215494289850380) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 105562176798784) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 8264961099116549947444) (lf 69823216672799) (lf 69823216672799)) (node (lf 48933972287513) (lf 1144031961552830550) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326221) (lf 855785094336987158) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 101165136805910) (lf 286725)) (node (lf 2080595991) (lf 1144019867529101376) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 864790091213045812) (lf 12953575599) (lf 12953575599)) (node (lf 66526426767385) (lf 8634085152666482901082) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 10268844169) (lf 3195205) (lf 7674737338654227218470) (lf 10268844169)) (node (lf 12148056227) (lf 119853479051271) (lf 12148056227) (lf 12148056227)) (node (lf 116561454579844) (lf 8265060179407863906358) (lf 116561454579844) (lf 116561454579844)) (node (lf 9371954918371161194654) (lf 1103475377931894816) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 14026940557) (lf 3359091) (lf 14026940557) (lf 14026940557)) (node (lf 96768634421388) (lf 819738703118647320) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082829) (lf 963875881427320896) (lf 114912724082829) (lf 114912724082829)) (node (lf 876621) (lf 7674521149379438624776) (lf 876621) (lf 876621))) (node (node (lf 118209782145171) (lf 1008900883859898412) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347742228) (lf 7527136367765052981292) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134467) (lf 8634040108973627719756) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 7305586270103599759372) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1138823) (lf 3244315) (lf 738678305724858400) (lf 1138823)) (node (lf 8191210140627843104918) (lf 128649974579207) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028272) (lf 8633995059783214399540) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253867210) (lf 1144037459110969440) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 9887797121270128132100) (lf 3293515) (lf 999895880608448560) (lf 9887797121270128132100)) (node (lf 12282290339) (lf 6845923339) (lf 12282290339) (lf 12282290339)) (node (lf 113263053914246) (lf 8634040096878999814198) (lf 113263053914246) (lf 113263053914246)) (node (lf 123710025113761) (lf 134701315194918) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 83569595187224) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 1008918473160097864) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 7305658325498614562824) (lf 16040943823) (lf 16040943823))) (node (node (lf 48930482233353) (lf 963869285364187188) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107957927) (lf 1053936877918814252) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 1053954470105104460) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884563640382) (lf 936849886958714892) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1071957877122252832) (lf 1409392645)) (node (lf 123705863954585) (lf 112156897542155) (lf 123705863954585) (lf 123705863954585)) (node (lf 4765294659) (lf 9371927873127721943092) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 1103469878763061256) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 647199) (lf 3178841) (lf 114361558040656) (lf 647199)) (node (lf 1515697) (lf 139646433280011) (lf 1515697) (lf 1515697)) (node (lf 12101460473106039078920) (lf 1144014369366786102) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 6913024067) (lf 1103490773510832196) (lf 6913024067) (lf 6913024067))) (node (node (lf 10268876947) (lf 139647037456395) (lf 10268876947) (lf 10268876947)) (node (lf 1450159) (lf 9371900836136794882072) (lf 1450159) (lf 1450159)) (node (lf 1712209) (lf 1053959967663112264) (lf 1712209) (lf 1712209)) (node (lf 17248690353) (lf 855758701897170952) (lf 17248690353) (lf 17248690353))) (node (node (lf 828750302635278472) (lf 1144013270459334708) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076626847213796245654) (lf 954857687056285740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 1008922871475208276) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249067233) (lf 828753600833699860) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 73735) (lf 3522869) (lf 891802892078989348) (lf 73735)) (node (lf 6644097059) (lf 116554944118795) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 7896071254737473241142) (lf 1613893) (lf 1613893)) (node (lf 140202833862875) (lf 134699570364428) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1695919) (lf 3440993) (lf 999910174259609674) (lf 1695919)) (node (lf 15772016811) (lf 9371720692151699734552) (lf 15772016811) (lf 15772016811)) (node (lf 8043708269824413548682) (lf 918839883945574464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13208400238163494748198) (lf 5534689829625983565832) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7822230218758660702340) (lf 83572212662296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691405347) (lf 1143997876692353048) (lf 3691405347) (lf 3691405347)) (node (lf 15101206673) (lf 128649974825032) (lf 15101206673) (lf 15101206673)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 10403094669) (lf 105557948628999) (lf 10403094669) (lf 10403094669)) (node (lf 12752142506) (lf 9371954890327439704108) (lf 12752142506) (lf 12752142506)) (node (lf 48934106603545) (lf 981902374564741206) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 720658409657204758) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 8191210135125922136086) (lf 155659)) (node (lf 6375596055) (lf 116557561364552) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117039) (lf 954862082686779444) (lf 140200686117039) (lf 140200686117039)) (node (lf 52232909840411) (lf 1053962166686482522) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 221195) (lf 3162439) (lf 1071947978161979430) (lf 221195)) (node (lf 12148056197) (lf 1053962166686400523) (lf 12148056197) (lf 12148056197)) (node (lf 47833655337027) (lf 918834387595395126) (lf 47833655337027) (lf 47833655337027)) (node (lf 1843297) (lf 1103492970118201376) (lf 1843297) (lf 1843297))) (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 7896071238244798824472) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 1008911876358930496) (lf 114912724033677) (lf 114912724033677)) (node (lf 630829) (lf 693629115311538184) (lf 630829) (lf 630829))) (node (node (lf 7896026205551489900678) (lf 94564845453323) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1098979476296319124) (lf 8265006130714777223212) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8043744303020015894674) (lf 8634058123372137234508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139654554370230) (lf 720652912099065868) (lf 139654554370230) (lf 139654554370230)))) (node (node (node (lf 1204363) (lf 3178785) (lf 747685504979615776) (lf 1204363)) (node (lf 35736342700049) (lf 139647037456456) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389089) (lf 954862083760619572) (lf 106115691389089) (lf 106115691389089)) (node (lf 999919527894007962) (lf 8053899364) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 112711552868493) (lf 3244369) (lf 909831590682116158) (lf 112711552868493)) (node (lf 1368229) (lf 128649974808587) (lf 1368229) (lf 1368229)) (node (lf 44535120453701) (lf 8634058111277509328950) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564942032) (lf 1103489672657010736) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 1143997876692123672) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 112158239719496) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485263) (lf 765686709349597192) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84122774184073) (lf 1008905281637974068) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505339063) (lf 7896125292435443646508) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653250196) (lf 1144026463994839116) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304358887615) (lf 891789697939456012) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 7453376406470775062560) (lf 4630683653)) (node (lf 12953329809) (lf 1053954470104891403) (lf 12953329809) (lf 12953329809)) (node (lf 5570617411) (lf 1008905280631341108) (lf 5570617411) (lf 5570617411)) (node (lf 69825498701911) (lf 134702523547656) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1187975) (lf 3359067) (lf 891817185730150462) (lf 1187975)) (node (lf 1400875) (lf 1144042956669141003) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 918839882200711232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772442787) (lf 1103503967650562116) (lf 15772442787) (lf 15772442787))) (node (node (lf 14295408787) (lf 819738704125280280) (lf 14295408787) (lf 14295408787)) (node (lf 1450157) (lf 8634040080386325397528) (lf 1450157) (lf 1450157)) (node (lf 53331750363153) (lf 119853479051336) (lf 53331750363153) (lf 53331750363153)) (node (lf 974899) (lf 882780299661443080) (lf 974899) (lf 974899))) (node (node (lf 1270064574753816586) (lf 918834384642424843) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 101717107974297) (lf 963864885103083564) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068487) (lf 116555078467668) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248821441) (lf 936849887495585812) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122439) (lf 3522871) (lf 828759099599880230) (lf 1122439)) (node (lf 15235063971) (lf 1053958870097805396) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 9371810780636921724982) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162911) (lf 1103489670777962516) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 2214731789) (lf 3391845) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 7527082313574408159256) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 7896161332227578953792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 7231790284410349322248) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 30238650343447) (lf 83571944390680) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 810742495758942252) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1144042956669141064) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 6124985642184786214924) (lf 2007253) (lf 2007253))) (node (node (lf 14832377997) (lf 918839882200645643) (lf 14832377997) (lf 14832377997)) (node (lf 104465551409306) (lf 1144008871808630828) (lf 104465551409306) (lf 104465551409306)) (node (lf 66526426882121) (lf 8634085150467459645526) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 828753600967917590) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3211543) (lf 8191246163922941165590) (lf 548883)) (node (lf 12819112095) (lf 123151745351687) (lf 12819112095) (lf 12819112095)) (node (lf 17114325175) (lf 98962757976116) (lf 17114325175) (lf 17114325175)) (node (lf 1558295504352788506) (lf 1053962167626055770) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1269899) (lf 3293511) (lf 882806693846089776) (lf 1269899)) (node (lf 30239724199971) (lf 123154631262304) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 954863183272247350) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287299617) (lf 134702523777060) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 864774698184474648) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989769868) (lf 1053947873035321408) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 61030076833839) (lf 7305631303900850290696) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 13745439023113) (lf 94566053412875) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 9371810775139363586092) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1008918473562914892) (lf 48933972254741) (lf 48933972254741)) (node (lf 25233924184) (lf 747674509863337996) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 1597587) (lf 3326241) (lf 7305703374689027883040) (lf 1597587)) (node (lf 10625756950164884619280) (lf 963882479503720524) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115288670369) (lf 8265105214304626065460) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810651) (lf 139646433427556) (lf 1810651) (lf 1810651))) (node (node (lf 13758734477) (lf 3391829) (lf 936856486981271620) (lf 13758734477)) (node (lf 1368201) (lf 9329115236) (lf 1368201) (lf 1368201)) (node (lf 44535120453641) (lf 8634085132875273601078) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214564843680) (lf 1103503966308384816) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1220629) (lf 105562176487435) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 918817894920978456) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966989007) (lf 116554944118856) (lf 14966989007) (lf 14966989007)) (node (lf 1958097) (lf 882806691161735176) (lf 1958097) (lf 1958097))) (node (node (lf 101715094462601) (lf 98965107015732) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841255) (lf 8633995055385167888428) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 8634040113371674230868) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310257855) (lf 5903633724897170210836) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 909815091565248544) (lf 13221568645)) (node (lf 123705863905425) (lf 1144026464867303500) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161584323) (lf 98964100382772) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 1103492968507588616) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1302667) (lf 3539291) (lf 8191246189211708604484) (lf 1302667)) (node (lf 10994736874783114616842) (lf 7527046284777389129752) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 120410416455883) (lf 105559827742784) (lf 120410416455883) (lf 120410416455883)) (node (lf 6778560549) (lf 1103503967784779846) (lf 6778560549) (lf 6778560549))) (node (node (lf 14295441557) (lf 918817895927611416) (lf 14295441557) (lf 14295441557)) (node (lf 12953460881) (lf 981868288362102808) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502259728) (lf 123152013983816) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1666396739890462770) (lf 891787498916200456) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269907) (lf 1008906381149601846) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 981879283478380588) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 1053958868151615572) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227907) (lf 7674737328758622568468) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3350935) (lf 891813892429758502) (lf 1122313)) (node (lf 12013887651) (lf 1144030862645379156) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 1008906378532159542) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202699612375) (lf 1103489670912180246) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 3288473609) (lf 3391851) (lf 3288473609) (lf 3288473609)) (node (lf 3288703013) (lf 810731502521712664) (lf 3288703013) (lf 3288703013)) (node (lf 42336231399437) (lf 954868680964603968) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 8191020976244990836744) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517438318590189256710) (lf 94567060275244) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 810742497637990444) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 954875277900152908) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 7010429357724455305228) (lf 8121147495) (lf 8121147495))) (node (node (lf 120957017735308) (lf 1008911876090232843) (lf 120957017735308) (lf 120957017735308)) (node (lf 69823350956079) (lf 1053936878858616876) (lf 69823350956079) (lf 69823350956079)) (node (lf 66526963769429) (lf 117655798054998) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 828759098526138390) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 828753601236353050) (lf 1138821)) (node (lf 14966579355) (lf 6711476235) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833759) (lf 7822338320538517733428) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245066955) (lf 1053965465221365856) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 9887652990688889487364) (lf 3457353) (lf 882802289893998640) (lf 9887652990688889487364)) (node (lf 10847144907794593103878) (lf 1053965465221333003) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 9371900852629469298742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738332016672) (lf 1103503965503078436) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 918817891968155672) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 1053947873974894656) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 8191075019440519381000) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 48929945346057) (lf 98965106786356) (lf 48929945346057) (lf 48929945346057)) (node (lf 65424633159703) (lf 981879282807144492) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531270608053633044) (lf 112157031956556) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17181868252) (lf 7305703363693911605260) (lf 17181868252) (lf 17181868252)))) (node (node (node (lf 872488965) (lf 3211559) (lf 891813892027105312) (lf 872488965)) (node (lf 10625756967207516176400) (lf 1008918473160097799) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1153027620231119008) (lf 9371909858729212428340) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14832804045) (lf 1103458883646619656) (lf 14832804045) (lf 14832804045))) (node (node (lf 647185) (lf 3539285) (lf 108863999901766) (lf 647185)) (node (lf 12416491657) (lf 128649974824971) (lf 12416491657) (lf 12416491657)) (node (lf 48933166948361) (lf 100063612010550) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181475939) (lf 134704134553680) (lf 7181475939) (lf 7181475939))) (node (node (lf 46732801155093) (lf 119855827861515) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381414416) (lf 954846690597830680) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16040714443) (lf 981902372551442504) (lf 16040714443) (lf 16040714443)) (node (lf 16040730801) (lf 999900281473581064) (lf 16040730801) (lf 16040730801))) (node (node (lf 6789122479188201341064) (lf 98962892029963) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802505322647) (lf 8043735273822407524396) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 981901273710936148) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708849987774) (lf 828750302298767380) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 7453250307880231714852) (lf 11074183301)) (node (lf 2617548835) (lf 1008922873824018516) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1144013269855158324) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424395685918) (lf 1103512759717183496) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1433735) (lf 3277151) (lf 936857580050448454) (lf 1433735)) (node (lf 11611234467) (lf 8264916047727113371672) (lf 11611234467) (lf 11611234467)) (node (lf 129207314784459) (lf 7896125303430559924288) (lf 129207314784459) (lf 129207314784459)) (node (lf 61029808136231) (lf 134706147213400) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12147925125) (lf 981868290710913048) (lf 12147925125) (lf 12147925125)) (node (lf 1466419) (lf 9371954879332323426328) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 1144037459110920264) (lf 15101206735) (lf 15101206735)) (node (lf 2007219) (lf 8191291192222633558024) (lf 2007219) (lf 2007219))) (node (node (lf 14698111123) (lf 100062403674123) (lf 14698111123) (lf 14698111123)) (node (lf 12819259563) (lf 1008900881242652716) (lf 12819259563) (lf 12819259563)) (node (lf 9076798001593970114710) (lf 9371999948313946046548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 999880487445659668) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205138888510980100) (lf 3506497) (lf 999900283486847014) (lf 9740205138888510980100)) (node (lf 29140078338083) (lf 117654589980683) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289221) (lf 100063611781174) (lf 117111747289221) (lf 117111747289221)) (node (lf 140202699579599) (lf 134702523695130) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 5436219409) (lf 3162479) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 819738699897421848) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448781) (lf 8265105220901695832128) (lf 5436448781) (lf 5436448781)) (node (lf 130857655943338) (lf 6493929528659879837704) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 118207768879251) (lf 963864887317676076) (lf 118207768879251) (lf 118207768879251)) (node (lf 29140480991253) (lf 819749696892747820) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698586323) (lf 8043744298613848326220) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 7674512144379207122956) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214846491) (lf 105559961894923) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 819754094939258932) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426865689) (lf 1053959968602800214) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 882806692101259286) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p42087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12728f3d1e7013d49ee01680e8a387470c06552798aca03a293bc32b0e65202640480caa4eb1e8c201527381961ffc48f87e700fd49c6033819b02ed446e34a911aa4df487c457526d8ffe032a8dfd1bf053d496692c80ca9247038c3994909924624243ab5241a4822112924c19b249149ae4198234a4c7019c9315269a43e215a933c0f524cb019c0415263808601ea930c19b01ea0c348e7525f80ce478a92ec4250679496e34a8556a39f019c8fd88e1108a0a7400a8007239d47ee03387ef103a47ea8f5d1eb054149664028873920221ca8e9c0cb23a608f292bc819104d476600d80cb23b21f52427c8e1109d0ffe104808f07fd22264878888913309ac181482b90ee22621ffc3ff039a21d4470882aa3cf479c06548019002032a8edc0cb23b6073288dc0cb0aae446c3ff5255a47e10aa929d2210469494603380ed013e01f4927d21f0fed49362ba86470c25492e3238e2285a70244169524980ce03d4100823502ea491e40c8832a48b22cc43b87fca487213c920c8e10ff548fe48a887c8fb723843ed523d8ade17fc8db47e18fc222f28a7d14f0d3548ee49488d19246234248ac917122948e640380ca916f248c45b52378a5647fa89ec2c1060d2126424913d066d48d68d38380a46715843a452318efe193c3d4522f86b21102916c359087948ae3038c7c924b249c49291aa901b203449087e8a45314e407452278a8a1a22912c07104420eb40c45223923e2122420c90f10814886419921f921e1faa90bc06b242d48760cd8234a43701a406591ed02f548661c091f5a34e1e4a3fad1f50fe9212e42591f5a3ea0ce290bc04100f546a68d48792a42b03ec8ff521392421fd2908c921109547ae8f58840a41f094c221520380d6480a8f3c7ff123e1fca41ec0f105ea0ce23eec05100a607e23e9c83d108a1f4c3ee87e7112e479a906c8030195479e8f3807ea417032c24e88032413243c4495207908a238444b520590b60ce2901c263053d480622685c1094544de0299136a3ff032c3ff87d310a60ce28fec11d23d147ee03d800502e947e604f833723ef1fd48fac92110a947ce04d91f18a6603a28f7d1ed019547a68f480ca9033243c40c51ed903247ae4878802a3d32014899817490b71f7442d51e78012127240ac91f10294796034804301ea066c8f1c07b2377032c8dd87e69053240441451e1911e20ba8e5d1cb1079477e1038174a3bb247c41e482592422092447c91f111d476e41291d9924220028ebc82f046d470e8e18806a3ab08d406591d3a37620ba8e8c1230311206e40d89011085473e0ba807b239b20548e5c91f0fcd472641891c7924220328e2c359088544a604d9128a3870a748e0c7dd108923de49188f6a37f211406587dd100d46f6131829ca377247c3ff51b98eea1f943d351038eea440a437c7750f251f8e3f1886e84e709cc13a876ca2bf190c8af51b78b3646d645e87950fc31f8448d47e58fca24928d9c7550c2546c60c283c6a35f02b428d51ad8eee1e428d5c7750f5146a61c191a7922621864918860a34b244c3ca519d8ee246723efc9150fbe21f421347e58fca24443ca51a38666109a8d0c7d31156154a8cfc783092e170a8cec36b071d466e09b8382a3331f84474869aa32f1d541c151958eea1e528c9d12b0075464645c859aa31f15bc309518d8f021ea28c5c2310851462621483a3230f21e4434c92710d1461634c88b7124623928c1c15703e946063b7857d0c82055c2d4486390c610a43ef887ca2ff2494493885ea2fb19043cf517b86c20e0a8bcc76f06da05741c751778c6a1e7a8bac5e9092e43928b9c1710745242e48587569173245c45c48218fc220828b8c8b5119f249c467516f84a61ae28b6c7df10d60e8a8b5c5c3116a230649388c0a2d30fa41f5837905d5459e48b8862a2cb0d741a480e8a2c700d401b86d0a2c3190c056825103ed457e12780ad03ed45763c385ed22b705c42e251598eb6441a8abc32705d5455631a84df0a25454e3c891518d32453e48a891711cd45363c083f50741452e2f191498ada1662136c26d04d60fb28a3c3e907da0264135832905d5451620583e8a28717442e581348bbb116c2ee5141813614ec22d84eea27f0ce441e913d923e214a89dc54104461744342512fa23e44bc2ed513980ea129a89bc06f021206e40445135801200140008521096a16e424d8177112a44ce480881aa2630db41c6512f8432447c3c48688a25b036c070803aa25709b4137876c894b01d429d84a4a25314f427751278a8a03a2892c63b0a2d448e3b087670bb1448629b911e9f7b3f7c7de85b91fb5447e10c86848d3b192c34e48d9923e236288ec63b0a35446e48f88aa8bbb026c29d84e68baf17743b185d6a2331ab4355879ea22f1a94351879ea21b026c22a910ca22b14d4343c07508a6129a341c68701ca1a0a889c5370d1144460378535094d443e037810d01114436281853309cd442e29a84a4a2131d74883c6430f3d23be49188eea20b18ec3cf46198cb2186429587a4826704a409981f4a2071e4c3d39101922243fe4938924a1fb1de42f98794a1f71dec3ca50f98b02160c01d50f784e20c9c15550f58c8e43ce2ba8610a1e317a42a590ee99ff33fc2f585ef19a933fe669860119fd32868788c750c023282878c5eb0bde31da877c4970985) (q (ReplayFast.packedGroup 6 0x19b43df5359807e12f427e807d26af493c05053558446062239ec73d0f3d4d4e39787baa6a31c9437f534fa67e10829a6c5250ffd4ace03892b2a6971d1c3cf534981da00fc03d5347862e48329a2c0e70ad14d0e3e487bca68318fc3cf533f86e60fb299ec40901d14cee1918225254d4ce61129126a66f1a5c2a85335888e126a999c72701d14cc60918190a59f088403892cea65f08dc050932da42620c2995d2db090d449e1989126a65315042e884aaa64f203c3fb53258a8212b2874d0e90a62439a921c2f324854b7e90f880f10324b7c03e532389fa0282990c63f0b514c7e34b8236a63b206c151531b82ee44cc00d53198a6a15a298bc7410f3d4c5601c8484a6271fb4988c835046d4c3e0bb881510154c2e07e930aa61b165c0a2530b8d2e475e47591d6a613495c0e853079022006a982c7010d9e0a4a981c45309594c0617680b8a5ff098c91182d8a5fb18340e852fba2560a4a97cd21f00fd4bde2a18686a5af03dc26092d6a5eb1f6442f52f3888e1272978c7890f754bbe11092ed82460622975c047013d4ba63dc833108414b9e4628756a5cb487c03d52e3820e143c05c52e188a6121a902d2050fdd2126178830b012247e40038848a4870124130809f24860b5296fc1450bc605da96ec88108514b6e22c84570ed94b6610588eaa5af14942a947af86621ebc21052c78f8e1e2433687baa56f21a442f484b86160bbc130884b05a94ad64748698a5530c34951c0f100920bd48fc5289822215a2941c3c903151fd607887f4a50315bc2368598a4ff03c418692c6a4e3484c04f47f58fea027a936c19b23bd49861e8825a87931e341e143c187821d941e4525d85da13c405c525b8542481e903849c8cab084432a408380ce020a424c30b109147e604691f8a37f01ac8df51eb80d647aa928c0ff25451f4e03687d2a3cb08048f2520181f24a22493c52324b52486187925c923f0c6494149178a524802487c08d24a1243610092b6921701d49544907840249c2482c20124c1240e290927e92030234940407f80ce01fa03dc06700f50206033808080fb019c03e41cd811e073214ec06b0539028e04680a2814f023405342d581220b520e8c08f03a1127e036849e893b01b424e409f811a027a268c09309a1126e036849a894701b425144a180da1282151c06b05450a8603582a082f701a40bd417780d205da0bcc06902f105d60348174899f024c26740a1811a0282052c08d01490b6604882d889a7024c26942d781220b5a0e7c08f039d23fe0da92b491f7245c48548c3922e230a44ec917113921ae48b886a8faf243c3eb48c9921e232241dc90f1075203e487880e91d7247c93647d1923e1f42450c91f11fd220e48f88a09103220c44048679106219a474c8eb11d1235647588d4918b23ac46248bd91d622f247ac90511f523ce48288f4913f241444f48f1920a23c23ecc9270fb1238e49388f290ef21dc47148cd90ee2332459c8771165223643b888c91c3238448148df9202237a465c901119520d648088348fab24843ea48879242221a41cc92110711d5e48687568fb3241c3ab401b8fb2006a3ebc7d700351f563ea801a8fa31f4400d525381ea019c92952d580ce07fc07b81a10082494a8dec06b2379477e08e806923bd4b4e0ff92aca2af02648ab510b80ea442a273c09b09cd02e604a80b887231dc41c843938ee20e4a274c09b09d113b604d84ec855701cc15542eb81320baa2d4c76f0b5106260388188831f01c40c7419180e206420c6c0710319062e038818a8b5f1dbc2d745ab8ede16aa2d3c76f0b4d16b63b785ac871f1dc41c743958ee20e521c6c771071912a603a84a8895701d425551318ee244c2252c45b094943de03990f6a5a31f1c3cf52cf866248a2424c84905a94b360388215036a0622929d25300f5474610a8071035a4742956c08f2559020e34b84c101054b2e366803a8fd71fac48788570679485e07b9216a59301c410a81b303114b1618780fb25894b1e035825f05ea44fc14e51218d4e4482962c4250675129e0148037094d195632a921b02f6196440e925990ea100a32ac6570caa496420152c3861e0cea256c07509594b06344868b257f161431652bd8e4a4aee3e287c090eb238443a5003a0f20e7480152b98c9e2f2a454c8771151208e48f8822908b023407882f50092027a3edc01b0fb6211295bc119032a05d295ac073042a0ec40c452b3842a03a2958c1830bb54abe02b910e853f01ac14f48058a6e1d22044c06f0111032e40280caa55b046c0e652ab80d60e748f552a9822614d407452a782264a9629b80e89023240440852a3896e154a950c42504694a7e08381faa343223c3f347ff819646843ff529d868e03a294dc82511214a661ea83c2a48f491c11e51eba3d6032a8dec31323794a5e0d38236a52b044c94852939122228e49088a2a523026418f80e889d7026c275528f80ce032c3ff891f0fce01fc00391bea51b0d54074528781d202540fb51ed819647b40bb489386621cca401c0cb0ffe200c48f890f0fce224c943849a89df026c277528b80e60c840745289897a1542041c083244208f2941c209011e4a0a943c00900fd4a161ce91cea50704741ce921aa4f749ec2775281807e028a403c0cb100e23844818722a4fb147c033844d24f949fe033927d896e) (ReplayFast.packedGroup 6 0x2912a37c47308da2872a36c3dd06da085c3b8825b0c7a0b041c981e107da0ca49688420a8d74f6487d54698d7a1b1465e5467a72a126aa32cf81033e3d9a91dd23b0c25518e0cb81a51ff5518603a85d6a8bf04440818f7ea8bb1bbc425545b807e13d405054598c1e133aa2bc4c1097a4042a2ac05f02cd514e37784d0a8a3081c08e81cca89f14ac377831701e613d405087f32446220c268801905b151369378552a897484c050530d809e4c32a24c099065203a2a23c0f700f551160f7879ea88720440a2480d897e165c406807ca883046408e8f68901b20340a2527180f649c43f451ed80d247b292bc207039a495c0bb543f80c600eaa1ec7c70f7550ee185826105de0b52a1cc21b02560642a1bc541095529ae29d8a6aa3df08048f78178a2cf459c43e5435880a0dcc1f354338c8602dc0fd5431a1fe1e92a17c56d0bc2166aa15c56d285550b632792310d3623a4497542b8bc248c42cd88b9125550361a58442a79705541c753c785160e32561c6390f3d2a9e31c85a6951b16143144a7f865210824a1c943158529ae22d91389497044412d448b816e0c1a240c481004a122a512c1070171263e02e850b08aa120a4a1c943151a29ac4c78a4b0b5215f451285ef14fd292e5468a6b154e18fc3858a4a958f192c34d4a9b8c6615fc2d44a8d931e17ec512498fa78e2b1c4c789132329263e4688aa7278e2b1c04780930e16292c4c793cb0c6a503454d498f954e1c344c7870b149623444a1942b28422a32a15d3c7158e023c04993ab281629aca048a9aa8530db41f654278ea21662a12c56d116e1662a11c57f0b594fae05b93eaa84318d405b941f83b607e2a0ec78d0bbd506e3c683c4a83315f42d554178c9e17ac34d541586c20fd41d153f98c7225ae2be85a8928725ac54d8943151a18f49fc8a6b28131dbc4ef53f9a78e2b1c3ba808f01264eac9fac8d3122a1e4a9f3c5610d7146de3c6818507892afe17183ec93ff17948db494392d62a6c31889430eba277e3e5879e928725ac54d8631026e250c3138aa70e0a1c2c4ff4943a78e2b1c3228775128624a44ef87a893ff292c26f8abe93bf0fc431893c7158e076c1f4875f06e61e7c4ef87cf07ea27fa4a1c6650cd218c443081db12854f86129843e9287250c04593e107d20fb419480e927ae45840fb8a4b01564f9a9f0c35f06da4fd24dfc3f107d125ae4b58a6b0bee04dc9fc8137137e25ac53585f727c25024546869928271914a0054118c6a137c31353e1a8122a349e38ac70ad616142cd8a7f116e193ca08496b937e4f1c563896b0afe15f49f08a8d14fe234432585eb2823239434c54058f1a06142ec496b937e4f1c56387750c82055c4b586050f2a246c47486990c8a192c9ff8a8c937f26fc3008a24937f50145358137278e2b1c3ba808f01261e44489891110c2234487f94110c2a1ea454683f102c626fc0ed83e906be0e0aa08d40514d623449f093c7158e19143258a8d0c664ffaa07c6410b4d5036546940b8c9618529f0c08f012615ac2bf93e0a80b4f1c56387750bee5014a03d3b111cd501609b85f728122a34a039404a813023c04993ab0ade46468c888d2a80f18dc34a82290bee4f1c563877503b607dc02c8795026e4f1c56387751286022c4898911116e43fc2cd85a10f5215ac1f8862d07d2049c1bc803b09b613ec52554058bee4f1c563869b0c8a192c3278a8d14fe500e2c294018c6e4ffe0ed8628a38b1f348e2447988f24ff644388aca7f71f343cf53f991ca239c45b89150b361d343ca53f784621a829e3c7c5278d4fc69f88382a7eb0e0c4df53f382c216b29f8c74f0f294fbe2a38698a7db17dc2cd8599026e119c9f5c1fb0a3608a42a386a0a7d315fc313528d868a4a329f3c70f131d4f962f293b0a7c71d643cf53e18c2e2a329efc72d0e5603a49eb85670d694f7639680e8a7b71de43ca93d9a47e10a29ebc251048a03a29eac76f0f3d4f4e2b086aea7a3058c1c953cf82ae16a29e6d1150b4d4f2e04780930c6218e49e553c7a78e2a9a9e5ca8d275629aa9e4c3f108514f1e9e3870b0c86292a9e3c79f0eb62a9c382870d157e263c9e2c72527870b8c37e53c185c60f9a9dfc32b277b09ac17553bb869610f29dcc7b707d14ede31b879ea76b49349d9c8d3276324543ca53af8a6e159c07453ad82c616a29d5c56f0c2d4ea60358897241247049068011053d4e9e049852b11d54e9604a810301d14a1e321915f250d4e8e31a862ca74313ac277845522394e7e90988909f4303e407680f71f414e7624e91a100fd4e6e2a082130b9618841288684a733086408892a4a72f18f40fd5395a34201f29c9c4b30972427a964c12b25914e4633a85850c4d1ade35b879b0d614cb604f932d046d4e3e1ea8190a71b08341ce8174a717122431985a8a71307240c4538788a61744992538581e6012c27e80a2a7071f9c03f51c3811e01ac18c820923854e0610a843304b54b2e36792caa6ff1b443b6537d8ee21e7a9bdc66d0d5d117e22f845d0ed94de6415849aa3b7024418a91daa6ef481c14f537591be197a801d003215d4dce0f7934aa6e314d489c536f82ce19040fb536d8afa169a9b5c8fb11a618429b4c6710f8e4d9e39587baa6cb097c93191cb05394d8e1b5838ca6c3148c475535f80e20884074535d8d4e096a9adc7890f8e))) (q (ReplayFast.packedGroup 6 0x24cc03a807100ca1ddc35e86e70dc61b64931831b0e1a1f9c3f791e5129223ac42d834f045a0cec7fc559589be1beaac2ca53097a13047b285490a9e56544b787971226244448d88b721fe23a434d81370b4256144ac51ef873a0c648f755858b6201d40398071202a4224ac5956d12e21dcc3c695850f51565603a802d003a06ec86a9053090e01d4039908900e240542d880df01ba562cab6878d2b0a0f6c21090ce94a73d942a5807500de565430085f50c061a5c2f48a53150629cc4b78f170c7e06ec4b555959eca01bc03a8f56ab2702dc28d55898afe1a12aadc42f04b54a4e12f95369ecb12dc25a80e101ba01bcac487c51eca1a2c7b04f658a96152425a84b72b121f3439a87c52b2656547b2807300de3caa7b2c5850b6218340378f650c463d8c9498f5a9ecb037c06e807500e201bc7b285df0dbe1e34210955b13b952368a78796a5271134a469293099d56562a78549096a12dcac487cd0f8a01bc7b080dd01c21a2c2d880df00e601c40378f091e56559c787878d123e10847a3559381c2037403786891ec1562625784b7096a01bcac48f4eab2311342675489840e5222ac7c02d003a121aac4c02d003a121c25a80e101ba1dbcabd95892b16561c342480780e601bc79580651ec655c418d8806ab1b0b1c3a4558b8f1255b2ac4c76f01c2037434495878c661e7aac2c065073a0c6449a91eeab0726544e282811565560643083809f7f0374067819304b63efa993c0a1264e05129cec019000e4e727dfc07100de3efa0b5c16f02d64762abfc7e7111e126a9cfd39f014155f609f85a0aaf701d40378f61096e438aabcc07500e212dc80a819b20a555de93187e7053623aaabac07500e601bc25a84c11e4d55ceab985e10bea2842ab9ca190bc629eaab8c07500de3d8c36f8f56a1db037403a80712032437c1ce86df21a24ba4876556781c2037403a80710d16559c344556faade55c453d8603142155c62f685f1143155be4b089530bd22572ab6c07500e255ae2be85daaad301d4038806f1ec23c2c2dc8f58aacf16142ed55659e7a06747804fbf9f7e5594776807100de0654780556580e23efc0378f129f7f3efc0cd81a11f713efe7df81971fc505ee151881b02f545de07080cf22ee15a2ab1c19b2089558606780e12abf15a4aaec643262d556e038806f1e160e747a455598f524ad695a892eaaaf0fd48c684272aab220449855538c6e076c0fa555190c20e0aaa7ca1912a608c44f4554d8f3e1904aa5c643090555260398071082e551e1b983caaa8b01d4038806f20023ce40cd903eaa8725a44a9849712b95506039807106d60f1a973c78325ce467aa9fc07300e210341e0553d827e50baa9dc7ed112a12dca9cc49b001201f2a9bc30d237d1f4e3e9829ea313081c1049188aa6b0dcc1f45533888e12c424d553184be54be18d829eaa5b503c0b3552b8aa24be697c88aeaa5301440808088aa4f00940168033007243e42d555258a3e13cc267847711122292a91d12d227154862a19138a6cf1f149b3551f81aa034c3dc8732aa3b142ca8dc45509cd54663c587bc914f134438f88e1114d545e30781d0a4eb084418e9274aa2b081c08e817aaa2701a41079238aa23161ca87c4630ed9543606780cd08aa018401d550b835a062aa84c6230bb9541e106817aa72318d426b9390aa0b08c4a81d3d90f2d54063b694ff8a7e1bcc23184e8a79b19b43e386af0afa4f342ea54fd805a00743e586b90ac2121212cc07100de09640e054fb80e2062c01780e8a9f315f4a7bc78d0ed953d63e7879ea9e7160424248bf8e9a1d3c45f54f18c7a1ad21e7c3cf233952ce3c5840d296553be10b9448a9db1e342ea54eb8f36136428b54e9807643e40a785a8a9cf192c30854e5816e0c0a861c3f5085142ee85d8f410966430aa71d06d20f21bbc8404ff79fee41bc1ce9094a9c323042e254df8136025c31b862aa99318eca6454dd84b2110aa68c09b012a00cc00f94d0a9b71d5c45e8598952f1c3454b54d9917a1d5aa67c641299d535e3218516a98b1c3ca6254d58f121a12a65c7110f4d25eea65897aa9a717fc09f94cca9a3121c28c54cf8ede4feaa66c38310ce24743ca54cb8e162632a63c095012e531aa64c09b012a158428b54c78c7a094c0fb54c58e1a2922a61c4cd0c2153062fc94bf8ade166aa5ec09b012e18cca5b51738f0e45caa5dc56d0bce166a45fc59b0706219c45f536f812a00bc00f809726de07caa5cc09501320c0aa5bc57f0c5952d604a8099060952ce3e487bea95f025404c94aea963026c04c9350a95f0d2c18154ad85160c12a55c77b295545b68b6892aa95352a41d154ab87461e54a54c7e31239529e33686b2a94b192c30952bf8136025c95f54a3807e01f49278900a943025404b863d049a07daa4fc8fb125552763928748a93747340ba549980ba02e2a4bc27704f21db2a4ac76d04f20fb2a49c8d111ca1a6aa48c091061648e2a47c06b04be1f42a46c52b089a1b7c251548b8dbe1282a44c11d23d9521e049852911d5521634986971ebd520e12f8282a9031a4432f547f820a0bec05c547d8dd20baaa3dc10f28f3085c0745477821e51d610c80e8a8e742e425e90c6a8e3150c2554bf38e1a2fca492c925122151860389460a75b18f42be93aca8df5124074809707d92916a378a0908e2) (q (ReplayFast.packedGroup 6 0x21baac4d58500de39643cf5585805a00742d295838c76120aabac07500de3ce479e84b51e7555264d782671ea2552435286a32b2e55d43cf557985ea47faabac07500de396c72a84b11ca555262b089aea8631dec7ecd1f522f53d7e016801d0ede121a7a8c07500de3d847ac84b509623d7c7a8904b0f963f62825c02d003a14342d284829fb301bc72e879e9df300a400e87710ede059a532c1db2a6928c65228a3108de299254ec78b2a912a6682484b720952a569899262935f3f640b58a95135e12dc25c9543153203840678073092e3be453d908b2b1655b42b485030e6e2a8c3b086fb211e1c4c54e49af952a3f640b5807300de26bc7958a991df32a8424b86e10dbe29ec3c8958b122250c45514a9582d62a840378a5f0bf63be4ac78a951e9d3be60b58aa114be17ec7ec84b314be3be43cb5543896612dc03990852b4a25127ecc16b154201d47ec954314be17ec86a8a9588e22a52aa1c07500de550c4d78f56aa873f6407080dd019e01d44d790e321aa12f486f85690c7e169c2be95889fb305ac4a0826701ba01d4038806f1fb2151cac78fd7135e3d5c85f90e3202a0b0407c8eeb058e428c18690cd20a655e4100890523ca258494283970a4a0f6c86792e921c9433606e80cf00ea06ec12d81eb08464aa47d74fd9805a0074243816b2b2e3f6428690658ede4c5a4d7c16b1542099c30385ef12c229ec0ae958b2ada26bc551878d10de275c7eec9131fb721848bd4fd99542037c06e807500e601c485e90872026437c30385fb0bde258452f8a7b2b1655b43c683db13ae10841ce90cc9faf01d403990892aea421a775d06709824192133c26700ea01bc7788eeb1fa73f5c2608fd89df3244c45b85a09dd701d41338e711fb6445c0b582670a8e01bc03a8ef101c2033c5508569152a2a6477584bf0bf617bc7e98a5f14f614344b54eeb95421ddc3c889191222227c46084c308ce11c452f863f0b5a15ac2be919f14f5099e13384b31dd63bdcac295609def12e425b8fdc9dd7099c25984b9096e3bac7ef8fdd00e201bc3538fbb1f8607040cd95429dd73f7c9fc8fdd2b0a00b400e86a51faa2276883848284cf05ac0378ef704ce227477c8eeb1de53be6038806f2b060702775c06f00e63bac39b8ef92b4b1b7c54c489d80de22742588eef2b4a25843038aa0ab4b4fe4ac7489d80de3bd2133c06f1dee2274133956f1de9099e03780711dce560c77495a11de9099613382650fb1568e3ec8910ab4306742dc895cab071a9c779cef5096a3bca44ec06f1dee01c4773816b113a3ba477a84b50b723bcc3538a7a913b01bc0388715845207020b5c06f0d1e1c5444e816b1de94bfe44a920922664834007817682d72274347871500ea01bc0b58f56913b18042fa86030bd229cc4b7918115051d063b387610bb505ae07080cf0e2a05ac3a08569113a4bfc3b7863f262d4bfe014801d02ce3d8e3b89106913b1c540b587371292055c44e86010bea29ca44ec07300de3d8c79586df2b4105ae4a4806f2b463d7208fc30d00ca200491c95370faa470437086dd023e048414e87d902d624443c8896e8e2b252438a84b91eca227295ac3192509424e16390a49f970a7c1cb90ec913b1c5425c84b3129200b400e8ac1092e22745418945090e562cab68ad10ee64ad43d24945a1b21cdc86e489d897212cc07080cf00e61b7c753908b210a56742b44715913a038406e807500e21c5430085f50c0617a4539896f15061dbc0ae85d72b1655b44e2868915a21e3431989e522f6217c87f918d07ea4fec50247159f9622744a4807521be3b5439b874521ca428c7b28ac10582419c38a905303da4c5a38ac04300ea01cc844894501ee0c6c0389015033647944b7807b0e2a0f643f38ac925fe560c1719092ab4718042fa860314e6055c4b755a19eca2b02acfc861070d22767e5894901c2033c03a959f1fae15a444e86010bea17a45398a8312af18fc4b5489d92ae3d94559869911ce227436b84c292af01d44ab559f929212cc25c95852ac23f72ac2c02d003a1dbc2438e6e9f9f038406791070ad13f367b582011ecd3f2e4a480e1019e01d4ac28fcf1f9a39b42b484b32b3a3f2aac2c94901c2033c03a95851d8242fc86384b30ad242e4acec7410a1a1e7aac2d59f2b3a18042fa9584ab3b25244b786012b39567e4a486032b3b3b04ab090c69f8b401c0cd90429ecb45443cb494980ea01bc7b289491e72130485f495785823f124a4ca5312923d944ab84bd0982038406e8075005a0074abd90d52b371a1454d8486ab331e5c3f0914a92af294c2608f6501ba033c03a89570376096c0f684391daa1e7a4abca53097a13047b28075005a00744ab90d502ae121aacbc02d003a1212ac2c15714e5255e4a48a5309823d942a580e101ba01d476a957b2af21a14345895727ab18d44b2c7c50f3d252652984bd09823d944a481932b0a55e406e80cf04b607b421c93d512c956164a48a5309823d9403a80712b0a065c80a55859eca294c26080751fb144be0cd8fba9f8301d40388fe5032e3f024b2c075005a0074897494994a612f42608f6500ea00b400e958512922594897c48721a92596070807500e201bc2be957b03822a6c8974949897a13047b285490a9e25bc3cb89131232246c47788f311d21a6c4b2894912d13fe63ba87a49293) (ReplayFast.packedGroup 6 0x3d643548aa09ddf00b400e848300e601d40378f2700e23c144c7850f1ea63d54049851f058e3cc418680ff23da08041038f1703c63c32771c06f00ea01c47828199026e3bbc7718f2d1e1a07a40f181c112b225ac4ae4f2d826e3ccc037807500e23c140cc8119040e05dc40b91c7104a3bbc771813701c205140e8804f1e9654747a9860f1eb23cb40e0895912ba3d0e320896a9e5b01bc03a8e5501c203740f7879f0d521f143444eef80de01d40388f0502323bbc7868207261e46a2777c04700de01d40388f05023201cc79381451016203c40a87f7271a05dc7a180bb07c6027c7778f2c9e6701d40388a9b14b2175c3318ef394be18045394ef1823e01bc03a80711e0a04dc7788ef31eaa3d5c0cc85b70bde12ec7ac8f4b216a3cca8d4c0470289433e0a290cd901e209a799cf3700ea01bc79950b580e201bc35481c112dd3cde016801d0c72560a790c04701de4c9a779c11f00de01d40388f051de23bcc78b8195026e3bcc037807500e23d5c0e085ef12dd3bce037807500e23c143538f590b6e3d5a778c06f00ea3be47ab4eef85e20bcc79882b91e413bae1ce89049d4b066c4a0d31300f51f8617a80a28d63097c14e44c38fc21e5a1cfc16b1e7212fc85a416b897212c479b411f823e18f40b542678ef21e520b5c16b023e038406786430ad105ae08f816b0c8a518403a802d003a419c779863d03da0e7c13384c321be12f486a85a52a95130e03a80712ae612fc26090d3202616942db8a58873f191431e81ed28c201bc1cf9573097212d42da84b114b216947a6439f8c8a51840398071098612dc845901920b2066c8709092823f05ac322946100e601c40379485073e419c779811f128214b43588f351eba3c2479580ff061a170449e82c12a263c8c8e0825f053a0e5c1ce8f471d4a56143574ea581ba033c26181bb2ab51ac64a0864528c201bc25a85b50d6255bc53d81bb2a911ac6a3086b0928301d4037864528c201c47aa8f571e0a1a442db8a7b0d631ac40dd8a830c0e257208fd0670c8a518403a8071023e25042609013033e16dc4ae81bb15061adc3008a7a928301d47eb864500e2437c851901501f2148c186820f05823bac0218ea5219a414c34a894123c93a9603a80650d6207ac7d7808d05ea479a08fd0670c8a518403980710a5a12e425b908b20324294160820f0b8203dc8709069127a064c03c825f2a6e124408f439f873e3bbc25c94fc873f01d4039839f1d4a4c5a1cfc07500e20e7c73c9316873f521403a839f1d624c5a1cfc16b1dde55d403a839f033e066c76a911920a50e7e1868eef01ee05ac1078ef12aea1914a3091cf250a0e5c1cf839b219e16dc4ae83d9150646a44d350cf80ea3b54867879f2b0b037c06e87cf0f8e1082abac64528c201d47e295751daa4c5aabac64528c23f14a7ec4b305064c5a870c52d00ca083c2e0893d1fa703dc18688eb23da1f9c002807a9f8b3bdc77cc5e90bde2a82778ceef02d61914a30807500e23bc439b8ef9097240042db8ef69df31914a30807500e601c485f900720fa432c2e086df14f93bc6777807502d63bc47e290be9de301d40b5864528c201c403784b920023af40cf85b712ba44640e34eef82d61914a30807500de3bbc79c8f3d0b6a12c47e98f369ddf3bbc0b5864528c23bc477c956f037643842da8ef6a1c301d4038806f29f93be6322946100ea01c40378f571e12170403780731e561cdcab88a7c9de305ac77786450f961acc0dd8ef9262d3bbe0b5864528c201d4038806f1de23b9c77a85c109623bbc7e9d0e11def29ec3008a829de701d47798ef71fa53bce03a806f1de63bc2aa4c6931e3553f67828f170b6e1a4c53d5485858e435e3a290669f8b419c322946100e201bc25984b90506401c2e09119038e3f144ae506780ea55d4794cf290972412e25b90c69e5342fc4d7c4c121791a8e76a84bf1d8d130e322946100e201bc78e8f5d1e121a542e08a7a84cf1914a30807500e201bc78b8f57290a3c142db8a7a82d7099c4d78f2902d612dc25984b90d46130a44dc2c721711a8eac290db0d464362261cf2902d6130c4d7483984c646fa261c4b30972277c141cf5f1d9905ae13389af1e521f2c03a816b098612fc26090d31da60a0a261c07521be3b5425e90d5050756143cf416b9e5201c403a90d7202a26bc133904b0d4e414c0cd80f502d60a0c86a804500f601c403a90150d4e414c100819b01ea4c4a141c07100ea435c80a89af04ce3ca482586a720a6066c07a8073211242fc2a384670582130c833889b0086097c93188610fd220e416390a3120a45ec17b8282a1c31584acb50d79e5212fc4d7826720961a9c35194fd0d4601d47639316a0971f2c03a90e31dae12fc26090d721c2412c3cf51ef896e12e47a886a52126431a7a8d0c9058e429a7a2c7c70f9e037c06e80710d521a9482c9019120a0e5c1ce842121a13ca64d7826700ea01bcaa48f291eae3d5425d8f4b0f9601bc03a95851e6739543cf4f2980de3ca472d8f5d095e3d3cac289de9e5355d40378f5101be03740398071096a12c47948f071e9a16e4ac487cf0f8e1aa41638f1b1e660674ad395a923de3d1450255a981be03740378a071e8b10941ea84211e8947be07d80650eea21bc48890ff0f4a1ea42978425126e47baad3c95112e225bc21295a5924a)))) (q (q (ReplayFast.packedGroup 6 0x17ec44e93f90d4a256244ec13700e201bc403c95d0d4b09340e046a3823e10dc0cc85110b7204dc03980710d4608a435288070d5a1aac353825928c227cc54185fb14b216a43b1876b113a10a41f883cb0f7e274c1fa8a84913b21f448a87930eee29f2403c0e1019e15a477b87b192ae3bcc2fa85fb15411a9603a807112ba175c35387b08d4706642dc813700ea01c403781c112ba175c3d886a527f21a8c016801d1ebe22723d8c9610c0225ba351c95d026e50644ac85fb12dd10de08f8511026e01c4037890d086e0704351849512d11a8e486806f023e04dc0388437038224cc78e80731e5605ac28886a3072e0e747a387b100de047c09b807103823c742888f5d095e25247a789611e6e561435c47b1840201cc0378f2b0232038406e8065058e3cd418680fb019647b441a85b10b8255a43d887370d161e8440347b18d1e08da351c933040201bc08c80651e5247a407d8a36886f01bc4a08f5d0a2210dc25786a31e9d10de0b5851112823ca408f8119121a01bc7ae852101c2019449a8ee3086e032c8f688290b621704ab49451223e076c787443781ba01bc08f816b0232243428889411eba14847788f47086e037c4eb83970842396c10782072af63c3c3d88a5383ca1e7a4ebc16b0a2225040378f5d023e04644868521086e3b8c06e80cf126a096c794806523d2083c52983d513ad3ca6039806f1e560c3451b4ee380de3b8a778c06f126a01cc795806506320e7410691e91dc703fc51bc2c71e6924d6046808f1dca078c787443780e601bc7958065086e10bc79a8f47061a03fc1ce820d23d224cc1e9893492831444067890d128203842b48643146d21fe474887e946f01bc72d9316928301bc35394611ec21704126895c921b01bc72d816b0a22047c09b80dd019e064c0ca8f1d121a3d3c2578f5d1282096c35686ab0d4e16bca308f610b8229642369107146d250621c82531f9d2436037811f032a3c740c98e5b02d60374067802d003a1a8c12d84392a991a8e79b806f1cb6277a0b5c11f00de05ac351819703323cf2351c51100e201bc78084b9200d05ae833806f0d461444486816b1e79243603786a31c9e56744864297808e023408c82011e1a03bc3fb87f310321f5c475829702e924363518511023e04dc07080cf00e201bc016801d0ad2120c9fc890d0d4e3cf40e28f3f0b6a2572486c06f00e21a8c7808511023e04dc0df8f132b423cf238fc0e1019e143c2b487cb1e6e1e7a351c6a301ea03dc0768511096e12cc86b9099212e3e744a090348d47047c020807b20ce1a8c38f8511097201c48038f5f0a2212e40378511023e04dc03881c52ac21a9ca3090c90b82257238fc7e7102a1fa408f80410a2212e409b807300e201bc03281bf12663b8c821900720fa3d4c486820102324314293844d0e3d3b8e037811f026e01c40df89330fce20543f48511096e010403980652082401483d890d040204640bb848f09261c7e38f87d49d4b083c54cc5c102ed1c7e14b88ea8d471444259807320ea12dc85b87ef10b61f9c45091dd01be01d4037802b0e6e1d1485d90970a5e1b7c188833924061c7c176947d21211446771811f00e201d43519001032e3af4288806f026e3ca485f81c52ac21a9ca308ef121811a8e2888ee3023e01d4038802d003a0b1c3518a9928c6428c26090a1090a01d44a08f9f01da01042788ea50fd201ea752c0ed0082512a54cc6a30a22047c7718041005a007454c819702323a944a08fd7242e1fa48e38f33090d3d4e016801d1e2f140c8868ef99536120a752ca99032e03dc02080751d4a3f5c90b87e924263be47d684c11f5d3be6016801d014213c42424ea5805a0074242850d1ebe4c5a54cc0f7008201d4038901509820694809807b0fd2484c4a08f872b2e13c405182f505823faa4a0cf5f127707bc98b483b85ea097c18692a31276108c3fb883b1082520c14e837d072e0f7249dc2f5013d1a8e2888ee300ea24ec03a86a301c2033c88c955e927724ec26084bf21a524ee86a84bd21bd144603a8511207e24ec16390369277047c03a8511207e3b8c03a80711fca046409b8fc100e640ac90b87e70fd2471c90980f7008205142c8894120a22a64824846d08d202847c682c1204a523c049893b0a0e413a54cc075005a007424184f10a1e02847c6494180ea00b400e8547097a121c54c45119dc601d403885111e2e25041009013098240524a0cee3023e068407a804100ea01cc0388941210e404c8508119242e1f9c75288150d1e241c77c90de92833b8c08f81a101ea01044a489409e6716440a24f179dc603d408f804100ea01c47998949058e3c5c80049498d1e2522799c51100ea0b1c85e4f318c6a145a796d217061a46ea78bc2011d4939e610080f51d491446288820100e201d410290171cf2445c03880751cf25582288cee3023e03840678f170ad21444aae81370f3a07ea288c0e1019e15a403a850f0a221a8c98b4f278a224c5a78bcee3023e068407a80411e2e4b944194f178d1e3b8c08f81a101ea08da778c5b712b93b8e03a806f023e3ce47788ee31ead252634a89489e1b03bc0504eefa8c22a0a771cee30b2200b400e807500de165c7a584830bf617d40388f05033204643218eef1e1a04dc0fd4f0d80de01d472a879f1e1a1914a30895d049a55ca786c07500de) (q (ReplayFast.packedGroup 6 0x439e2249524a1c303fc19e50db81ea4a5a86bc523290121260788848a1a314949284f038ef23c0a771c0951dc542f608793808fc301243f050bb8416545a85bc76f29f142d6297948aa14303cc9915099864651ea84bc7c7294d424e08e9256a12303cc9ac508b81fa249a490c0fb1241245e0368916921f00fc4874fe58c6e3f927cfc6331f3d252628f8948926b087c49a489da7f22272786c0471e19421e3219592a0d31f34a0650678c765342828c2152a15413e3c493cca0930fd48c65037844a4ba2480c0ed12013d7e3e48f5ea06b0db41f343cf82aa0f3a817cfcb202e02e2815c05b0525409627584e90afe11542d6501d89d613a423093fea02f008c012901385d6039c2744feb8dbe1f4a7f2c1db0c553f5e0ed8fcf8c521dac1f64fcb81a60354175803909d13f162a2832b01d12a060498a8121ea2a3a7e0c76507cd3eb612994f09f3f076c51b4f9d86e60f0a7c6c13f29753e1ea7691d09ebf1034a8c4f598f124d0a7a9c19b25693d4607b87d29e8f1dac1e34f45a39a01f279bc42f28d93cce1b683e89e5b111c24f4f29831e4cc40e44f0f85de4b123e9d39d0fa50cee4578311241a155c2a9822d09e24c0419d4f0b8a8a08943dc86889e0f1f1c3df4f038bca15b42e34ef78c7216a271dc7830ef21dfc71d4ef38f1a12a217cc3ed05f2451a778c78d0ba20f1a49ec03f12793b8e0378101224d39e626086970aad29ee40d817894bf097c18c829c946f15fc31444938eea124a4ebc453221525863e687489293112427984ce928b09349eb866b031525061389156927b03b493849358a7a188c344493382564892486c6cd09ba1bea476c63d13bd233e02094469143009422a951106d654b244dc2690555201e17183008fcb092c3e4843e8f6312ec27e804b01e6148422387b12a6622449048887115e11dc2fc85508f6312ec27e804b01e6179c2f6847727fa1542391c08f023a081c8ec471f80ae0222288c51114be17ac52c45118bee179453d42598d7a05cead1879282d71b7ca97411f81c2033c0398071023e14440b581730e3e12e402084b3096e3fc4808901904b20b1c7c48ffb01da1c8c2b4873709e2407436f82c11fda1f8492095308e4705cc288811f00e21c7c25c84b3202212dc80c8259026e4e5c38f84b900e212dc80c8e7b22311c7e038806f026e3c2425a84b11e0e3c0c38f872328c23c2c2da8a8300e201bc7848607100d1c8e038806f1c86445a38fc7b11f891a9632181fa8d4718fc2d646558ade1662249c7e50f4910de41f829c85431f7c3cb4297846e20dc45985548507080407d91ec84b33d7c38f4173823e04640b58511026e01cc21b84b9096e065c14b817321160a0c12c82c7214a03dc90b830d0fce20548ee82c120d24d9412f8397053e3a9487690ea85070a5c2888437096e12e4259817321b23cdc039908b023e065c0b586a321d60a0c35c909300e6422c0cb811901ee485c18687e7102a4774160938d20d243449b2825f085e3f2a141c511096e12e47a291ee82e70a5c08f8437032e144425980410972046409b807300e201bc0328655038224cc35186a502e625749fc866d0cc625644b8895f0ade166445a88cf0c22184c293844d040e05dc40b881f104a1f5441584a30efa0994969902e82e7047c21b81970a2201bc09b80710caa070449984b3097201cc032849302e6421444d904d272603d41008f2c82e714442498497052e047c21b819700de04dc0388655038224cc25c84b3050605ac03980650e3e1c8c7c7902f01da0b1c81c9217061a1f9c8ee88eb02e60a82391c68f008239e2352c511097212cc141811f026e436c7a9871f0d491a8e32285c128c2257232ac2970a2210dc25c84b30506047c0cb8119026e1a9ca3086a31ea61c7c32a895d0b821a92351c2970d4e518408f8437032e144425984b900e6421486d889b21c24e4a32ac11f026e0a5c12c86a728c208a43478511086e12e42598283032e04640328f530e3e1a94107852d0b823a94351893d13e6207c43b87970cba197c48e8881085210ac1fa83f701ee1952352c511023e010425c816b00e642347d990e71ea2023422692170fce523c160906a8d47170454142978a220a5c35186450b823bba351c511052e2a8421b84b9023e065c25b811902d604dc039807100de25bc0e082290d3e23b444086a321160f6c50282c7214a485c3f38815271a10a2351c4b909660a0cab042978a2210dc25c84b30506038406786a50ad20a5cace9542852f1a9408f8437032e144425b84b3097204640398745052e4e4c8428945242e0c3429786df0fce20544508ea5271a569439142978a2210dc25c8797123623a407080cf0d4a15a427884b30506047c0cb84b7026e037403980650e3e1434ac78a9b12d61a14351848f0b82124c8468fb3052e1a7a352c11f086e144425b84b3097204dc86c86a52b1e227603880750bae038406e889c8d4b144421b84b7097212cc86c811f026e038406e802d003a1a8c2e0959b21d51a8e08f8437032e144425b84b9026e01c40378a7b12ba1e5c0e0891b045223a435044378a22047c09b806f086e12d425885b90d463d343528ef70f63038406e807500e200b400e85d70f62120c44eca9b2b161a22352c437023e066444e806f026e01c4352896e913b144421b806f023e06642dc813700e2) (ReplayFast.packedGroup 6 0x309a96ec45b0a7613a291ac7051bd53f3e31b81db0c523f3c3ae858d08c20b7c9fd879f09d21f2c06a80e5225a02c40fc81f702a6096a884c635059e3f5a7e0d2dd12612b267e087be94df1dd43be8e2e936f0d8491a48f58e0a30ba432c0b506050b3e88480b70c86219416782db136e52145648a6f269a4fac47a95c095932a3c5648a70ab831c1453355bfa1f2169a7c3cf870bad56f63c4876cab77244c46890f4a407480cad993ed0c7e0b7cadc554daa9a1e52adcc09b21f2169c2d48455029e00ea8d3d1a70f2d56deada8d570c0e2d6aadac6010c0a2c9aad9c63f004a11fc05a95b189de157428d55af81ca1082ad6c74d0f51501ea03869aab57193c6f152038c7e15fc9018628a7e718fc23f93f2ab530f441e052518c0217bc6f7520389ae136c04d920324a1569e08f8a2a93d3047c4f455a387ea51aaad0c11f145149460ef82df0afe18fc928803b015e11fc28d85ad0226518a43fc87f0855567601b802502cd55ce2b7954b816e55baa45c3610709520605b8643286607dc09b81cb070651f63aa8616a7db00b49f653d38b0e00ea432d109136e02dc32182cf290a2194537934d27d623d4382947d27a6371a92ad2550f2951f63ba80b70c861324325947d0f2a244c48d88d111d2502c34d81cb045207daa3ec6011a6d23d605b84c911ea522c382864327a638729fac13f24794fae9f587051ba94fae05b856f0c861c14ab793d31c454d36715934d0e0a374a9a6c4c911ea4c4e3828e2e9c571c1471b4a6f85b6381cab98a6d14de38ac3828dbe9c571dd49f580b70e0a342470185f72b421e5413e8913123a4904183886111021d5419983832b3a10aa703d57306a65204a3e802d09dd29be3828e1294db1c147084865a2120b6cab98643016e52144db84c91c0e2b246ef8ddd14de520432184f1262621949e98dc890cb1dd4536864b27ea502ca7381cb0eaa07e40fb813704520e0c42f886510c243fc474887b0d361a74215860101fe4d32564d5730c8645049e9856f0c8602dc2648ac91c561dd4496954a9c5702dc715956f8bee49043cb4ac98ade13247148ac91c7a192ca73948111a623544688d1f117224bc4729049199255bc34d859b2b3b08a409b9432a69b1ea43d2831d07f24d32ab7c5f90bc22dacab78dfe9c0f0b6cab98643016e52144db8dc11c32385c3ba959d2b424fac70355a18bee1e54489924110c21d541c0559d84fa566e1a783068f4f1e041fa87a6ab1309040745573816e190c04d853f09de00b422a90870aca1cec074879f03a61d7c0fb821707d15216a42952b2a0a0f8c277957303f207dc01b80252ac309240b3554b8f2a244c45b88d10b364eac09b81cb03f154be3a58790a7db038427752418c86244c48d88b711d24fb28c8c11103ed26de16784c9248255848c88705136e316447a8c52a91715bc321954b11a6234445c88e527d94ff646a892f0f494646ab08c55136e4ff4264919127d715843e5955ea32331846318643189a54bc2fb954b2322119c468813711ca4faaa40c0b70c86026c1a9938928fa140c2b2948103a603a29fec0b7099214fca45952f08e230624dbc9b70136562432187c52a5654149fe9593a51a1d22ac4c9b70c8614fc2778455210e4ff6a42950527f95586ab08c44ab0b1f243dd41738d8a1ddc0b955838c764f4e3e593d2a7674eccaa55393a72624aaab7c1850bad24b62fb85fb1ab523f63b387610ba923d63be871328a223f447a83f1125923f62b786c50efa514447c88fd11f623541af956f275555ee1fa8c00a42f1e544898861116e485aabad2350f2d218e431917aa323552c2b785f7232155ce277802d289155be0e583e8aac31c146214db18c96193c6d852e58bf24b92aafc34f0e91556e2f586011a655536acf8912aa9715bca7355498ade539c9fac77527e9550e2cc85c3095e1a62a9dc03b06f654de2c4876caa5f31146268c6118c615bc2fb9171a9ce45c42cc552d8c9646aaa95d3670f8a4f8aa92c6571bd9545e32595a4aa17542c7145511a2f6459c215550b8c96385aa82c41b290953f687f9048a9f303fc3ff5473a8e63cf2a5dc70519e9529e3828d0ea91715849d054858f8a4f8c3df54838e0a3122a40d3fb0a361d7c2b2933d07d151f62ae853f12c151ee2fb85a0a8db0d44183546380be0c1a962c0e304b5442604d84db09ae02dc31a82db03b60b7ca10940303ee18a409490510eba1d8c3b59109258a4fec1f487c50f9653bc10b825b00e610840dd83c6924b24943ca54518d8a1c4c37854478c9e1a6a9ffc47122954ff62b29448a79b0d2c18349ff8ef227fa9cec0630a353f767ee90fa925b24b43d35393922a21ba962c0cf015e4b129c5c21301d14e261a98960a703047c4cf53598bea17dc6b153438e0a358a998c5f50bee35b2996c5f70bc23bba993c70516d54c8e08f8a0ca62733d4987c70519f14c063828d46a5d317d42fb85e11a914b962fa85e116454b1601d92c502260a3418352c58a36018c94bc34d060d49c66e387051b91495e3828c4ca4a30b6c0ee80e8a48330bc3828c30a42f465c2cd5203823e28a43828a1ca3f317d42fb8c1a936f26dc38289c0a3df03e4a9548a78a56229a8f3c6052a09476e031938aa3b303bc99651a984464e228abc20923b5020e07c8082a24f03c48fc4e7981f239e2876c0f92a75))) (q (ReplayFast.packedGroup 6 0x4fb69f684ed059e5974b1e96132d0a59b431f84c92bd253f430286010b52055c59554fd8eea53f43868b9317b2192c3ca8911122a43fc7e7904906e62e02a7ec7751c1e345cb43864b06e61e5465e94fd12215a16b09857d0ed61324b4295e90bd65a266fa870d17a15a163ba95e92d0e1c34b428bd8ad0f1dd47079685a7623f3ab41c1570b5d5a063858e1eacff17ac3008d46acfb1c345c9563f868e0b32ad5c64b2b5558be1fa9230ab6718e43e5963f0d5d13b6ad984ed2bb156ceb3e93ed859e5974ad9863f27da58bab3ec70509da5822b3dc64b209159e632b864b1be159de1189406aceb25041f356738c7e02cc23f851aace30fb41f4832905d559be1b094ccacdb1dbc901c63f27f513b6b2e920309da0b3ab35c54b0d3113b6276864100724fb401295b8a4071c14901562fab720b7cb205203859e58bc3b792032c8f1f14883562f8c7e5022901c2cf2c5e480cb20562facba0b3c31f93ed099258bcb35847f2b720de4b239604acd718fc26496050b4e1dacb23c86f122a3f3cb23519984624662b34c373216d599e32b8deaaccb1da41f356638bde37aab30c6330afe169c54d84552cbf0184242565d9f3e0b3ab2dc57f0c66169ab26c37308260f9ab22c707191157c6031805f0b593f3e32588d31256502c564d1ab039626fa167cac9059e37447e7870d17893f3eb228ac9059e381e6bc870b1ba10b3e167964d1f9e381c56495f09c0f0d4c703564d859e3f3c27585330a7e4e245da42cf859e2b24a5d42cf859e2b247e7964d2cb657c2b26c7c509d614fc9b392bb0ee60fc4aec95d12c5b0ccc3efc7df0f25520621083e6859f1c141678fcf2c7e1f2c56487072c5a35da167c705059d45468a89194a7670dcc1f742cf9f9e2b249d995e71b7e375467a8dc70c96373c5648fcf1b7e1324af78709125224c45e1886111a2220416794812a570cccaff55058e16307a9d9c8f5159354143218fcf27665414b2d93ed2a562b22a82d5051f9e4ecc3e2964d176d59562b68de6ac971f14b2555059f9e4eccb2a965b2cbe4fb4564c4ef00721154b2e872d05d61f14883864315921d7ca82946f0aca46bab2ec7c52cba1eeab2fc7c526ce59763ac9106a35f190c8d7565b9f9e4fb404d8643059e5414a95928cacab3f3c9d987c509d657441a78bb4ab7756ec3c8564f88e611c469655e1acae383a9d9d3b32bc23f3cb279654acb304fc2cd56558f9658fcb168bb6ac9f593caf0563b8c7a1abaaf0d3b31f9e578426496552c7658d4884870d2a922fdab1ac70d17b157867e793b309925954b2284c92cae5784b1a95492b85595e3858d8eacab383c71a8e332a92387ab29c5f508e216629d9cfcf276658fcb299654ac7f14ccb1f56558f9658b45da5653a766593e3e58fcf2c9e1584aaf853f016e4e82b28c063090d593e3e5964d89d6592e1a795d0ac63190c9fd55ef8e261df43d251a586c224248d253b3a7663f3c26496312c9657bcaa487052c09592e38296478e122f5a703d4e505b6381a167c2cf29c94ece7e796472c8a1324aec95df0eea17dc9d987052c931c1c6c65647ac5659161679640ac8704fc45f5641869e5392b1fc56109d558f671a963b8e1a2fe2b1cc70b18a958de71a96358e1636b2b19c5f7196958c6382962f8e122fbab16c63b0d5d58ae38287071b4958a620a9448ac4f193c3d25623892e17bcb11562583ba106c31487630f7d588eb11879491c7238c4885623923223cc37153c984524f22b0ac7052c2958861b087850fb1587e3868b78ac3b42643a4561b87e2468aaf5ccf50e1a2e227e7cfcf2bd65866b0c961b0e1a3742b0dc7092c332f0caa1c7051789231647488c5117a1dfcaa15611a02e0bdc21355438ada193caa155ebabd63f3cb0896139c661c345fb5611abd63f3caf7c7052c1157aeaf7863509ae3f3cb0895eb2c2618d4ae781db28063f5c314876b07d20ca4175802300565584a7781f5026e22fc2f285f71bdd585e14089b7936e43eab0ac709172157aeb0895ef0c6a3f3caf596138f96583aaf5c4d70e0a18d4ae781db28063f5c314876b09c20fa419482eb004600acab094ef2bd607d2b08cfcf2c023f3cafd560f83b657daab0c0ad03ee55840fc56079282581ab06c35912c1582e2b086b4ac131c245f6560787a23e72b02c70917bd580eafd960196f21c3462a55ff845210aaafec5fb21f54a761ad929cabf71c14afcc70916ed57ce3bb8792aa1f151c3888748a03b0a0480bc36107013f5e31b8fd6a0271184a8744e18bca17dc6f54277a026405c8178941013640740ed940303ee039c07284e1225a18a40fc916904ee1d8c0b390510376092caf955f78c5257d63ae879eabe70f1c21055f18e0a1c245e155ef9f9e57b65da8bb7abda1c343858bb6abdb2fac3878da0abd704dc45f4bb58e0e1c143848bb4abd3387c884c70d17c5404e01a803720253f3e8848fceabcf1c1c3828d76a42f17dc45fc8bf242d5796aef95e39c3e57863858d98abbf1c1c3828d94abbb570c71955dbab8a345aaecc7070e0a368aaebc70517fd575638395d38e0a3392ae8c5330a7e1d22ae7c58d03be18a2ae6c7652289572e20b878b0f7d5726612870718a9465e8cb859eab8f35dc3838dd0ab8b1c2c67455c38e1636aaae0ce210bc237daabdc70719c952162399148a7d755ec631534d8e16) (q (ReplayFast.packedGroup 6 0x2fc45e6444baeea2f8cbbc85f7277e5decad9870918aa2aac5578e0f117e04fc5b183f3197a5bd492b43f38ade17dc45f813b02821dec87d8361234a244c48e95ed10c222dc46888810c86405c32a82f704fe112c21584272bfe1f5c119822d07e6072c9068649231d56ce0ed86372dca578c3848c551bea32f43bc90fb06c2244cad995feaef71c2468b53bf8ee21c24bb847c3a06a4efc3e156b787b20db4b5a96cf0ee24894143828f2d6e161c22f85deaef32f0c3848dd0aed7105c3c5976aaeeb2f8cbb9cbed0e1238cab98c36d285e493409b81cb228e0e4a5f8c393026e50ba5f1d10917c65b94aa1977317ee1c342fb9775117e04fcb98856f0e0a2b8c5f896f50d7a46945c0577797020d848d286d52ae95dd63828b78aee71dc438297718f8a2edabb7c8830fe52fde386870517ed5db61478392aed70f34b3a51a58ef64692bb3c70d2e631c145ec56b188161e2cb5883d32ce9495eaf181db2ec52f8eb9895432ed6495cbb3870517c637bc65b82810bca26da92bd75d2e62495abb5c7051c515cc6aa1975d2bda1c34382973116f22fdc5e897630bee1de42b68b810f2a0d84489886112121b5480b5769a03a2f4abb3c4170f165ac41ea9674aecb5cc4af657638f8a5d8620b878b2bc6572c3de81d32ebf1cac34257318f8a441c3af9730aa871c34aa1573183b618dcb9896cf2d6a451c1f683e92ce2250420d802304f25584b68575d8ee21f14badd1072bd95d66302823128d55d5e214923f21f95d563c383610ead5d4e39691652d2603a2b02d6051c3d4426382910891bf032c46f865caceb0dccb3a8f9caea31dfc2ba865724761ea2b5ac0352d695d3e32b8d80a5eb1e1c97a9016ae9b02cc352527b813649eaba5c63703b6136cb9b96aaae93096cb92574786c204fc1c1563d8e0a58f25dbd107176d23ee1b0878711f55d160e581f4ae871784a42536d8c824db295cc64b25715d06824917f202d2d26325864f16915cfe0fa96a301c6085c8b4573d835a176aa4ad4952ce109de31b81db04ee18aab9dc63703b65004316968b2d955ce626d96aaae6f054c05981f8ae6b17d4b99c4710ca9459e8c5916707055cc633d84d70c555cbe29e86848b1f00e42c7572d90d20e8aa5bc64103b652dab95c1db2d815ca6323869aae4f117c2565707804600d4b83572583ea07dcb91c05902cd5c26b848d330bda2c82b90ca25273207dab85d70b1a82179c592571f81aa1a2ab8ec6031a755c6e3bc93b4ae3303942b45717881640d417580e706565c5256ec23115b95c563e48f590d0a1f02b89c5872b795c461b6970f87b24f2ab86c5870ed94ec632587750bee4ec4469892b294a46ac0e583f11e65471e8e38890ae17178c2fe8b4aae1317a43018b3aae0f059cb73518588da152c2fa91850ca95c16b73970380ba07e28aec5750c8e4572b80c4670ca929fe1f68a7f07d15bfe3be8d44adfb04fc1c3569f88165a7ab7dc42122d15be629e84e8abff1e54a66891d026e2204aff81f4a29711b48a556f7923223cc37255e9839657a2a60c13f29815bd60c2969aade717fcb2156f18c8a1efab77c23108555bb63c49698add71dec8da865480370734414801aadd304fc59656e783ea07e408180b8ad235a443838709176152962b794a4adcb19dca0156e1adc25b52b71c5f70bf617fc59256e18bf217f46ae56df9b9a180469e56dd997217d463f56db86c21dec1d056d9adb233ca8fcc77718bd30b66168c1b189e17d46194c2d985a47e43008c0e985b30542fd8c2cadb3180466856d7992a17ec63b56d596ba5b3659685f516895a2e06b968aad9714f4345555b823e254a013c097004e5af2974d6cd25d2556cb6556d3ad560f9ab68c02b04f60b9407456cdada65b44b6656d39b66372c2f78d34ada317942fd8d40ad9f025c0189670ad9b35742f18df0ad9736e42f48d3a998f1dd43bd8777198d5b263008aecad8f08c4ad156c58c0e305261fc5eb182130d661a8c470c8e30fa61ac64f0c9630d2b61c22903f55b06b5183e92d7f085c0fa56bd87d20fac04c96aaad77025c04c83eaad7318142f5860116454dbe06680d704b64dbab5bd6ab00765ad60eb9670ad63578c0eb96b0ad675acc2f986071a815ace59285ef16955ac6af1969b2d5f074c0c556ad81aa1a12b55c37906f600eab54c097012a07e2b53c79518cf1dec3bc8c66ad3f0fac1f480990eca5a7aae6d5cd2d315a96205843ead4707d40fc810304b556c6ad88518ad430c7c175569f8f92102c8b483eb2d3b0cac3de569b86e6105c3c59675079547260a291c9046d5a663e4840b0f7d47f603491fcad2f152c3008698ad2b1814300967f23022caab41c6412d055a4e1278440ad232f643878d8ea33715ac3aa919aad1f195c7fc568d8a8612b2b45c0e3044a45a2b43c1372999597632785eb0925466e8cd85acac9709f490c56078396185aa1ac405286a1e34b035637826e57a611481f4abc70dcc20b83e8abb70dcc20b83e6a2e315bc8b855b390c20bdc80b48c38b86230c46953ed8eea1dec66551a7a34e0e1a276c2cf2cba56cc9f684ed2bba59749f684eb2bd213b4af1964b09da5974af084ed2c6e5974275853f0a6613b426493892bb6192c43795a5122a0fd47e783732d0b32f4b09c70b191957a69f684ed176d4fb6167876f2c8e4fb2a7ec91d21f5) (ReplayFast.packedGroup 6 0x2ac40ed8637280619143e18c55136e0d8417b87952bfe25fc5f88d168f870db43e142cf80361b0c719844b1c6a1dd46e88df50ada193c167837313125cc47074989859e0dcc361801b1ba237d42b6844b1c6a38cc0ed863707d20fc4a16963713fd0b3e00d86c31c66112c71a87751ba22fac5558aaf197a0b3c1f9ce0f276231549fa83f316c65d9468b42cf8d86006c2258e351ba238cc31b973b0eba1dac3e193fb059d25fe3b5863703b618b41b6837b1222246c87f88e90f521a6c1f8822907d645a4b9281f701be5d9a361c6c312fe1d7c4c4497f92fe1dbcb5b86c2931b17acb0f497f8d865824a1a86c32c122fc4225897f0036263400d897f08961b0cb048bf12df52626b188bb48d8725fc00d8b932cf60db41b986c3131226348c096b0931b1c24afd8bc316fe2fbc5eb85f70ade5a524c4c37306da1dac88486410e122ed4b588989131a4fcc0ab8bd12d55442688495f90e122f0c5bf8bef179a2f5c2b69695aa921bb48d2567bacf62e4c4bf801b2d2a26048c096150e122fbc5eb8ae10eea192c3029676ad6358543848b7f17de5ac45705695acf62e4c4bf801b2d2a1c245e18bef17ae17dc2b787752e93192cb9856fb8e122f0c5f793b117ad5a560ed8585257e5d64b3883ed0f1a1dc4a4b567b972625fc00d960913021c245f78bcd17ae4ae43ba85eb2e91587e3028b4cac132e4c4bf801b221258243848bc317de2f345eb856d0eea4ae4b985609803625fc8848b9303b618dc1f483f10e122f0c5f78bcd285658dca16510989c22fe62f58db49727112c3b79647176925fe00d96088d871dacb7d973a803744244bf876b0e0a006c32086c30b52055cb4a8b6b0c0635b2556ccaf2c2e2f62361c97f0e0a006cb0f8bf70d8219041b9875f0d864fec9f687952c7a1c344888bd917262e044c8d0ff2cf51b0e4bf87050ebe5dc2360c64106e60d7c3b581db280218b429e9025026e53343bc877b27da5b94653401ba2be006c2fb9542803725fc1b9915f0e0a112c9f6961f155a1c345ec8bf9132626445e28b810ade192c8d287950d821b0c4898911116e234487f86550b3652948d584750276006a556c97f155a1d7cbbfc63727f55d9eba5902e955b587c4bf837322be1c1422593ed06da0d7c55687951226218445b954307025d9c36b86548037082400d561f92fe0db4b0f577d8452453abbcc70b17615dd63858bbaadf70db4b7d8aacae7f0fc4a5556fb86da46049b7864106e60dec1bc876b1f3e076c31696e50cf25cfcb7d816101be034c01d825b09b6525605c81f6a04b19042d681f90a1640924c0cf9f130219dca4a577397e22602a4ac76f0afe076c4c094952ed71e3495f497f92fe4422bb1c1db07d15d66ab092bea4af195c5644bd188fa16b24bfd15f12fe17ac30285f70e0a1c345e88ae323022f124bfc97f22be1c1492b97632eb15d961258be2aec7192c3ba969fad3e1e52bacd7590c961dd43868b930f2a246c56488e90ade1a6caa1823123022b8abacc64b0eea1c345e897498aea5cc292bc70524ae1dbc386977117f15cf64598836ae632b243ca571b95f25c5e8c08c30adeb15bc564c9131222234487f8ac90c254ed63bc93b522895b4607e87fead3f1f34488891b21fe23a48d5869b07e208a491753b583964ed2b0fc7052c3d24963ba892492ff25fcb4f8bf12ecd5ade32093faa5eb0f44916c7cd245925fe97a969f0f1a25fc3b7857d292a076cbb3497fad3e4bd44bf97672ac35ad40ed8585280618dc1f496710c5a19e433a8413004600ac01c84e92ac251bab4fd69f2ece457c0ed83e907e21c343828bd12d23193cad254e1a9c2244297ad2f50f425a4495f9766ad630fd4bac5691ad222604bb35691a5ea1e844bf82cf2ecd4afe0ed92bf28050b3e0ed863714fe5a2c167862aa5eb495c3b7969f25ea5a42b4fd2570ede2604b48d6912c8e58f297acf9f03b65b9495f514785020d8497a4bf1ad9e076c8a3967107da25045f855b3846205c47f1498183b6260295fc67914fd26061f4876f0afe3e7cb9d87b7292925fe4bf915f24ae4afcaa1497fae1e058c1c9914703962fdc4c086412d9e25fa9dfc5eb2e3525fe4b5870d051e0a1cad9971b12fe4efaad9c5eb0c0a16a44ae90f89303058c1c9914703b61904b67870d13024efe147828721f216a296ec287051e00ea95fc5f70f864ec4bb347c38eea076c1f4914707e20e4c09b87951226244445b90ff0b361f0c8d55257889658f28afcbf72ee52fc60ed83ed04f200e41f484090c6e500c2c286750c5a5b448af84e897c70f6c8e24aad8c6e076c225876b0eca0dcc1bd973b280218b495f86750cf25bec06f80d32e925d2c27492dd004a5b9c05c973d03ed1f0e322856b2801112e5f196052eea2f8c225969f03b6074c3e185f717e2495c5568beb17ae2dfc5bb8be90ade1b148d25257889650d4b584aadad3e074c04b840b0f9257b43849647155a1d643de872b2ea52fc62fb840b0ee20db481a971704d609e41c981370986166ca17856b0ade56f46f147c397c65de2225d77517c65de42fb844b17d61f0c5bb88bf027e2b84bb28bd70ade2fc45bf96f52ec52fc68d286c517d11f0ebb5836d0bee2dfc87d8913116e23445f88bd70ade5cc42cd8bcd026e1e241c78393228e072c8c786450f8619144c496b697e30db40ed96e5228e))))) (q (q (q (ReplayFast.packedGroup 6 0x440a850c04b21414b561b6838ea25f086c09581889f87115401d4ef5a5aa3f0c8978ef4af1f04640bb52d59e3a3c240d08fe69e3b06540cb8f1ca04711b46ae4fd5a09a3d3c84f8fd525aa408ab96ccc5198e21bcb6b891106c25cb2bc6c6ef05a95d9e23084e687870f1c1e1822103155b5eb6b86012ecd2d563d4918d16a92fc60688bf0af17559ca305789ad9618b2bc3c1e303ce0722bc2c54122715e0e3c09414af031704a4457778bae4ba2b2ac36b29ed4a0e94183c0a25b18dc2c681d9225a5be4316512d8c6e4f9c31484e903b244b24c0c9812caa370a95bd017256e50520eac1d50c515dce32081db0afe18a453f90b70d155dc68038f3d213641f44829042aecf31cc63b85f718fd52a63ba94a92329089e0e98415048206041134a95840a1a5454a56b9823208048f656b3ad725acabadc3c72eb304bc3b655378f1a54daba4c14d00750dc65d085f717350dbe1b7837100755c761ba971ca5c70174971573b97522f942fa8bc68e67034c06a8732ae3b0ddc01d57098a6e15a2b70d6e11642181469a56e18bfe17dc59249238a8a248c9604fd380d63f4ab6fc2312db9427683f8f3f213a40244829044adbb152c3504db18c9e379a5a5cdb116955b563238dba95475b84b6a971d1b952a4618d80f926c925165518a910c8e2a124a0c941128929de53b8ad10bee2a8aa74c5750cae467a6dec64129d133166de8cc52dbd5b660c294050bae161c89c51b18f1a46c2b67c0b729ad5ad60aa8394a9db53b43c6969d8ed60f0a6f0d6dd1939344e6f08cdb19f617d46894de1adb217ec2fb8cd49b7b35c46f085f51c5933162fd85f71abd2d563be8cc4969736cc32b8dbc96932d245aa865716954b96972970896a72d643238b52952b03f454a569b90d624aab45c12702521db2b1bc0d501ca096aac4c2492b1158a63218518a7cf18dc31353938e9a18428c2c64b23094cf605581f6a4f71ddc6fe51f98f2621bc8fc5025a7263fe2677d223105d2fae203933c963718f4a7a4b0f81560d441814945963633ea4a0ccef0bca33bc2ff8b0e8ab7006c31e855b0f9e094c9f3455b803618f481283732d9e5ad42ad87cb0ac2441c35c86af0eb20944122973b03c60fb4b3883e912820b940159339128a1d2416383c68ab70dcc00d81db17d645841f6967107d2156c015962899df33bc2f98b0c97d7076c1f696712d160b945f545e7ad3a5a6c2fe85e71a91341eb1b91249637341c2f38b1aa04b006c31e87cb0ac2441c35c86af0ebe0914812927b14fe078cb9dc5172c6f4e8426a9128a4f7006c3e591070ebe409412282510eb215845c9867124f658dc0f19124ae732bc4b98c607181d5c96b9285fb0bfe2b52b92cb9b0c0e2b62b90d7210bf617fc59557219a72181c5a157078bf6181c59d537b805e4dea56dd7070bca17fc56d5707977a17cc56c56fbadf617ec2f28d46adf734e42f78db6ad6333442f78ceead17006cb4582450d6d58de1f496712c6e0fb2b4ecdb9168a17c469d569b965a178c5a856958bb64d542ea56098ed64fcc0ed9608963331ac58c81711a0959ee08f8976ac7b076c316427797ee09da8add15b003524f617a893cac6f00aca24561f81a6034421056098ed652f4b9c862cac0b09f416655ff854e0f1aafcc63d25a1558635786b90ce24f5aaa1c4f323dd53c622984a8a86b157c2b3946ea2b71f2cbad4bf780362f6631e940897a3195c8ad4bb7998e1e42556c3d7238909de38282770ebe006c3e58bb68d8705c48034277abda1b0c5fb87052a8650b413b801b0f961584b1e87750e1a2de45ec93f50ade1e545718ac9049a1914a78427780361f2c81282768d872fdc361942d17a250d43828aad0ade1c34bbb8b78955b2ab4622543597a22fdca16870518622f14b0b8c9a97a32f6c00d87cb2d6a5b3c31e969b0f162a74ae58b93128a2f42a16c01b27bf1f2c31e937ca7630fd4213515b8aea456a5dac47317694dee00f81672d5148ee3e3937aa333198ca015169849a3cda13bc01b0c7a076cb38802307d20fb4194802b2d9e5c1c13b824d2e421ae2884c3590e91409600d87cb03b640940159670a04b18f40ed960f07d20fb48b086650cd251227e0c3f51f821e9a692c77f0cae15d491d87a497e303543464bebad9e006c0ed967122c200ac07484d70cca3f925edc41b03a60fa25e8d3af0d712ed62388d2e93ff11cc4ff4b9388321cb43de4aab8c8a26524ffc4711a4926563e3863d27be1eea4c8c70d16f526263868994930315bc2ba8db892ff1c345ed47c388325a741f345638ac6156c07446c380361b063e3863d0cce583a225c6410b510fce5ad85f31bd5006e00d9605059f006c3618e33059e17dc2f586051ba237d48c08b62859f006c3618e33059e1dbc32083f31c1e112c1b98cbd0ef61e54bb893fb122238d44c88d168897006c36182cf07e6383c320876f1c661b046fa918116c6112c71a87750c961e549fd891b2332345a360c01b0d860b3c1f98e0f1c661de4323857508965cc471a444b8d860b3c3b7977087e7190400d86c31c6615fc0ed8f9f0c5a14f4812816318aa1b04bb98980859f006c3618e330896374471a8775059e0fcc65e83730f86383c2b797488f870dcc3e1956087e7006c3618e33089638d43ba8dd117d62aac55783f3059e006c3618e33089638d43ba8dd117d6) (q (ReplayFast.packedGroup 6 0x3f7c0cb8ad112d116f622881bf12b2286432685bd0f661dcc3ca891b11d21a64363c5472c19193650c85eb0b7516f63e48451270206fc4ac87730eb21d9450c95cd039627742de879f0c82144452d93b514b116f62fb87951226246c45b88d111d2463c34d8a7904523e34b5283db12bd11469c08a19037e2564228864d0b76191c32285bd13ba2a2a2dec7730f1617ac3ca89130b7a17043238fbb0f921914363893e93ab047c50a493f8ec627749e78a5a8d8f22dc2f58763285e480c4ea86c7280224fa4eac759276e2752363c1410ee60d8408f819300ea01bc03283db291e3ce414c808112121f9c36387d0a407048408c859a9f771e2c3e48fbb2406274c32389d4a4071f243b98fbb0eb2480c4ae8a7927ea45f452c52038c8e05c44af4fbb8eb24eda326ca1912b219324eec763280111464ac84511432193608f96b688a3256422885bb823e2842228c78b270228640df87730bd6191c32685bb13ba2a2c1b082672956244443483a508a215b47dd8a6888a30c64460811f0b8e09943ec845126ed16ee50c81bf0bd64e043b985bb0f2a244443488c10b8e480c1b083a50dbb1b748d252038ee617ac3c58795122223042e38497139516ee50c81bf0bd601d403885bb20293eee3e487592b0d2b4636f8492958324941ce94e104cd2716038839d201106fe4e28ac112b25a7c568878b13ca3eec54185e114e61dcc50c807500e606fc8444fbb950617845398071005200744b7816702e204fc7dd41bf8ada01d41ed81bf285e22d446085c7073a102c85641bf80e201bc09b824b037d08d607a8235244201f2560c95915062b0424b8a2a95a32564b4f8a8314e628642f080e101ba1a2c568920300ea01cc84690e32fe224bc4628a2aafe31dcc3d286df1581251650c89450c9e192c53c56b79422193c517569f8eb25ada901cad10c9e2a0a4acd5a70ec62564901969f2fdb18fc2d3569f92b21e2408f8a2f14321d6407080cf0ad2282438789770f9a4e243cf87110c6640943258a14a4071d649019596934718048a791ac92b31e2450c80e101ba5184322868912b227144e389a30bee1d9449283f12ec5256650c97f12fe6518432285b108461dcc038806f2ff25a7c0e389592fee17dc08f8f3d2fda401ab4fd4610c8a1e243b983db12b225c42fb969eaff3518432287730452092cbfbc9592feb17dca0357f394325fc4a3086450ee601c40378029003a064c30281670f2a5df477a57f181c21e2406e94610d121e343b28a19019e01c40378a732fe25fcc4b7813f0bf23bd47e88f372ec55fce038806f04960702bf8c07100de00a400e81672fdf092c1ed81c6afdb03d410082351066487c40c807d000a05dabf5c64b2de95f9e3c4807500e21614bf355418f1a5502bf4c64512495f9e33b85deaa830f34aa0548f80ea01cc83b85c120fd4e0e021948f27055f9607c80fd0355286608f8a18afc71f14a8c5425a84a244a550d3c305c659922f0c5b10a2229cc2f08aa08fb7097c3ed8a5ea1db148487650e186224382bf0c1952fc15a963e496a497271f145c95629816e58a2b1ec6372c793eb63e78fac9dc7089477147e181e21f82975c0ef25d52a363188a8ca0a318dcae7504f82464142450c639209d0cee42b833a88c31184450483b81da20eaabbc06b2aed4b7e0cc92dea3d301a48f4518983fe462297fc06925fd481e36f920702d55f86100978eafbf12f4022807ca8cf066c87684b72266241c00b800528cd5226047948886a301548c9434386a20d0c07457db80a60222bebc28b060d278666497d713c2158463e8c8d2fb61e5c48988b72fbe425c653914b20ca326abefc6310c7232bc9408c9aafbb125c85f57db93c217bc2fd8ca7193618e484b57d980c2120abebc9e10f8e587631e86b8a0b313cc82c46b58ce61ad2914c11124512786be9863d0f8e278c4f0961d0f763c1c9b38331042e03a408886aeac3b1a9c33897d30f8e278c4f097d72c3a1ef2bebc67113c6278439693d6afab095c39557d38c7a4f763ac92d0a7b34f643c9472b8e564f72be8c32528ed103e208840f01d15f3e0c281c4925b24b469c86011b915f367e88f3d032e401abe5c64b231951b6055946caf93017403081f2af8f426c8318fa9255241f2be2c09501361462be1c097013618b2be0ca6b26e2144abdfc187078d0f2e1e282ad079554deb8e9536af7b025c04d80d72582537abddc7630eca04d2013c0970132035c06c934f004d05feb55803b028e075c2c4817eaf73040405c57b784a64712bdac2a704f54f3e32093ce96772cec3038d32af6720943f457b184a64e5a2cfc56f0b3d5ebe3c681850bb55bf62998568adaf2184b7e4de1adae3782bd6c6412d52055c9b752c581a64b12bd5c1fb03ee0494a2a567980c2059a6d8d6791b623822a75c55d29d55ea606780e10ad15e9e01d81d72d7905fe0bf8134ae1b0dcc8d8527b8f1a5c3271dce3b24f55e96991811f0bee2862bc9c7292f261d22bd1c7290df95ac6b5885e50bf6334a546c66315195e860ab8a9aaf3f44e434485deaf3b025c04c83ec9f87026c7e1579b82aa09240fd57998d1224d4830c22507d13e6e0eb814d03f13e4e7c982ef05ea3e6a7c9cf9305e24182a7bd71d29ed5e5e29b868aaf2b113437786df114d53de2c294f6af270c7c19286fcae330344b8c579187e2) (ReplayFast.packedGroup 6 0x4448f8495d81fe154a4acc06724e5217607f83390aa622cc42e49518082046c07a81d12f6601f24a7c52d2a65252e29085b92a65251e086806f044a4a924a2c527089a126a49bc11b03fe0742406c693040a436a3ffc04110191ece22384b10b2e11da3c3c7250df919363198a368b770cccb0240e181c216ea2bcc7c9070b1dbc8be426583363fb2070c26527020d843c38397023e05b40328a1901c20374039807100de1934ad3893912a643f40b889131222246c73d8f091fe2401ca558861116e230441083dd07e254f43e487bf141a19143428a9b0b8a45dc09b85790aee40641c297e5270519362f585ed12dd14461f896f0887303dc03f426582da286406e80cf04ca096c21c85ed153a0f744e482312085099613280dd01c21a140b68a190f9214444cd894f13ca43f448988b72a7a27442f0c76f2b0d14461e8953e84cb05b413285112ab516fe176809e8a230194b4c8a190bda191c06e80cf00e201bc014801d04b63bd40b3851104623e7c4fa451180ea01c47f385c120a509960b6826508732a744a7426582da019450c80dd019e01c42f685112ad2406c0cd905b04b610e421787be82db05b407080dd0d16286403a807300e21784ad387750c9a465448890ff0b76193c918956921c6423480d8fbd13ba0c642df8ad1023208340cb817504ca4c72326c64d2b4d05b60b685e1823e28ba0dfc76b07d105b609b80e101ba1a2c50c807300e200a400e816d02ce064c0df864f2ad21784846901b219206ec82d80f504024ad43278925285629ca0dfc16d026e269c52c8a1901c20374345932d117e2a0a0b6c0e101ba1a2c0328a1900e605b44a281bf134e2a0c3ff89d3126e1ecc4e2907e926f04dc8d58fdb12511ece3ff89d30f66277430283db12b91ffe03980710ffe0fc4aa347ff924a18140ab895c837f05b44a280e101ba1a2c0df80e101ba1a2cab48a19019e01c4288815712de17b480d817103362794930905a8a2301d40389009219216e486041bf8efe28642f58073211a01c480d807521c616fc560956902ae06fc0cd80f50402257c2f5877f124a0c644a341bf943217ac3bf940682db038406e868b1f3d019650c806502da18142fb81bf0ec6144449b87890ffd24de4f8918112a1144650c86050bd614449e7895c8fff2864032816d0c0a17dc3c694610c8a1ffc49b89d12302253a49bc3f52b491ffe53b918112e105b60df80650eca1d8c07080dd02da1ffc7778a832ed61a223ffca190bc217b49e7896e82db06fc50280650ec61e243c58a8302da4f3c2f047158eca1d8c0ed93b9280105b64f28a1901ba033c038816c8a9b149411987fe82db25bc12d83dd2b650196ad3806514320ffc0b686470b7505b60b689d487ff1914a30416d80ca1d8ca09406582da064c50c81bf0ee61d8407080dd00ca1e5448989111236234487f88e907fe16c438a878b0d16252c49b89fd140e57bc492849314021c4418e871b0df6132487a89f509be27b434c869b0a9a080c8ea494b872e1dcc3ca891d110201cc038806f129610a42138229066642741d790831e922414807494b80e601c41f883d50781251e3ca891b11d22444460891311a215d49df90f50d321714047851f23f91c5650c87730f2a246c474811f02da01c4037938113960d84a6681370e2a1a6a36ec0ff0855126608c85790b890ffe1ff80dd037e16ec3c4876501c201d403885d7257e1a221ffc0e101ba1e343c584990d1629e20b6ca19037e1dcc07080dd019e01d4039806f04b605b43d086dd023e0ffc4a5878d13e61a2c4a3494b943205b40df86dd019e037412d807307ba5514821823113fa2b4483e47b393e60fd44e943ff837e1b740b687a1019e037412d80e100e201bc2d8868b07fe0f7480495631e7d0ffe2d880e102da1e8406e868b0f660e5c36e81bf019e096c3b987610eca28644928493063a047c07087a101ba16c4345807500e601bc4a383ff2ee627d24a3c92509260c74118903120aa3c7c92a852f15a23d4236ec16d0f4228640df876301c203744a8892507ea253c3c6896912ba1a2c4ac940112bd05b60df816d09320f7436e8fbf12e21e244ae46dd82da12643b981370dba1e244d3966f13a51b763b98a19037e25b224cc78d0f162a120b6c1bf019e037412d8a190ee6038403a807300e201bc2d886dd0f162b14503868b138e251c4b88231023e3fa481890551e3e49540b68499032e03dc9c191a68dbb296c2d881bf019e037412d8a1901c20f7436e8a070d1625c411890448dbb1dcc50c81bf019e037412d87650dba252c4a78361299a04dc4cec6372e551b761ee8765133a1b743db9762933b01c44ce95b31335296e2d881bf019e037412d8a190ee60384038868512da1e2c1ee86dd133640240b8894a8dbb01d4039807100de4024860907f1e7e41142df819b12d21b744a7496d940e59dc4b841bfad3e06fa1ffd0fd122223042ba93bf0b8a05b41ff49598ee61d843ca849312261c4438988d112da16f687a845189921bea0dfca7d14b603844ac80dd0b7a1a2c22881bf00e201bc014801d02ce3f7c80d8f61032e1ecc4b84a7d94b603844ac80dd0b7a1a2c22883db219129e603a8073211a438c5688a7c94b7256432681be93bb01cc038908d073a406a49fc6f709d11ece03a807300e201bc014801d02ce423480d8f6121c6))) (q (ReplayFast.packedGroup 6 0x78c28c93190e921c44197833125320b3c6f049a783820b2c0e149238ede4ba43ac87990ee21d740b4818512463a1454e8e250baa14d42a18749069e0d6449689a69c4b1d643b792e91d0a1e6432285450a6e44247124e858cfe4d9a54ec76f25d206146f08771185a05a4662972d07e20fd454e8d1292471dbc97481832a8e551412a875f01d2248c195833107cd248e491868714d64ca412a876f25d2551c0c1954501d20d1c0c28de102d21dc4616879d0eb21e643a487bb0ad2331428c97651a26269c1fa972d016e24b2491c2550ede4ba4aa381832a8a03a41a3818502d21d643cc875d0baa19147448e871d1a1d242b4892328921ef47424e8d8ede4ba40c1818502d2551439583311d0b2a74712c76f1c4a3782491c0390eba1dbc97487590baa1914aa381832a8a03a40c28de102d21d6c3cc8e8d08ca248c742832d056a1ef49168e2492471d6c380876f25d206146f081832a8e55143ce87110e561cdc491851703c62f8c1674e8589e20d1c18487990ee21d24742850f036a06cc1818a052c7d3a3607487590ebe1e6426d87c30d113a1e3b792e90306551407483471d0e5d946894e878eba1dbc97487590baa19140c1954501d20c240c28de102d21e642118e250e5619dc3a487bd0ad20ca419684f1256213bc74281b503663af47278ead1d863a8407b84b91fd53a167468e931d0e3a14bca8e8e9d1319143b792e9030a37840b487590ebe1e641148be30f8638963b78d130ee230b41b0955519892d4eab195450eb21d744b680e884ab09543ce87991337159c5a9425581aa034c06780cd2b120952496c7710ede30b4b9d8281092b374c9ac8e20859f1dbc6898fc1198909563b8876f185a04dc04392e92cee37841b082551a2607040b482cf125a3314b0f89a70f020fd413e94151d12266c349972d1c4a38843868494925b0b3c3b78137010e4ba4b3b8de1125a577494fc5fb2b9924b6043813703921dc43b78c2d0f3a24b46e58e210b2e07ec05580ad05825cec24082811d3124b6167835b0bea24b409b879d0f324a7c3a4492d8ede374c39287051bb90b3e0438137038205a43b792e92cee378412a835b0f3a1e64b37969d125a35740fd810701561d2439282cead3b1dc43b78c2d1bc20d846898cc52c3e0fd4744899b0d265cb46ae425584aa2f8ab3bc3d52f9d59be3b796059aae4d6469b492d8ede0d6c04381370f325774088892d0e9157763bd87710ede30b41b087590f3207040b48793122221a41d183f10f7a24b6392870512594ac6aa2875b0eb21d7437e872922724ac407455cd8c02371aadfc24d0d7156ce02b92e0ab0f1dbc97055698e1634baab2c77115f617f460d522f8f3248baab1c7590eba086410a85d89b531c2c6d4555587ea266aa9ec1372a79551e3af979caa8b1d643ae807100ea176aa9ec79d2d5154de3858d22a9c31c2c6fb4c3d987a04fc5a8549f8bfe2d3262ecb69027e31725afc4811ca52d4e12b86b88f67013c3d94b4996922d4c5af548f81560c1aa12c7c9081a4eea98ac2df07d9008e0119314a82703dc93153b9aa6e00ea9dac5452fa14e8e26f8fe4a7071e2434087bea0c3087c83053778b0a5d9a9b1c0f701f603fc78d53378d2a08ea1c4c3ed07120dec0b3532d884a0c3c9515045a08a498a98fc57d2f5d3fe63258ff8a63b1de43239152a56f011c077809f0e1e3c328e4c11904024722952c6412b7d49ce02897b8a4d315f4a0252618bee5baa923d3f90c7201842d3516ba29215b48b5522185ea03c489f52078a0e01645125205824a04a43145203879a4d8a8fec79d03e947c63b1969c9fd714bc7f551d58b725f828bec0ed00fd45de10180fd101145b629a84aaa2271f2420787be90db18fc2d7449590d621f43f1893110da23cc3c286bd07ea1e9c8248429084e1c4c38d871d040a0ccc07d833910a6444c8ff849500d61b9a889c997100e2b2a860c7550b8d42b6aaa90c29ff7088c27584e90cc600dc0c84f2384c614bc9034859906a216277fd565034e066c8034efd9dfa069c0cd8ffa9dfb3c8c77f42659dfa069c1324f23833a3cd277ecf23033a3bf224ac06d092a23aa84ec0330909420e01f809ea0b704740bb50558a7a188ca8d50538a7a546a822d269066d40c622685270939406e01f807ca01f04bc0c84fed804200dc2424fe98402491c0ba4fe7a0ee0e748564fdf911a1ff27edc109042a096a7dfc22322253ef607e931e9f775a8c10a81f49f1b04acb57418d831e0634068802101113d469d4849d1e93004c00c91be9e7f12d499b4f1f88aa5be2777c5310a4a1a62568c06900d60e92562d52905992b0640c87d70aee5e3a54ec3db24592a2e26f93a2950b048c0c64a83827e554253ec6290c5a14f422a8beb2d7929e60c281c694ef03dc902807e94e719042d74a5b84a60f7251bc6bb2349281e28f8552940b018c1494a0182c646724fec7770e261e92231c7670c5218b423196f893eb527c3d449f38a7a139a4f8c76b0eca17624f2c9e515be17dc56c49ed978e2f942fc8ae493cb18142ff8bc091b719740e8882511b52776ae887270df52756272862693a716242ed49d186a627263e68440938f018c7e149c58bca50948ca49a79bc233146898c2d0f024ada4cdc78122da46324b8d5d90df657724b6d3990a6a17524b4c2e705b6006a4afc213012e) (q (ReplayFast.packedGroup 6 0x5b0432184e71efa251444888972412209447088af039e1c8426690d09e4707fc10282031ed23e0c7bb912f2872064c0db85b10ba23b847c08f7b09723c8c904921f2a713c8e1f18f71109a215c7918f6f055a0ac47b68f7304c20b4e17782d29e4750e42e883e31ee23dec89781b71dc23e0425c85b103263c8c7c29037084610b419e8f729e473c8c85a8009272945a68978f6903fe08247b58f77021e45a485e572b82d63deab7fc2cb1ee95bc60db8f74a4bb03fc292855524ba0ce2b71c0ab03f520163e280e90e5620149b356758f161f1420b87bd0e4a59d286cd6e31e9e12dc86c56e3895e12cc7ae4aa395465b86b7096e30c0e180459e56eb8e1630aa56bcad715c21c3c59956cd8e1a5dd256bc70d0e162b5ab5ec5ff0c0a371ab5bd5f311c65a92139c5cb0b9e09ca7f1d0431e26067c7f156afa1f63302b52c6bd0dcd3ede0cf81a5034e3eda33cc67903a9487607a921cad3f1c2c5dc49ed93ca27b20eac63703a95a763e29382acef190c28952f981f24be4503566f840216e40bc563f8a421a5c25a855696632cc476d55dd8a6223aaa51c0ed294557362798a070dde22b445184d0940f13cc5034ffb9ff60c12adfc0f90982155c937807cab0349142a9556580ba561aab1c455090d55568f692ff2a8f005c24d553d87da08741f354af8ed21bd41f654ad869e50a613e8806a82b1a2475980e8a73f0434bed538f8b2e12c459053598efe5bfa99fc70d264f1c2c5cc487f846221fc34d4391a5ba0e42284c5090c36414a94dc16325354ac60e4938f03814a6e32096a8a533007c01882931ff652e2558c70b0e0e2ac2914c56d0bca166a8fac095013252b28d0d4af2f3a006c3b48e4a9ff7007c0188ffaa15b42b48245109812a025c0f94ffb869e0a4a7e0c09b012a145a763c7671c953ace06d97bc9d37026404b933e9d2b218480b4e518d1618c43164e4b813602643804e45905645da690c099012e50a248bc917253642ea619ca6b26e2145a5b6c28b2d692da633b92f0968b1e743cc86b896830cc437e4b3ba49e240259bc4d90df52cc625b8ed4965323bcac087530db12c06217903694b703e407b8eb292df3a6c3a28e948dc31dec8fa90168b271b643a98380868f223c4634247a712006a09ec13d048e54f42cb86e1027e0d1c2fd813f0b26165c4b785fb165125be7638b26868f1dbcb66834692670204335d1a112890d1e5a8896f16ca1e743ad879916ba19ac1a389330d724f5cbc9932692671dbc2b084810e6e3b421a3c9330e2225bc3358fc116da1d6c3ac87990eba4f5c1a387490d4e2da42ea871314d61bec5b5493396ca1e743cc86b90ac21f6e3858b368dc355943b8844f8bf617fc576413d848e1dbc3b8813d15e25cc4619413d8ede04f4227813d048e1dbc5a286011641113e30186051a7504f63b7844f027a091c6e58b3d0c0e5b82227c76f2a8a296209ec2470ede113c09e8b41048e04dc3af81990346069437095291c9e391c7218a5b03c60eb41f446e18f3a1dc4bd881f912660e5c7fd44918e163482227c76f167636e209ec247160254f409b87990ede04f459f870d15b20d3c385866b16621584a1994e50e920cac9eb413d872e04dc3b781990346069409c813d126654a47278e471c860ad416081e3075a19ac7258e491c8a3944035837f011e1f6c22291391caa124422786e11a76096469b49338f3a07e488482cb1c8638fc15a82c1058e24cc7258e491c9a394418c922114bd44267278e6505920b0c15b8ead1d2e49fc7504b01848e04dc3ce876f0ee22c045a281990346069452d95292f6207e47fdc3dd225e39d252dc7711c9e296c7234b01848e1dbc3bb8b010c0e31cc69b83610e1a48645cd827d0e160d3c2458d2096031dbc3bb8b3f16021c341b08ad924320d3c13e870b060e02dc5984fc18f3a4d6c963923b212e0cc4ab192289d97094c3594ec78d7a1ddc3c9825912260dfc47786d89d271c34b924e8f897e13047654e8da4263c32743c88f110925c6079894509ea4e7a491c20d2f1d1f0e07c97de8cdf13d48f7466b8f3a1e64335855f0d5d0b3e39b86b884ab1d6cbd142478f86551412382cf04aa1d7c3cc979d07ce25c4337866b01d24a4419582e705b61d242b095ec8f87091c167875f07d23a1c3af979d0f3a1d643cc824d03b6074c35986b90abe4ebc3e1868c848f248c74382cf048e1e743af8799082650d4adf4923859e091caa38e871245091e3ce8799048e3a2611286b29d0f047caa28a1092470b3c12a81370f32248c74393391d121d2416382c903893a2635389a69d0f0b3c4b8c79d0f323a1a491c971059e1e743cc89231d0f0934359492387e20b3c12a86452b4a3a1c99489229d0f4ce43ad87990a7a4d7ca2483470dfa1d242b08ffa92470b3c12a81930ede3a1c71289230b2e3b247638ebb128a0b2c163882b1ca63abc3f888ce9d0f1e743cc876f09021584adf4e259c4a3b1c75d84b90596394a491cd33124634f2712c4b1097e3af41658e5492e30b3c12a81370f3a1d6c3cc953d2b4e093435986b9267208942af85612892269c37e8ffb12e1248e39592c6859f095409b87590ebe1e643b7875d25d25514aa389230bb2176cbc28a6b0a82114c4d3956301d21f0c1674a9d8ef64f62167c76f25d2558c2a0879d2582092c1a3876f04521e743ac875f0f32) (ReplayFast.packedGroup 6 0x3e0c0c18f531dc1060e7c093951ede20747bf817b0a463e0c1128f7704463d9c1ce82191ed6087ca208a990d2e06749c68fe882f720747bf8a9903fa49b47b5817b1eee088410e82251ece51047c1928f1f0216dc0bb881f1166249a0bdc81d1efe2a640c18f451dc205ec9368f6b272a3dbc03581fd0632032c41a92ab1ece088c7c18695271a609c11e538d884a5fca955d3951ede20747bf8a9902f607f418c92aaa51f06747c0417b903a3dfc54c93951ede023c0608f690436087410f8f671eee3e0cc0e817a9e8b49b47b5881d1efe2a649ca8f6f251e023c001800f1ed2086c10e8f671eee066c7a2938ca51f49b47b5881d1efe2a640c193951ede07f47a9928f1f060c647bb983724ca1fc499ac8b3211549b640e8f7f1532060c9ca8f6f03fa5bfc10982171dc23da47bb808f06324a3a54cc0f93049060ec128183272a3dbc18c829b1eee60dcc1c926c8307060c7bd80e51532477e3438f7895330114c1a491f895e4cd20c1c81d1efe247c7b382151ed6088c7c186951f021adcc1384b50b6a2c940c18d40923f3e0440e8f7f0a424e547b785b915323dacb7f8213042e3b847b48f7701f2247a54cc81d1efe03f454c881f116658fa54cc19d272a3dbcb378a9930650b161628ee0903b60949ca8f6f00d607f440e8f77042e088410e8225306e3dac7b38f6928823e0c07a808f2bba3dec8ef98232266241c7ba85b1058e275c7b98f79061a01148f15823903a3ddc1128f83306e087410b8f6b01ea57747bd91df1ed2023c9ca8f6f00d607f43f692631eda608c06551df8a6214a47c291df1ef9608e9ca8f6f061a60eaaeec81d1eee08747b4808f042e3dac07a82251f0608847b39441306e4e547b781fd0a5a17047528fd322663dcc3f6926314bd207640e9814a3bf116ca90481d903a3d9c10a8f6b01ea086c7b4808f04463e0c9ca8f6f063201ac0fe873712423e14aee8852903b608c9ca8f6f073a0c6440e91df1ed603d477593653079297e15e8f6c903b20748e093951ede0e740fe92b514be03dcc1ecf6d30770af47b95839a39a4992c1bc21704423dac0cd8f66b06b608c9ca8f6f00d607f48f1808f1ed2086c10e98349ea74e547b781fd0446089410c8f671ea63ddac1ad2851eed60ce1ce8f769ea73d4c7b55831a8ca3b82c17c0f7304960b6177982ba1ee3dc254cc1fd044208741128f6728822a647c151df842a084c7b391df1ed149b610b8221043a3dac9368f66b0535ef47bb5827b0466096b7f8ee0b0473e04a3281a7042a3daac10c5c1094149b69368f68b03f498c7b642b185623dd2c0ec5b71f01606e07c8958b03308840c8528b861e0c747b98f85022614e494552b3821e4acac0bc51f08921342c0acf73058e3dd2151c3312a42150c01980e882f70834034839d02f6483490d8841002a0a8a0bdc00f002205ea40dc30906420c8c7b78f7704c60e74151881b2a29604e6b68e290bea3772c08d80b04790eee10082031ece0eec7bb5759825a5d62c07c1131efe147c29085230a4a3df47bd8f831f0a116c2e8968cb01b398428f85210a463df47bd8f8304e61292216c42d206d602e0c9819b301306247b358078b623dac7c081c10d2e17447c18523040a197a169c30b05a553ee2d885c129f554e6a9c8ee0a237148c88d5805834e4992728c2250f721bdc728868c877b43dc73083b7077a117cbc258039eea0ab47b6576baed63db2b78c06f021603a28e5c203061e23aa0c0c18123964ac60da8f74a52b0c341898f73252a3dc20c0c1b3256206047bf52b1830a148428f8f7b094a3df28e5c1850a3a39840e483b5075206047bf85212f9d06060c2817d0302472c08692b0a39706140c0807103260e5c28e8f811cc25bc477081c907620ed41d48f6f2f9e02fc064851d0972149c2978f7d1f0a026c074832b1ee2098c14e91cb24c9600622d910aafff3dd41d88f6ea87f4b6ca1f57fd80e63984931807b1eda00f4134804500764b6c7bc57fb9eea0ec47b352c98446062a887c25f061a148403680ff0a8a14fc7c18f7d0126443c7b58205241a4824bf297faa21f024c290806d2fca443c44b92092382483414e820f04160e5c7b392c91ed154e6bf28f7301fe010c03f87e7111e54e47c285450a7e3e0c7be97fbafa22512bfcc10928be3b84bf280432fed53ee0c88f66928f14b44a38f82a21f11342938945093a443c7c286df056e3dba887c5b12ff2470c7b38215221d470e2dc8f80a21f04240d9818b1f1a063ca7d80211ed20e5c192833106560cbc8878f731eee3dc47b78f7f01fe098c8e157f98a8a5f447c157f781f201fabf9cf73058b0b147ba57f181fe155abf2c4b51f015f7e1d88f74afa316d47c057cfae4e3deabdec3ab1ee920e60488838af733dc4bd7c3e31ed15e8ebba9772af2b1b7c297920910821274bc9c01902d55dd607f831b096e3faa4a3c5270a423df47bf809b128d5dce770976b857e3dd2942cf6728ca4a12b98c7211ee95cb61568f74aa733dcc18880ff096e3faca1ccf6f272b0ad47ba5169844206dc0c480211f0212d425c8f7f221e3b820dbcf75036e43467708f2389723e02470c7b9295e224a390c1fd1e463dac96681b5006e045c096812b22d2063c7b48f730b62082c1048f831eee450c2178f371ef63e0481b80d50212517cb0f84b51f0a3b843d0866d0cee)))) (q (q (ReplayFast.packedGroup 6 0xb147c185c1005e00a4074982f040e03040478069122e202443b8801104a045c01b80c30f421984306860f1efa1bdc27740c38e661bdc06142c5805e00a40748037004200d4a8f88e12d5654ec16283ec922f0be47b393951ede206c1ce8f771ee60c8418f8f85039642ec7bd8037004200a4017817b0a3a14b429380e91f063df4a8f86f710735aac1f6481b9ee60c849ca8f6f21763dec17c8f67005200bc0bd881b1eee20e428e8521128e03a4a2f8ee1120a3daa41ccf73305e45a240dc321305e4e547b7916921763dec17c8f67005200bc0bd851d0a4203a47bf810d28be3b847758f6a864360bc18f8f85272a3dbc17c81cb2f763d9c10390bb1ef6030408b803702f6039c198832b1eee3dc41ce832122d2074429685270c1a3e0c7be84ef0e62274c346431fa72a3dbc17c8f67040e42ec7bd80c10dbe14bc48b831f1ee660bc8ef839d10723dda18fc91721763dec9ca8f6f0dbe0be47b3831f1ee2470c40d4917a1763dec9ca8f6f0dbe0be47b38117005200bc0bd8d5101d62a640748f7f0a6e14cc7c189171ef9354685d8f7b0a5e4e547b786df05f23d9c103808f00d2030491c8809238220ac8ef91eb1ee635440b58ee10032001c251817123c547ae17c8f67272a3dbc7ba90bb1ef614bc10380c1011e01a491c91c10dbe0ae4a988f6ca3bf42ec7bd852f05f23d9c10380c1011e4e547b786df23d545a685d8f7b05f23d9c0478207022e03048e1921a90730c8c1948f731ee260bc41c50bb806e42ec89c5157808a2a6497c85531efa13c4a844177b07205da8a1c3e31ee142ee17c8f670182045c28e85410a7614d47c18f7d1efe083c0498a9921761c848f650bb85f23d9c2a0981d1f053d46c17926490ab215403f4e5188722156003829c8e435bfcc18458985623dba24ec5410a763e0c3078f7c87df0aac25683970b625452190c8271082098c189c39d05390be617c83131f0a0cac198812b025a0fba189c49d107e0be41898f7306423dbc18f8f7104c61c84b95449d82563da417c83131ee60c7c7b883211ede098c2c480e70182045c01b9211104a0b640e886e90dde18342778f7c862712747b796ff1dc2019c0958f6905f20cb47bb83271ee260bc08b831322ad1276c17858905f2039c0958f69011e00dc24e8f830a6221547708d5122723dea6a8d82f0dbe4a4cbb548558b1201ac0958f69011e03049069209247247040bd87211ef61b7c0b591eb0032001c1cb84a323c616c40c9818e8e430be407384a68de7256402291de893b0c4cc1798250b1201ac0958f69011e030490682f901ce00dc24e8f7b1e465e522c4c2f901ce034c0958f69018200dc014802f0176082c1048f831eee4ce4b7f832d1f0a3b847b7849d1ef63c8c7f5449d8ba212b217cc49d05f2129c7bd42f98de63e14017802902f6127407480eb0b123ddc17c8f6f02563da406086df0a5e21547b581ff0e41215607596ff28be5f947f58ee08de704ac097812d1cc2354437994af0ed91bce379849d02f604ac09685891eee35447288f7d005e00a407480eb1ed2030408b83bf07da108421191651ee60cf442a882521763e0c2e982c49ca31bdc1f64d518de612742c488931eed1c8604791eb1ea20e5c8b446f3805e00a40bd849d01d203ac2c48f7705f23dbc035812b1ed2023c097812d0182045c01b8e610f6a1ee43b68f8304161bcc7be8529019620a485d46f38de63942317c3ad1ee9127624e82f91ede04ac7b4812f15321bd47bf8f850a6a14dc2998f7b1f0618bc7be86df0c1e5bfc7708f810972354224ec51d0b123ddc060849d1eea0eb4390449d8a3a0be47b7806b02563da404780c1019648e49068829238248248a18f8524da14ec2998f7b1efe1b7cbc9851d2fca1272936c12b1ed2023c060851d05f23dbc03580cb1052450c7c2920d241203542c48f77022e00847be90bb1f06150429b8f7b1efe1b7c226927d093a3b848b4817d0111450e08b85450a7e030c7c14e5189de13a431a86288deb00a4017817b01d62a6407485391efd162609583f1025a0fa2189c12d025600dc29885250a5e3e0c7bf8f7b2286442a17cd7df006a0aaa060c309006a030415580c105623dcc1879828818742ec7be40c1861200a4017803502f63dbc18683131ee63dc406080c3251a0baa061cf6f06263dc418c8f7707c600dc017802900425aac060831b1f0a00d40bd8e610dea030c7c182c50b1254ec2e98134858b1ee4728858d0d19030e7b783131ee20c6c7c286f71efa1ba418c8f7707c63da41868f73005e030401490991ed649b47bf80c9018a045c01b86950c1e42ec41688a910ee134c32e844d0b625a347bd40c19ede0c6c7c2853f1efa150c7bd844d0a8a3e0c01483131ee20c347b983191eee032406180c1022e00dc010802f2d560f8c7b4860f2176209c41688a909a61ba417c8f6d04be1f5c02182c4a4db0c6c7c2817b0a724a52929c0c504221c841d68f76a23722ccbf84fe9a4de5fc27a9c6910a4656fa485c205223521c6292852f0a563dfc7bd8f7d0136242a200c7a11ed608041cb80eb019a3dcc0bd8077033604547ba83ab1eee4a2c212840110e2487c156981e9e8b066c100800524a5249e292831d2419207e07a81a700f9207618b978c83fb4bfc24d417bb04a05ec40e8f7f030713047c0417b903a3dfc54c817b0a46) (q (ReplayFast.packedGroup 6 0x521c429833d0846039c1318f7102f616c42a18f7711fe1e84210839707c60a747b48015093a074247fc5b1302a4e547b7830d305e5bfc7708067063e0c9c7bd853b1efa024c40488770de63dfc2a088ff1f05150ec0a93951ede0c34c1796ff1dc2019c18f83271ef614ec7be8093101221dc2a08f830de63dfc2a18f850f4623fe86b8f8084c71bcc7bf831f064e3decc0a93951ede0c34b7f8ee1305e019c048826329224834427921f112e3de42298a6b2a423df47c286ef05b1225e02284bd2fed1bce39b83271ef614d403a96ff1dc260549ca8f6f305e05ec37988ff28923dc488a8f79008a225c452921f108201ec0b791bc912f0c9c7bd8535227211148b688971efa3e140bd80750de623fca248f710dde0c7c73084d109e24c644828f83040a44647b549058ba21a9c7e646f3b02a4e547b7830d305e225c7be80932dfe3b8418f83271ef614d437984011f0123fe7bb820d04223d9c9948f8291c303040bd819303120ea47ba4897864e10e65358f7a863f0c9c7bd831f1f0a14ac30e431f912e3e0cc0a93951ede0c34c1796ff1dc210e42518f77064e3dec03a831f2671225ec0a93951ede0c34c1796ff1dc210e42518f77064e3dec03a817b0a4614c42948f7f1f0a3df419891f288730c9c7bd80c102f6225c21c818a912f0c9c7bd80c102f606040c884398ba23e0c291853108723dfa0b7c397018205ec0c9816f3011215636f8438864f5bfc7708f23064e3dfcc0a93951ede0c34b7f8ee1305e3fac21cc7371f090c9e2469815272a3dbc18696ff1dc260bc0bd9775064e12dc2908f8508723dc404c832b01d201c47b388971272019c475920d12b2200c3f38841000e49940b8829c88734e547b796ff1dc2605418684b72eea3e14246832704c610e47bb833110aa225c7b3935f012e3da41058f830f72224c41c86e9109a0b6244bce61040e08047b48f6b0e6a294a42ad3951ede098c04885212dfe3b8425b9815061a60bc03380c102f623ac90688030fce21042d89265053a064c0b8885488734e547b7826301221484b7f8ee1096e6054186982f00ce03040bd843911d6483440187e7108216c4932829d03260e7442ac18b1ecd10e629096ff1dc212dcc0a93951ede0c34c1780c102f608347b38855053a211c8ee87e7087249940048193031616c49bc4855841a3d9cc0a93951ede0c34c1783972e61206e7ba9253041e3d9a1f7c4b72fed0eeec058f6a87570c44906432f8a4208040ce84b50b720cbc0099554865f067425a82010b7207f2196c521095e4bca193cf7b1ede0cb47b683271f0a5dd4c12432d861a01b454c851d018205ecbd18f850a7e15147be8f8301261134bf2832d247223ac90691c10fce482424d94fb072e2154bb9432d818205ec1078f672dfe5f447708945112e20ac8e087f124ca21540c9881a864f0ccc887953884e70ac47c084c10a8201cc033817b1cc23dcc1dd84ad0ba209cc7b394651ea21f9c90f8815064e0fbc7b48097075603a2193ca99065a0c9c1978f771ee23e141068091124d0eee2298f79008a116c7be8f8109824be21d8c8e107760e5c7b9982f01825ef47bb842511fe3dd41d883b3074e3d9cbfe8f45293523fe04b93b291c3066cbfd43ab91c203040bd8f731eea0be40c994650762062217cc2ad1eda1fbc42d87e7244603041d58f77120a3d9c1d888ff05f2080c7b549058fce488c1d58f77055a3db43f7885b102a0354730820d05f20e5c1d983a702f216c42dc97ce85f303ac06982f9055643dcc068f7128be3c3c7b543ab81a60ab47b683ab055643dc12e82d31ee12386c01889b808603ac03f4839861a60bc060817b243e21049328e510326519440dc39703111bd6c1785568cc33de402284c125f218765358f7c89473d9c1069284880312e425f8f7b222a3de217cc06721ee226c7b88f6d01220c5402191e283830814a4340c99ed63b840cd80bf018e03240e0807305f23dbc7b98f7508023ddc2168397239d100605f80c700e60c8695a8f6e83830c7c0bd81c1064a4a9a18fc0c10062007c019809b1efa149ca918f7a85f3066c05f80c7018205ec03980751ede3dec4828eeb0a4e047c1cb8f771efa499481b87b90fda108c18f883528823da4c08868f094507067b58ee11ee60be428e817b01d20c847b7861d0cc210049d78169038119867bb84251dc2066c05f80c92e5a3db4c169044838314740bd81c10d1118767b58ee105f205a430e8f0b03833e040e08a9b154518760bd93ae86430be40bd89051dd63dd41cb8f77206e10c419094411ed24ebc251c7b9018e14743458f0b0b6218349848906864305ec73093af1e1618743cf431faf6224d217cc32f06623dbc7758f76858b0cb415540c18182075c7b440c3a7523d2425140c181860c7c7c293951ede0be47b38207011e42ec7bd80c1022e00a4017817b064a1bd416280e92de2043c0898ee11ed63dfc0cd85211eea5e048f48f83072e0e742168f76858b0c7c7c282f91ece081c04790bb1ef601a4060851d0a7e151429c88091efa3e0c7bf882b0589030e18f8f8505f23d9c103808f21763dec03480c11ee660bc48b88091056030c29f85450a723df47c18f7f058b11342e097e50935030e0e58037004200a4017883921763dec17c8f671cc205ec0e597bb063e3e147b9832110364e547b7839d1eee) (ReplayFast.packedGroup 6 0x5bfc77080430022098c075946500f5001e00896ff1dc2519413180eb036e3dcc06084230fd6098c07596ff1dc201ec0e08003000d03060db8f73001e00447b382632dfe3b840c08007040e083c1008f691f063daca2f81c10fce1fc48ee88b301823decbba8f85206e0e5c8de91428183098c0088f6704023daca2f820f1f06081c7b480d5019e0334b7f8ee1018239849cd818304e2455c7bc427180c6114c01d912b0b9e4c0a0c1c26300223d9c1008f6b28be5bfc0c18ee08383098c0088f6704023daca2f80eb2dfe3b840c19264800f06dc7b980111ece098c07580d52dfe3b8403388eb241a478c7e987e71082001c2d89265053e125c2558f7a836f003c06181818122023cbdc40c380223d9c131810f1ed608040898f7f01d65bfc770806711d61f9c061400f80223d9c13180eb2dfe3b847bb820d001e3dcc0878f6b03360704190400f84c603acb7f8ee100ce00447b38f77041a06049068841103223ac41787e7001e03540db8f7903823dbc1ce92b51ca20c4c1588079002a0fbca838f7b0b624c0a0e0c00f2dfe3b840e080431eda09a6134826301a60aaa0e0c00f00223d9c7bb820d2dfe3b84033826301d6060447587e7036e3de4060817b23c6602c7b58f75055a07047b641b7adfe3b84022826301d65bfc77080c102f6225c03d945f077506060088f7704c603acb7f8ee10302128c7b74181801e0244c15400f9eee06047b781b705723de406080911ee209c40498f7d04c6033c4e38f6d001e0e5c0088f67041a03acb7f8ee128ca0be20e0c26301aa070217cc175239a498a15cc1b7001e000c1cb80111ece083413180eb2dfe3b8415c8f730226043c7bf8f6b097a066ca4d807c857306dc0498f7d01223dc4007839700223d9c10682632dfe3b8415c945f1ed6109492442b9872e00447b3826301d60354b7f8ee11cc212f415c881502ea064c7ba83a707660be43f787f110b622ccbf8833d0aa60ce4347842309e20bb47e5899d0df25d9c3b642f9adfe225c77042b9adfe3b843f38896836f00447b3820d04c603acb7f8ee100ce23ac3f3882f056206dc44b8f78856300447b3820d04c65bfc7708f7f28be044c7b58f73084a48720dbc0111ece0834b7f8ee100ce098c07588eb0fce035406780cd018239842a382b1022a3dd41d383b3036e3db40e0d7f90d0e3dea0dbc269287d06060088f671eee083413180eb2dfe3b8495a80198e42004613196ff1dc200640878f6b0022069c7c0401180320c7c7b7801106360702008c31f1ede06dc8ee82f9072e46f47b88263003206043c683a9021e3dac07596ff1dc2019c9b2829d1eda004415c88eb1f3a07fcbd743a984c6603c00c43278d2a197a18fd7df05f300642c4817b018206240db88d904c600640878f6b02263dfc0c085b101d6034cb7f8ee105f23dec2e88f8103923e0c10290d70f420f6c15c842101063db47bb83f707ea4d9217cc1b7111e098c00c81131efe06042d896ff1dc212dc85a81c18e723e120dbc7e704c600640878f6b02263dfc07596ff1dc2030e7c084c1300900660c096ff1dc23dcc00c8f7b0ba23e047c180c30fce22ac0db8f7f0a46130434886f4836f098c07596ff1dc204447b581a708024992061cf812dfe3b840db84c101863dfa0dbc18100323dec2e88f831f025bfc7708f7305f23dbc13180eb107222bc0618f7f0a461a442ab40c3830200647bd85d11f063dcc17c8f6f061a5bfc770826301d6019c0888f6b0382187200ccf7305f23dbc18681810b62030c3f3888f23ba06dc18f8855053e006424f431f830216c406187e7111e06dc7b982f91ede0c34b7f826323ba03047bf81150a42126c00c829d072e4b347ba41b7adfe4342061d6ff1dc2098c07580c102f6030c0c48193036e4992061d6ff1dc23dcc17c8f6f030216c413180eb019e03340608e61072e1e340618f830b9a3e0425c889b00fe49947b6804511c244aca1f8f7881870c34b7f8ee104c614b406182051ed6517cbf283ef1ca200249bc88468187098c07596ff1dc2019c06188551efe12dc18f42f9818205ec17c97df03110c7e401800307dd0be60c98f7304c603acb7f8ee11eea0ab47c08f6d05f2498a0c0c0c102f60644bff8327063e3dec060817b0316098cb7f818110aa092408a4181864e3dcc18696ff1dc20c7c7bd80c102f606440c5818104c603ac0db87d2864f03040bd8191064e18bc7bb432784c603040bd81910316064c1cb80eb2dfe3b841938f6f06324d9452f4327818205ecbef8190863f03040bd81910316098c06a96ff1cc20c7ca2f8326863f03040bd81910316098c06a96ff1cc20c7c7b9810f064f07241da83a92e4d0c7eb7f8547018205ec0c5826306664ac408a4263b02a60bc1938f7b063e098c24e854110363e0a24ec6f31efe0c9c7bd96ff1dc23e04343866084c71bcc7bf831f064e3dec03a9815272a3dbc18696ff1dc260bc060817b04c63dc404c849d1ef2011425e889712b21f9c3f780930022477446c885b1efa129414e853b072e51240748f7706560e747c28f751ece43840c492cd07ea601a24ec31f064e3decc0a93951ede0c34b7f8ee1305e019c229849d241a0c9c7bd80931efa14ec343449d864e3dec89c8841064e3dec25496ff1dc2019cc0a982f063e4e547b7830d064e3dec29d8f7d0126200441285411f06))) (q (q (ReplayFast.packedGroup 6 0x451249cc3d1127127061ab824f088524e63e4893890cb0f9443296aa89331f3471a8c4d093219144e08c3b0c8e31145bcc6372c1d270624c86451c6a31344e08c631387192ca018c44938327044e18c272c01126672896011386270424c8c3b184e31846318e35189a1dd45bc83f113a25df43c84c278f123a146138f2308162742791c7891d0a1f3421782432ea63d62613c3530f9a10f4834824f081d12663e684231c6a31346308385093230c25bcc92518c51b1e8a782668cf719ec9b345c58c96556224cc56d0ef217dc3ca97f51226244448d88b7118223a491491490b8a126434c804f040206540a180fd101e49aa1e5c6451c6a0f2c2d8868316f22be460c8c611c6a31342f685b118c643f4b48891b118a30c42bf86c70bc31f342f04b7987963064249ce35189a31842f58267123623a46318c55118a30c40ab84928d8f302c19093ea892738d4626966b184e1a6c114870d16f10f2e61d8c611832316c71a8c4d18c618048d68493124a246c38883f111d259ac613915113461b1c60593eb04621e3457c8373003606141e582b89e1718ec9684eff8ade52fc30981372e893b2e31e8eca96f350cc5bc4eed8bf64a02730c53902f11b0e2f986c29c6b398471a95829dd71f2cb1d4ee18f9618ecb054e359c6a1584730d639184d394660c8c610bde181c2fd971b187538d63e58e350e920d3cb004e358c7a1c4463086451c6a30ec336902518c538d63e589c313821ae410c871118c2191471a8c310bca124c63182510e5538d63888c610c8a39442498e3518c5394663085ef183138d631c876f25a11b8e35e86e287570eac86f4e2d8f9a4eea162c2c521ee0f9a702c52f0dbe496a6d9c7052cf934ce102820312492c8e59185ef2e0d2c8e59185f30bfe34ca591cb210bca2c8a59ed2e52e1634d459e85f11b653796174827a9aa340a47f7819b1e492f9e3828ba6927324e43df4bcba30e0e825a2c04b08ee3f7c050474b8d761d2ca6586fc9603098c3b38a8a835701a403381aa94bf18048ca49c9a2ca2722529d2cb0e010b3e11287b914a607dc16781db244d0b3e5298a5f0f9e0b3a52fc2250f72294c0fb8545206e076c0eb81fb0d1a1e3452f801d00e201d4ab58b012a82059a580ca530f7208940fb81db0a8a1a3452f90370f1a01c41b9807307aa0f1a561c19b033a3b9254cc52128cd2a0e100823694bf0cc41128a5303ee076c785809711da4ebc5a24a538c6e18f478549d383463ef24a8c1a3261919460d089508a9318042a4865122a1266e207969d0e55251e3bb921892731f2421f843d276a1ef2060c52b01812326030959d090d231e030932a817f182446388c9111e20cc24d80c7017e08da1a3c52d0d2616d424d83470c111ffe08d87fe924f14a4a2c491787de1484abf490783ee01640fa490580be016c0fc48ff80ce0c348f148e1854e46c244dc12927a50e461ec863902ba16a43b585810b060e42449d27711260f9a438c70b0e0e38d242ac72510731e243e287bc90371c3c3858bd69007192ca4986128fd71c04182853f2a391f4e6d88e2c8cd319a40ea47ab89be4d42390c6cf04c51bd617183048de71f2c88246a38f962b0a330c70b0e0a363a218c15f0861197e146959a8c5f057c007461d8e4a1ef22c4d01722fe1e9a2a9c7292665150e1b78392894711fc351449f8f36146a24ecde30e1a2f2a21cc28b240510c6148800e885b14cc28384ea8803026c29e9474877b37943278e048777087cb9743b3af9a0ecc7dc81a51e010ece0cf81991dd90ec63e793e0875f0c4495143aba1b212f47ab43a98f8e4da44cd80e8874f3bfc7f1433d8c6a4df2190c37305550c7e2ba925685f3203c0a242d38bca5212155d401055658f215cc0b72b350ac61b08a83122643f2155d0612d9509ce3868be684e30b8c3804269875e10c43d5842084c7137c38041c1807643e40dbc47d0b55060e32080b308fe14620c0c0652f1505ee291821111d505e6198947882df03ec1d540c98f3607ea061c0fd26c1030622494528033025405997a68023142ca4c4007a8723dd4003830d058e3dca003c01104c603acb7f8ee1000e032400c945f0a4614940618f831f0a3dbc2518f7516023dda00cc0072dfe05bc131811500323df40608438803300447b396ff0a5614a400c416f8192001c06380111ece098c07580d32dfe3b840bd8113021e21c47bf8f6b1f0a148c061819b1f063dbc7ba842d256a3dda064c007072e03247b780c700223d9c13180eb2dfe3b84a3291ce81930e5c0608f7b018e00447b3826301d65bfc770972d1eda030c7bf945f02263dac0cd926323f60ec43f3885b102a05e42d880c928e23e12064c26301863dfc0898f7328be3dac0608f7b0a6224847c183bd1eed030e0608f7b2dfe3b8429182731f0503060088f6704c65bfc290852f0a5a3dfca2f80199f0a03247c1400f86da0e4a003c019018207043f3922300223d9c1038f69001e001c7b7818101863dcc1f18f713006098416940c1801e001c7b7818100223d9c13180eb2dfe3b8403391e3000a010c8f48f6d072e09a2003d6ff1dc2001c7b6825f04c603ac00780c10fce477414e816f244606dc7b982d31ee20a7c0088f6703020f8cabb82071ed105be0038f6d04be03043f391dd053a003c13180eb2dfe3b84033816f030223aa060c0071eda) (ReplayFast.packedGroup 6 0x54421ccc11f1422569c03a807300e229147f390011fde401c1cc85b304b2288a7f3ca4500ea01cc7f3839d1fff16e483e4a4580e229147fe85b92161108608f89cb2b4e27a4ac58a2f07ea518432295a481bf569c08f89cb01be03740398071005a00742c8848720ea3ffc1ce90ab084242e4bd2927b14b340342fd85ef14b1403650885e51419291603a807300e24032518ca4514622832806cfe720194a06039970ca4fb1af4b7b527b8cda5182936c6df202949aeaca8767282149a6127933ca4cb1dac8ee926385d20fb292ec0612e05496e1718abf07d61d7c3b48373044a1e7c3d793c295670f943b6498993122aca92bc64f280d494e0378071038949266b087091745491e3b7968b0b46240a91fc41f2d39266e4cd840f1071488620b861ca2ff13d44804c41812e4e2a61acc3522fe310290ec7990885486e708864b1c4107f6aaa801303f9482e30f853d2ecd480e7108df71ba650ac71b44a18a5e128219dc525067532ae3bc8caaa3f7147c27a8551248a028a8fbc6390b5d47ae87c85aca3d349ec9dc51e380da14bc90551cfa39e1a1223dc597009e11ea8eec58d23b9477e126863d03e947762c5803aa39f1a343e387bca39b11544e151c38a4a155a783c6b904321aba730c7c71e0e1acc73086aea37f09c429f93c284af0ccca144087810e095c08a51bd8ace1d228d0c9372f66443a8c9c6cf05c21bf20bbc19f02ed29ee1718302927f14fc49f4313841a0e7453d83129f8b02647e25187811e4b628bfcc510cae30da8bed6671c4545a632586471a95448e3b79340a20343ec88087a69f9b3f3489151578bf617dc5d05151828e07ca244c0570911453e2c285d89d8f3b1cbe151458a4a53e28a1d6ab14fd1c0e06d84e30c5618b499c87670e0544b63b386faa21f010407a81a100f543f6048830b241917b62d896b31aba17b4596416ba196418c86390bf02d641f2870c76b0b02160c96e93d0a1bf5acc5a88d490c0637c286cc0b72b61435e86b8da30e1e2fb286bc70d2d3d434e17086cf2f6943462f485750c8e4b9a13dc6cf04f543163be864b0f5142ee3858d9097972f2c21450b58d7a11c4a6d4f839f06244a84ec18507aa506a841c7e123ee20f22d3c4532f09052e2be896b263e052c22985a6a0d31d3caa8505b8bee52fa822d71d00761b3c85b501b8e0e30927f1c01f21391446472887b046214448c544c38986594a288c5110d353f7ead686129dcf06747734fdb885248fc4374fcdaf0a1d027e5c70507953ee62ee97670bb53e1603192e090b30a14146803a866f03ec19b885904792a9e2be8aa69f0722dca5f487d885221ec43e8861122a4fc27c0c7772d6d3dfe24a870530253df63828d389ef71c146d64f79a94e344218ac319062a41b27bbc0652ad92da63928b689eeb04b4c0c45c38aea195c2e14e178e0a328a536ca6d1c2d32ae3bd87751955056e6d88e1a8297052c0ad803a908f07fc4234e6182223982462c5e3118919460ff865086270c641894f738a5a6082197c0fd065d3dc60ce966e9edf03f4b1f4f6d8efe589a7b5c7772d493da610c935c92bb14944ae4c5b806a316a7b3d29b2f593d5629395909ea313ccc0b4ecb8f9e3b2a48fc521123d18763e2861c9e9b531c8d04b6d87b22db27a5c3d128493d1e076901a9e4700fc8be4f1d83663f6a4a7c5b5129d009e01980269d0b18cc9f44e3b8f123a1271ac57d248d0cee07d833a88c31e34230435180de0d42702c11925bd353629e979896ab46ac5aa4d3f86ee5d6a631c09b2e9531863bc96228e4701a439142598eee096262dc02122592f463bf8bd098ab18fcb044c4dadca4afa622c6412b71020e0d380829877066478e4027803e009a618c7712ca92c8e3ba8e3a8bcf2c8c2f34c198c865cda33ec67d2c49300669f8d550c9e35321ddc6230775240e02f9192908f03bc11b432d840e416a116c2f1210505ae0b5822d1f5105ae12f816b23ba1f9c18d804907de3cf491082c9213508b612f816b108e20ac36f832d217208b460590c4845b097c0b5884710561b7c19690b900ba30644208857116620fc18d852f00da113493e89031e7a426c080952901fe438492e8c01237e08b48214c198dbe250a605c05d08aa142c2424c01a26e06cc7e89007009a04643ea49038dbe54c4423882b12060b2479e4af981e255e24e1c6232251268e19586f7277923c618d8e0491771d8c7a343ab8756436425c84b509623d321d5c3ab117612fc25d8f549177434c2608f4a87570eac86a449988a61212249cb630e1a2b8a1e5ce35189a318424983cb187617ac3bc94070c8a1e4448d88e92e5231142768fe48797124c6308e35189a126460583cb07e23064300950287970f2c63187890f8a124c6308e35189a1efc62d8645134630621e5ce35189a1e841e588f1138622ea478cc610796124c24c8c0b1c6a31342fb860518622be49348c0127d62a7245dcc61092638d4626914f2329124e60c8e35189a124c6188c551e463184b00934d08e208a4a1980b7026e0d3ca3d8307117622f413e88f1123654bc36c449389263d263e28384892738d46268499181608c457c91811876306471a8c4d18c6193c24c8c0b0462124c57c4f458d3218442a384c92ced3c8e24c8c0b1c6a31341188af918c217ac2fb9717187539462b69240984f1dac3b196990c42)) (q (ReplayFast.packedGroup 6 0x4d42518c01d29621c943e287590eb60d3c30e87bb0f0e27743a48225065249e2517c0b72c5207e4264960694571f143b88725069e1d2479397d694534924511c70d17cd28762b087c50e4a557a50cc01d299218ec2b087c52b063c1c35c923b0ce24a342f397d50e9128562b087c5016e5b3c1a795d1293a4e82508c7c51ec528361f893ba927300742068938941302dc18249e9803a1f149b493af2b25275608281f683034d440c0878693971c14696499f8e0e35824c4c12d2449163e01a858e92ef1d8cbb3920b26a5254ea2293cc913b007454581df2822137c1f18a530dfe4ce42b280a91e611f96171966504e11a7e2a292c08b7718dc2dd4631826e003a2ddc01d03b616eca00815f24c917b669d8bb51ac5177e00e91dd13aa00ea2ddc00f06da076c9d18905157e5b9a1ccc6310e4a4f741cc44438eda108600e92ca8733199ca1e43558862033a158c3bb0df5060636689f282db17b486f411f881a1f92070c7c70d6503760eb9150819f00747eb940105be477203ac47d2fd901ce00e815f2e9101c600e80b709160d141aa8643286607e4620855d2d9e136429e800f09d901be091818a80cb5d640c5402d888e11da00ec0cf06b2033c038806f2fde569c067802d003a01cc0c0876f0c8253d40324073819e22742dd80e12f521f24aa29106805b007401680cf07ae1f3c2218771223100b600e802d00cb033cb3697a8805b033c1eb8399003a262450c80cf0a8e2ab41148065005a1a82032c6010bee2832016c8e7122a239445b91ad0f22288c5528a690e9a594a014c6df21950076014801d0c72033c3e7916e803b00a40678a19003a047cad383db07a20f5caad89cb01c24e04302877b0afa0d84b43811f019e0f444e583db2ab618141eb93810b5600b4acb848b143a585cb3d402d819e0f6caad8605023e0f444e583d7270200ae13e89b6803b00a403a807300e201bc06e816d0afa0ac403285df059a033c016801d005619042d58a05090a0e1405b96cf0f9224d40fc42b18732047c34f416d81ba00a403a807100de00b400e925301c20ecc1c789530ed60eac2d4863f09090376ad3802902da047c2108137143201cc0378953059a181413e80dd139643ec489886129164e041cc869e82db286401480cf00e601bc08f8a11059a17ac13e816302da267ca9f89b7139500a6ad3818113d204dc01482b11432047c52c8a0d14221de48da942e856322740674029ab4e0604067889d2b4e06044f48137143200a41588a0d2a8217dcac78a1d13961dec3c8870b0e0a244c5048a29116e455482d8a14856301d40378976805306040678029003a059c12587cd08850606067811f26460f6c1e883d72ab6272c4cf877b05624fd45088a152fce46640c049e980e201bc0e289e881bb033c03980712b5254fc06e83f12fd228ba4f4c07500e201bc1d9895312ef563c1d5489d8f9e483a210c421113908fe2f5931c8473192c77f40bb847e02ec11c4399819e01cc037834b073122ee31889de90fb18cca1148638a42126a34fca1d0e1a59ea1ffc28b27a1033e067811f1445033ead380cf023e2872067ca4507fe3f9c43e80cf079a27a4af9891121fe244c47786bd023e272c3d38a2f0f8a218c34f8f2a90c7047c7f8870b14111a7e7b18a3087ff1c2caf9891b11d2244c47786bd1eee047c504870d12ee421c431811f0a8e158450c954f01c218141ff869e90fb033caf98a45122243fc7f383cd0e161c443bb89e9023e272c5048ff1264617fc43e8a2b02e2065c508923d28c2285432297e711753fc60b1886c9fcf1af4af9891311de3dde2338f2b8db21c34382827d023e25dc5148f01869e201a522c8632ab528ae039806f2ae23caa43ec07500e601c49368ff090c7033c1ea811f1456033c43e886291774124517487d823e272c08f8a1d0e1a25dc1a7887d0e0a568243ed4290dc1218e1ec93808b77019403a807102da559c2eb45b3817601f2210c15d1eed0e6614582cc81bf0db4bb140dd80ea01cc03888bb2839033e2dd80df08ce569c08f89e901ba033c11484212ab6096c2d98863139621f49c083990be62a9c508487d82c616ac3b5838e8b6708a408f93230bfe16cc43e89ca8b6701cc03883c107e2540a210c07100e616cc1e083f1084208a44f495a7023e4a045088a5927b521f608f90fb073251acad1891327020fc451788b726b64b5450881372451108608f887d13961084929487d81be119c03980711176503a06fc9e92b4e047c03a807300e2037c1e083f10b7621f4522931f14221de411493d8948b21f42dd95a7005a007424390b9049a5e9243ec9e901be16ec11495a701ba033c016801d2ab6096c4319323090e17fc85c486380e201cc1e083f1023e01d4431813702c64e0443e85f314221e34ab5486380e201cc1e083f1023e4fe4bab8a108b7701c403785ba81bf047c06f8a1c8b77071c1d3955a8b67047c4e595a700e201bc0e2813708424c8c0aa824d27025e9445f4421826e569c3bd815d1fb24e021ccc77b0f2a244c430807300de0d841c085bb24a9037e08f80df2646108450889cb13d201c4037839907e216cc0b8955b22f207140e39381026e08a443145b3823e272c4f495a700ea01cc038806f20023c047f790070be617ac2da955b143240248bc81c5038e1a9c81b9381026e08a4802900b2eea) (ReplayFast.packedGroup 6 0x2cfa730c7c71cc14a1620b8a64a48f053c01d51c9aef62e4269fcd3f078543862b0848b2d9e421c0319562a0b3072cba8505788ce413609b85aa9e8b0f6c7a250398e225e424afc64312bd409e8bd83ca9fc306548e440df83b60db406f8355044a29fa7ddc24d1eed3df63868baa9eef1f2c2b0863b0d713506600864b0cae35027aeca6b0bad3d6e05b864303ed3c6694d81630c823c623e7c7cf04a611027a2c7cf29b928be22d85d690ab190c51742b18e4a215430e92bd0eca1d8415883e89e37448cab443a98f8a0e141d44f19a1c216a233ec7c50cf93c561f891e69e230f6c9dd4f0798e216a2730ce610f750d0e0e983429dfb19fc074426584ca3bf4813819f1fc13bf61328f109d973b2c0cf819d1e323c542798f1a9d973b2c0cd8f4f1eba13cc7ad4ecba09a416482b4d45acc252da66ac1570c821f1c12681fb0d724b8c539443184fa29120e0c641016e07e40eb96a90862003c14481c099a7058c96a4c73a02e45ec13e813714892ea61b683fe970b3bf481c4a69acc23a12522d4332a56122a515c3330915266e4cd8c1a943b3e347dd4a199ab217ac6a249ffa25e3eea4cdc28117511f0610e96be87530ea4363c34909df0d64123c40b2d761f24b4982471c76266a123c40b2d761f242209693048e090c38a872b0f79091e20596bb0f921104b4982430e56199cb8a87c10ec214dc4ee82468693102cb5d87c904a611041a484ee8ccf102c3e489ff2d3113be76584910ce63d12248c63d1ef90ea61d48d3709de199c97484910f8a1c343828b9b148a34e2333c667143229a2277c3a91a6e34ec3638a1d181e12443e2910709de1d7c5ed8be718e6585c4db8b9b04fa0ae250ec3a91a6e28743868705173628ac69c4a1d87523dda363c3a91a6e199c3868a1d17350ea636383a919ae336c689870b199e33543e2910709de1d7c6698bdb0ada2f9c3868b851e0e5a9a00ec01d248d47ae00e91ea9f8b00747e24c41803a31028eec01d23b9398600e8e60a3d300748f4414b803a052a822c01d2089240e00e8902a1c300748704859803a2162381c01d0e05450e00e914290cb00744325281803a4a72529c01d14a50e4600e83908a8700742a14401803a100244dc01d1135272600e89c88aa700742a9499b803a266a151c01d0545006600e8018a3e700748f9527b803a50fa4e3c01d138d05e600e8178838300740e04805803a201293cc01d2829444e00e9112a4db00749525269803a5b4a1a1c01d0685103e00e840e94fb007453e496d803a25b2395c01d0e55499600e93b4a4a70074bd3417f803a05fa924c01d2b113f0e00e8fc2a47b0074a7b4beb803a2faa6dec01d1b79265600e899486df00741b74563803a158a91dc01d2869483e00e971c98ab007462a4c63803a318a903c01d25b947f600e96aa988b007462251b5803a53ba8b7c01d2521459600e9476a2c30074a245151803a51ba84cc01d213143e600e928ca1bf00749d250b1803a4f5a855c01d250d404600e9398a013007499c4fe7803a4cea7a2c01d254d34be00e916481d30074074403b803a00ea638c01d21f1239eab48d628d8f1b1c47384ef803a1e245c98e3b0f8a441cb7286430ebe1d6cbce8bdb01d2159405691af0a2e115427784870c3a1e1c1f1925c91cf239c3c487c52dca272c33e933e91cf1e243e28d292dca1c3c3838ba31ac219f639282e30cf91b1e1d486c711ce4ba46384d2b8e4a1f149e182e30ed21d849a883ed07761eea638c01d0f8a441c3af87592f3a2f6c5c98be718e23b0416382cb100a09242b280ad022931c61ee8ec091cf2844363c3a90d8e239ca9b92e90ada1c2c6978c0d04ce272c99f891312221c9417188b72786576c6958f450d765882473c6c707521204974971106da2f6c5f388e72a6d2f9e3e2878b082e572c53289ffaebe1ef2473c36d17b61f140c7870b1a5e349c58f8c711fce08c40b888e72e521a6c80889ff146f19145bc46c787524ba46b18d571a8634a42b686c7182e1c3c3838ba31ac20b8caed8787146e31e2363cfe711a61b1c59387790ada40141e7863718f2353c93086470c2213cc8a946c784625bcc3638c170c8e401431b8d4e95571dc43794a15857a1d2233ec1810f75199e3e289cb267e1c941cc82e3278606043b087ba8753199c00e94a10c7a23b43af875917b62e4c1d44667955618f4804937b0cce40345558be72ad1199e00e86670de628543af87590eb6156c5ed8b9326d218743c380e907c64582333c01d0c7a1f1433387150cfa26525f3d6f30e1630345f38a15176940363858b1e955700746b18a210c7a4034593824d212e350c2f29005182e22fc13381371226554c0fa88ed116e23446a781d30eb22aac77f500da0125bcc60b50098c7a40163e2937ca0031b34b8943c5abc63e341e24ff188424f0a7f3c77927c93df600e87c72ac13dde2488d36933f272c4cf435d803a18dc3e2872529621e7c3ac875b0cf61874ac286fb081e188c1ae824f23fa49a40fb92070e913d166388c772e8631d2795c70f1745272e38589ca933f267c694495f803a02dca1990872c52257c0fc4f07816e490249cc78b12712f9e3339582976b1c345b74aa59ac61c345d44a698e1a2e6a50eca1d1ef9296632a84671e892916518879f003a38ec3c487c50e4a21543dd834f044a1d242b285052892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3c2e3c48b2bcd0e6e1d48d3c86cb04e41ee8705167e05d46da436381fa3f820b8c1710e0a31a20b8cc5f0272319c3c88911118224644798171161a2c5c584856d031b1b140b984970dce0e6c78141718272319c0b8879112222304434818d1e064ce424b89bc831b05c467a8cf719a21afc24b9623107e1724388871307e2191495d8cfc82eb05d40c686c282eb1b0c0c78a85042a4c7209cc641194a1e4448890ff0ede04e40ba8c7518f631f41d48c8113be57bc3278c7682eb04e478c89ff15da4e2c36283dd194a1e443b795d706c6385c0ba962318d21c4c3858c6f2c8e31921b1d4f10e0a5f74651417585da1b14320891111822464479891310c2466c484836506c6385c24b8c61233e1b9c2e38717041e0a744218841226621cc42b817524ea1f7ca81822f06712bb64ff81391e320f2c4f18ca50f22244c43088ef276651a465e870b191a197c1a7848b04fa0a141c386d918e2415a4ffc13919761c1466147198e122e2a09ccbf70e3204e466c89bd8e0a335a09cc7190c8232943c889110ede2c6478c813907ba1b1447689bd13fe2bb43618c10963321a46a38b2b02e23c641d483cb2f0635ba38cc641194a1dbc5b08b191e320f7460486c518be588c38c87131e922c7262fc7051a01302665287911222250c6048b172792340a58ccca50f2224444608b191a0a347424b85c70b9215ac2ba86451a164f9c0ea9051094a062c80a4b618c8232943c8876f27a63c641ee81390d8a26f48e48c610e261c647a48afc8e3323b438c49bd92262184488917b2c4204dc2b585a882732d841768ca502711c664ff86c28273250c3c893d7027226f438c83850f8a317a9ebc7051be504e648988611222405c09c917aa7a732943c8891310c20d3c78c83dd0796405c9e8c27d158b0c0418390f715892d863828b60a79326dc09c8fdca7771c1458153398e0a34524b6c0e712d907060b181c09cc31e2473045bba9be16ea8dec7cb2379470e07f91c28b871dfc2e1422d81da08b2193c523064d3cfe07e8f3ea66f03f499b4a9981ea2a62981c5a3267144762b0911c96d31f145b44f6982223da262dc03718b535961d48d649eeb1f1c9814ac187723dd20dbc581036d04860908ac08fd71fac37e53b98a3e573253ed7c314f9118601b8460907700fc41d48ff81ee23fa8a2c311228925b606d896c91b7082c46d4e058082381248bc4b7122d1ffe0d287fea39703ec8e540c3840a030a193c205064d3fae18d8fea9e7f148479f5337840a4cda5a9c11116a54ed61b8973aa4d35aec93449ff950a27fa9d9ccbd26571c345c04139809a21a41b08ad10271455e1fa8c5886e30dc48ab860117814a5e94b85ff0bf62c2294bcb0d0c0e3342860c1d7240d3d66236914b0caa378a5a7c6070bde2d3a77bc0af252d2d1ea9e948085730a2c15c4af98bf6181c5a348c78ee2231cbb6932a93db0e5438689ec931b023457c483f82e243048b9467f883610648a845779b6e05c45a1440f98e23bda1f9cf590cfe103a1aac46710a9033e31b9553283e08a4058869b0c8a033a0d4c13704621a6c0d4864502e20d546da94bf1bc50e966e38deb053f18c4914413982720a7a18cc98d07e50a7e434817122e60e9412f8319053e20fc3ea86c90aee1f629d7c71322014ea62f2856d23494e961a58f44a2fb1de43bd8ca294ef2d9c58183f516291ebe1868a76843b08743d75035ab5645f2799cf33206a074c4b480e8a5e31a049784c918e1632429d0c77b0eee32ea99dcc592676314a8d0c60f23414e6e0eb88588cbf02c432f539983ba4e64315876b20c14e660ee862ca707418453f415985220564007535fa0c2175a5fcc78901d24d7c34085d890731f149c1872b107113862708bf8a72b106cb4e4ca58eee32921dec3bd0c9654929c6c56f29854b765b1870915c10e56b5e92dc871b0e34147828727190e361c6839502be0dba9c6c07306de0e3a9c5d38b16fe1c145c0538b8e121c3465e538180be00ea652c7790ef63292123c353048d4b7e9e7816c97bf4b7c5ef537b90be21a48a6471987ea440438c8924a6f317bc2fd8db4a6cf1f2c35947198e324d9687d891d1102440429895a3276248561029214a6c31dec1b094d2a6bb45ecbc181952b454d6e245957aa6a7181c2fd8b3ea6a3048c964534d80b6017c0fd5341a49207ea396c41d0e5a5f8a99ec13f0bfe553299dc71323714ce60949678a66704941f453238bee17946c0531fadf213b298ecf3d1fa2068482147338e664022984c5650aba03a2981c78b083e19cc3df4f2b9e5634a297fcbef0e1e369297cd6f318494a1e943949f1b694bd65e1870f1aed4bce5c8870f19c94b9e38897e2a5cb1c1c5994da78e161c146d352df8e1e36521e9c3d314c94b765ad85f7167d4b661a782e329c92f863868be0a5a30b8c1f883e6880b101497a52cd804202e28bed17d1c054b2e48394948cf3161433c52bf8d9e1bf295ad67f1ab51a2606880d50d114ac6068971ea5571dbc2bf876ca54f014c2d652a590e236925fccbf91b8d4a8e20e80e8a53b0b7c180416588261054074415182ca054294dc68b043e18b294acd430bca34da948c07303f54a3e3ba864b22a54a3671a8485154d47263828c389b6736cc8e4528b844a03a21e9d3c92aa5047e1e9811e9cc319b4730415182a200ea943c5f30bca) (q (ReplayFast.packedGroup 6 0x1f646c686ed21e907ee0ab81fa8aef4a043a4439182722f6400d8bd91ece197c9e7858318e20ae601c834f10b24a7213bd19f1a2905ce09c8173049a09dc15c877b0b225ac43c88913116e0e44a1987190ef61e4448888c1123223cc4de8705031a34521c8c5910e0a18c215cc13702aa1dec3c9891310c20ae213bc17302721a042bb86e3072233d4b588276872352841c84577827205cc2bb8bd92d6115de3bd86810dc61e44489886117b215da371c24d28661b8c0fdc24d0c7a07ec0589433279e53cc53946e38be633d2340c77b026e055c0aa8fd9180505ce0b98f788c6333d46808cd7229633922f9c70b19b905ce0b995d50e0a33d4680856d2a9658520b9ccff1ef21dec3c8891b11d204e40ab95d50e0a3d2468d801b286650841148ac71a1104e609c81730be648ac58245f382e604e4b90863102e617cc09c8b4f165517ce09c85ff0c0e05cc69c85f30c6305cc3bd857d0c823c642d483cb026e3f622f9c1390c0e17cc6a3817382e64eec09c860702e61b0a2e4c7052c89124e3828cb482e705cc24987090e0a2b82249c1390c0e05cc51442b98e0a45ec603417385724f7c0b942b9827205cc78c96e082e704e415c849302e6113c578417382e60ae43bd87931226218448e888118e61c1497244938c822f6424945438e0a2bda249c493098f5b2457a44938ef61e4c489886122f604dc4b596b2857304e40b984930bfe23d42ff877b0f262474440891310c20ae2249c1390c825024302877b0f26244c430849312d604dc8bd9482892718142f9923482e7124c57583610272131c58689410bee2c4c8cc8b110ade05cc58b44c7892604e43b7864113be2c4c3008b08892704e494b81390c0a1dbc47694a6874b44a427641a983ae1f048a14171a10e3f0cb674139835204e465e938b069e06a409c81710516122cb094171835204e46358b0507960e9465b89e102e22f649f6827d267a326a1d2c797123a220448d88e92de608c48c58c9b07e23d24665870b158e32346578c552ec504e61d293df03524e2c24981a9074a04e4145834f0a8647d4183848b176e244487f8913116e0db406f800f026e079c1f483f1098e52fc656870b1909131e64a8c99193e4314649449383520e945d4938a874b0e940d4938a874b06a409c849317b20e92249c493074b1c141d28c9689273d243cb891121fe05c413e870517fe330465a8cbb2aea57bc1af864b189a32b21b2c447122d06a6249942d09261dec0d487911226218409c83cb22f604dc7a184c7203a0d92263cae32e8e2f12249c49302720d3ca5c877b03521e4448d88e9122622dc26387710516122c5d4854311da172400780df026e52fcaf045c9968637246ef80df04622b1c6e044c78ef606a43c8891310c20f2c80b827d02e1124e0d48d17069e3474249828b09165712249c3cb02e20d8413e89468353124c0d4975d0e0a36cc3848be9275e2fba0d4c77b0f22244c430849303521c1438495fb2e8e2b82249c49305161c14263834f0b92122c3838da5275e367a2e4c1390a86124a2e3d4bf0b4211b46c64543a00a38ec3e2828b069e0c1c8fa8771220e197c47680ab03e2150c2b488390b0e1d241988bf889271c1426383dd02e209f4370901b1d82124a263c1a90e0a131c145834f26b5131e3bd87911226218458a9747180d05c61ee81708353131cb0c81a90516131c3b894bb21f624744408705167e373c2e38dc72bf24ebc6ea45c7846210ac19985c68b3b18f473044c783522ea409c93ad003506a60d484c72c3115de67a8b89203a300a263c1a902721dec3c8891310c2580c8bd813727f2006a0d4c77b0f222474440891310c206a4a5d8705185e0ae680b917b04fa04dc52295e6835306a415c87050ede0f74249c17104fa1b84b23915726750ae638292e503521c141ee876f0ef61e4448d88e902e209f43708c17184a5b7c4768c48853f1a0477e41a982720a7c0d48b150e162c2a14fc57d0ef61e44489886107ba4fcc0b8929904fa0a143828c07291604dc0db8dbc8353574c1ee817104fa15f43bd8791123623a448c889f122621843828cd7180e522c09b85ab27f2119c687854b2dba06842634171869e2b1209cc1a9027205c465e870b191a0ae49954139835205c409c85772c32124c652879112265a2445b817505820a7a2bbc1a9051632940b881390f22244c45b85770b3a351c6fa84710c6216822cec13902e206a42bb8ca50f2216744894577994a1e4448888c110d224644798dd1168636dc69c8dd70aee125c371883f0b921c443d183f10c8a4aec6ef459d851622dc14f41a982e204e40d493b307961dec3c8891310c209dc1b2cdd12e8e2d8a0d4c171079604e46528791122622dc0d48c9b18fa2c146538cbd027e15b4238859c83530f741a7817107960d849e8957482e30d946528791122605c409c938b051622dc1a786c303521c14651914b09163222361c70518f10d9609c817106c90e965ff96f316050d960d4870517fe590c58141a98e0a325a0c6c56d0ef606320b8c171285a0d920b8c13906ca0d3c145817123ea1dc4476848b0e0a43ec48d88e91042244c45b83a50e0e2ccc0d4800e8d7f1f143a4436587ba3b048ad813907ba3b041b2865f0d7e190c98b90872ac65b3a35fc3dd090242e44cf870508da4be45994365827258641b281390516) (ReplayFast.packedGroup 6 0x2d9222fc45f0bb507b696a81ed26f9196e6e3846d1b29186623784711ae917c6b928bc70bfa2b922f2c037090d178e0e195288b934064a2b8f0889f73cd485284b72145124e7c48ac31f1d0f5e3e6937d07ae2ab40f692d482b3056427d436f896a3c120b8c4931e4905b60b8816c82a30dbc0a84171ad6605c22c2c63f0a3115b683e819f1fdd0e7e1cf81388a0b606c4ac80ed1f4d13ee85f904b1e79124e83b84b720f511d637e86ff01361082235c061090d118e8068b26886312041d5438f8a0a5bf20a1c14320810d9e07791d285e741747ca82f320d90d56b7d8dff1bba178c6b642919a8230048b48d5e8513010401f8006847f03d411e41cd9bee384432b8e3682e305c430185e916a105c65ae85f11be105660ac8f3b096a3ce20acc4b9135d05460a8838e82ab1c1465f4139827242e20a1c4bd207904e679e84b3217d0386471879281bb52645128bf10d6d032630385ef169900ae07080dd0c7a04e4126802b01924ecc05b85611dc244740fb91cd2d9d0386064802b2d09037601580c9196e03840a18c8d18fa032401581392302326c2fb8cbd01ba11c40aa8a111996465448988ef116e1c34b298b810ea201c413e86d881bb00ac06481392302326c4f183cb2766485c06e954b026e4fb43aa964b00e1050e01580c90e1632f2070c0c90056329c3bc8cb70bd61e4448988b718fa038464d93ff19790386064802b194e31f465b813902ae038464693b30bd61de47a49433199608a492b40e18ef217ac3c88919113e152c11f8caf10fa119c8788cc2819304e401580c91f761722064c02b27160564015814302b205c4070802b02721e5c3828cb5192e0df406480b71ca2385a0b8c159005605c40a1c705028505c60ac80e100561e5c489891d10c22204382938b18d232d45ff8c972a9622fc3aa813708620e020acc02b02b2124c30086c282b3038401581390e0a4e2c65a81592302328a0acc797123623a405b81571e921a946608229288d050eb198c9681c31724015c02b019f156caf6402b82b21dec09c802b0f26244c48e8861110207340678c7328660f2c1148249049a291454e828905220fc432180b703f25aa40eb8f330aba05c2067c13902b200ac3bd8793122621840e6891d1102244487f88d10326033c8ef868f049a18f40e58143149e29340ed8d8f01c2460484b8d791b5a15bc1fa87a72092186432d93b1085203ec18891d681c305640a18139019e1dec3c9891310c207348ef81db1b1e234445b863d027209340fd8d871af2179477f86450cae03846d641438ef61e4c4898139019e056443081cd23be22dc3858bd903b6381c4cf8eed1c1d033e09c814302b20d546cc91811af217dc5288da10ef61e4c4898861039a246c47480cf2bc2593c930435582b25a0409c814302b21dec3c9891310c207348c08e070bee2ac448d88e9019e5784930846d133d0b4e31b81db08c5073609b8155204d050e1aa877b0f26244c45b81590272064c0e68a4f1b42361c9918a4d0ada452423a846b0da64ea40a18367121107363bd802b0f26244c45b835502b20b4c3858df50bee452448d88e9122243fc0e687c509f608fc34c8a372bc10b4e6f782d31c3d0d560ac8e070ef600ac3c9891121fe05647a481cd1b3236b4b178d86839b1c2c4388df52c5e387a015c15902720d540ac81390056460467c877b1a2217dc3c881cd19d202dc920856f0b0a342a015c159027234140158355849a345c3858f7719d100ae0ac877b027234442f58791039a33a405b802b1ca233e2015c5eb02ae0704038802b079507360ac870b1a2d05cea5f8655026e0d520acc139039a05647dd801a82b30734365817302721dec3c9891d1102244c4308c730e0a03267dd9181016e190c2c286ed0ee24df40aa979b1f3634840ac80c9001e0a240b8855d26963ccc8da94e48ddb30bc624957318851b2e6d9813916da1b2a371c57d2fd916162c2963d18c63132365cdb3027205cc0e691811f761b2c3828d0f1a1255cc67a40dd816e190c3c48e3b17264e541a7836924924c24a72934d01ba09ac0b846cb8d921dec33c939121f2122c13e8793122621843829017180d0736aea81cd02e61b2c09c46c98132025436446cb8f961dec3c9891121fe093431e94a11cc21acc32290492c551b267fd8302839b04e40b99181039a577c2fb95e6839b0734af64681a18e1d1484d41cd82722db409c81732302575487d891310c2579c38387052bbe30941b086e122f6013409b813b0e0a290c5238a4921f6246c474891311a224443bd80cf1b1a15bc3ec86c90d961bb43eb93ab104e46240e64369a96a43e4a4780e882e70da40b98aab0d010da609c817316da006a1b3c36906ce4c1a0d4d253035200ea1c8c6010bde37b20a1c8b70ef615b4914890906d2050a0b9c39102e618c63829379252905ce31883910ef61e4c48988b702e61c1461c95fb185e305c8a58c25031b0d3c87041738e121dec0b98793122621843828391123a220448888c1123223cc3408c732c3228a45e6818d17d11a06383877b0f261c141c889111182246447995e7133e360c0c68d9e8c631c141c88631189230e4617856d0e0e57ecaa58c248c631c141c8877b02e61e4c48e8881123623a448988d110c22444370827d00361c1c8bd813706c21deca5a8c732bce577c6c1856d019e))) (q (ReplayFast.packedGroup 6 0x3b321a1c8070dea51b404a80b106862fac8df87690842075c55f46618e0a1c2c3308b351af253046cc468b84e246fc273453fa0c21a2a1a1c2e30fca0fac550853f068529367fc950f251d292e3888aa0948b391424d49bf83b62de49db86450ebe26fcad2465b8c32196a21ecd2f17d610f2521c097013618aa2ddccc70f22244c45b85ba9037206c386977882fb17ecacc4135803e4924be4413386e6075c0a3817d026604d251bc0f323f5199633284e31d0911463888450945f494495a4a11854e3792500c2530c7a4b2a4ffc683219242fc8638f3d096e0a42263c9e32302131a4f4c2e91b7919de33b96ec93c7278c3008c3e8fd70b8c3f549e596764d2219bc30f084a0cda4f1cc370bde30520c8c1c9038a08540c845ff95f234f42ff8b2e937b17ec32a49af8316292c1d34977815646424add2db0ac5245e39b83aa918f11b48b5483f806200cc36847b781a25ab23d6cda31c221334719478f89b203a233ec7b70f7227a2255c2e3095619f22b1d12b26fd1196398872f01d110e6ae08dd2879b137c31a8a8b0c561d9c3d69594871b190c86c40df8ac64492007c0df079a467421c836d1a42003c3b88aab220e0e3400d890d09ba1c9c39d94d703ce02b423240df801e1dc4b2380de8d7f1f1439294b1261215da145c35b2379003e007828b0d7d1c6606680888d7f0db49e390d68bdb36e46ec84971a75144e43985ec810f1e2c7ba9369250203a42b3808687ff0ffc01d44fba5e24a02255c7610f0d0a2e1e680df0f1e0a2c16082c7200a07c418343ef9ba617e4710428b851650b21eccaa31de90e3e10b87be85170b1c16083cd01be0a2c183838f03e240121c7c28b058e0b0418380ab079a037c3b895f907261da480287250f8a1bec1c78748878f1c9435f428b801e435a0a4c6fd0dfe1b34273400f87ae052421c802b05160db40078abf03ce1bd21ccd0a91e6a428c27d90711f423faa147cfb51f463b947d88faf2eea3e5a143c04307dd0546984851282930524a16414d8cda5b620a4c14902a234843b89107071a1cd44864149829205445008151029205341ec883f050e12ac2f392d5026e2c8c1cc8916850f0a3c143836b0ee21e3438c83c70d9a061c6909206907f0abc1ec45c98aa61bf2255c3cf029111960b283e887ff47742324221ad9a4bfa0afc03b09ca294a0a6c14902a259d20a4c15107ae037c01587250f8a05241ec8a1504424b540a692c717b2157c2f383a90956057a1ecc151226105260a896b507ae00ac06f87c50e4a05443b8828f142a4b540a68149222e157c2b384752576106c8b043999a421b2c1c642a5a97a26f20a8c151054a1dc435142a587ae0f340a6802a84430f5c01580df0ee23c2c0a6415187ae0f3401583d90ee2037c0a68f0b0e4a0e6416092c7001e04dc0a892870e1a2b6a0a8cca5122d05361b68d2101be1dc439287c50f3e053489892d5050e0a3c50a83a9044245e40a885a5273e40048b6816d0271088606f82b10836348420c87250f8a44c450a83a925aa1dc4984836d2e1e0e34551900122da057e240883e829b037c160800f0f8a0e1406f87c50ee24edc69082b10832106c11083d90e4a0db409b814d02be108437d89770eda56f43b98b3d122d08863e28725261256320f6c62f0b8d0396385870d1765037e0f682a512b60f5c0158d2101be0a2c1a7848b0ee223b41b68307001e079c2e38a7f01ca13ac1ec83ff03d6088455184812a525c643828b6b1ada36ac76585c88c5f5764ae145c7abb238ca152d42d1e321dc447681ed07b22a8c2e382a521ad171e31789e48b7716ec484870d0e1619545d845bb9212195440d42a583da0f5c2dd82a50c5e171c09b878f8582003a2e3ccc70f2a244c45b89e311c6171c484462f87ae0db43948b470dee07b41ec877104423484883873b2cee535c46392f7015a1e3c9af8552854b07b4160877111da0f5c2dd81ed07b20db41108d21001e18bc0a682a508421bec4d7878f202527963b888ed06da34840f683d907ae243432182a5001e4304b60481b903636324f1c9090e161c34a5f8bb093c31c2c3868b86922f1e4c48988b7122e24224dec421255526be6a68f5c871738ac71e42a586da34840f683d70716057c0a6807308420a922ddc36d03b64e0c2dd497b8e162ce24adc36d07ae0d0614582e3100e0d045a342a59bca0ba41528b46844344bc53f822107d1251e38689e48d1b1514346415582aa332241cc70d27691ae689b86b883db4f7c0f646b9a73e1ae20f6c7711a420db41c693c700361b340f686fb20261e3c1b68d21071a4f2c96a8839278e006c36681ed0df61b2c6a68a2e8d97076c31b858b09ca18b2231c0e72b5d07b61b693cb19a62a8c96a883922620b0c39b87351ec607b424083a728e6118a24ad605253e12521dec3bd0d9525069a18d6c922f52fc914881b1afd242697a870b0e1a2eb2471d33f1e551196272846490e721cc4718dd291eb53144bd48e388da11c46d1487388de11c46bd487196ca215e3868ae49087392c2a984749083042c183483fa73e04e20a1c1431e2520e689792ef07d11f6e3ed8b648fa7492c709415b8d06056a3e0c6050bee256a38cce4b23d11c5e26e87008ddb5f1421046d3af1218a20adc15b21910ef61de8e150c8e37f2365c3bd1c4d056e6d887d302b6191c70046c38e0a) (q (ReplayFast.packedGroup 6 0x1b4a263c4c70c0a5b123fac05f05251d0e2b380ad1a0d1bb626c8164878b1e2c1b98417078919861ba88e089f719842ad44dd86e628421e1d34b0a2d00b6743802c85c30b842ef4391872228621ccc2c90586122a15cc75f11d90ac6b8c8804851f1f14392949d0c3a1eec112930884b3105c7ce42418ed647a20dec03506ea0a9c1e14147804207640a396e6806700cc05b82a300560d3c53d40338066158432181bd20ca20e20dec1bd0546003c019864304820f74760931684830a8c0138033005615942b086430e6e4c5c3ad80e304821a7a0dec0330aca15742b082a300561f1488382b10ebe19fa0b5d67302fe0e8a071c64312a500ce0198bd90546003c071803307ba3a4c76088ec81c73eec019c2a3005600ccb39816b037a038c27d96b2837b003c8c093cf13c632842b5870d06c209645d285ef179d05fe23e84dd2ced05ae151802b0dda00ccb3980e3870a009c39a890d1b7a27a495f4085804e47f44f48b46806700cc4a382a30066038cb1b800f07ba3b0486391070546003c1ee84f100561cd43a1890d2196426c89c8525062242fc04284af096e42e479e8057090d038e01989470546003c01983dd1d82190c015879f0e6a243409a851b2a52038a09ac48708d65d32071c0330546003c1ee873521961d0c84d8311218e14942789473010b1c3442e403390720a8c01580e30492090401985530c8604d404281bd05860adc0b54135854600ac0718249048200cc2a9890d0dda190c0bf828f01663064a6b8c33126a23f434f40338c86025c01980d901b604d4be2428f854600ac07186ed048209242a9817f121a008401e80b302a62804254819129ae0b1c15a84d907320a3c074830905ce3e4c3fa417f854600ac2a9890d0c86121c28d81e3228505ae486816b090e5f02071c17f054600ac321883b01c6121c9708033121a13742c387350a2e1e7c9f180ad0ebe1754830855282ff0a8c01582b905960b0c15b8ec102fe1cd4883417f921a05fa15cc2a300561bb40c9800f0c8620ec15c84870072243436582930e6a1a0c3cf8edd1d3a3b6c7488a951cb50ae641d82a300561bb432197c522aa59dc1ed84dd094a00ec4ff91fd05820ad415c46ed8f8a527439284fb121a28541638b0c82ff12a40b540e3854600ac27d86432f8a20ec151802b0c8659dc8d784dd07b60e8c8fe817f05d21bb40718b4689f71f14a4e87251c7652c427d4a018c8602cc9ce4125a0ce003c84396cf09b204941228a00824b02dc3219433024a07da500d0b121f20b74a7249d1852609ac98249c1a24a1bec38080ad1f8926fe0eb83ec826b04d4243497b89ba00ea1e6c3cd0cc31ccc3b38660879b190c1e695f50e65254e41d83db10950f360ed83cc8547003c15145df8c6e41442ef461980ea36f21edc1d7028e07d2151c2a32cda0f6a2ddc1612e9910d66388442824b0494b3c43db8546190c27885bb05da02dc1ed824f0c3210d4217843329ca122c88391b507c63ab4732851d03f239fc16182af01e2023405291d11c9e3a843f98e7500ce0c3410388ea8c330a8c2dd80b7279a0b0471643db854616ec05b864303ee0f6c1f1834b29c90f6e15185bb016e190c1a593cd08760f6cbd545bb8b76186400d484b921a1bf4174803a9077054cba6473389be58f234fc6fd0df625a43c746618c86137caca93a303b64e6434f4619854616ec3e691591c96190c9fd875f0dd20d64bb2883913ba3b0475a82c1056a0b2c74e8ea71cb620ec07b8e67109602b47558beb12d248bc62083e8896712cc76a45bb854613be1298ee10ac2531c1ac960d0f9e402405682ce87472c4c92942a3854613bc1a482a3a99e1cccbb286190b761b2455186612dd625ec648877b06c21e444898911116e21a44a983f1074645cc0b489530cbe5d943e682a313820b04a3642a3881212041a987cd01122facae889bf27120a8c38283ab1add26fe98c97090bae3f946a58de9137a36ea4a9c7cd245a254c4e846618f9a26fc39997650c3219824a9ca0105821d7c4a9466190de244c45b86611f95280691689d107d20b040f193cc8e6718642dd86c906a61f3c4768409080e1d7c91d93890e663eb230cc5bb0d921864bb28aa306a61f341a18a7b0582471476094448c335d941a987cd0c7a094c3e788ed0eb6277430c946d01565eaa30cc63d01c63a2407445bbabda4cfcbb283592d9a2804551886f122243fc3e689bf0b761864238846f149a35ca500c7cf207223b43ad87cf0dfa46f41f18a009647119459b417982f246d437e4b1d8856451434e486589b21bfa39ec2e30e2e2a849e083eb0e7a219258cc6f5158a02d48fe4b1785c62d1a589c2e924d12c46322926a961b12a4159816a88a33fe422894e6913b137c13887e50ece22724dec47113792c2e26494e696130de415c4b0586e62b12338c7c70ce12be639292c695e33e0c8ca4aed892e4352338cf750f1611943dd95190ce24a8a572c78b24412b6e1d48d30958b4f04b0d880695870fc4b1640e381c60ca42e4417d88e205f2227c44f2e711ad63e386b485731b3c6f2403180620ae238bc6cd0e2d01d62c08074824301a40904ab1a5be4ba2556d6a926812aae00792fa921703f44854a9d88924ee2542c37b2665177e52185de898717dc261470381aa1c0a432c09710c90c86942832094a315f47c344b38966) (ReplayFast.packedGroup 6 0x134417682f505e21ba482e93bd20d9285e5f9801d20f603ac455855109ea237e2529078908b41fc102808d003a41ec2918bf301d6285c47588df115618342a884f109ea211250bc22917e6007435b8a1697e7007483d907d097641d425a907717e3035434348458bba41e2310c6f72a3d114629484d084df12fc25c907525ee41da00ec01d02271cdc840405f8fd2484c95b401da0fa03ac089810d020e3e540889029003a41d4792803f097e207c13787e9242641bc228901f045a027c3ff906d05da3f1c02f829288a31fa490987e7022641bc0868f2500ce041c7ca808d022240a422891cb20e608b42c7c3e320d91146297852b20ee29ac83c426f8fd2484c137906e803b044c8378311021a3c9403381071f2a00fc0468111205203ac750911520ee14bc83e84b9103e1f9c3f4888f239623ac9099073040a07fc100907f203e3fbc00e826f908a417200ec12b021a0444066801d039246a47c6878d0772114493d401d8256033400e85b10ba6173424d844512050076095810d022203440668f2915820efc93d92db04de44ac00e86210b1d2fa60378fc697bf40a47928d5103424bb47e34bcd88ce58a25e2d3091e612e260f196a290b3076c1718b888427003c6174139879a006a09ad0872d9e04e422a84d710b2121c09a8a0909163bdc92e821322dd0b86183830101620b825dbd1611f8a473a0cbc19713c90f2690783c89713496c7eb4b819c5e2e045f982e3069e2e225d4c2df05d2156a5cec37321392e26a728da883bf0b6c181415f83be057a5c0d3131c712db607a91d696c3191429490e8886310c41d447858f0a1df46664b5d8c4627ca5a8d76f01412d3e29b928a969b2bdc577c70b15dd2d2e3bb927d2be52b4e3868ad2969302449a342cf9dc60b3a159c2c91e821b7c1598f24968700ec90795fe91b7046c30788da93932724344c24f01d1037e79880df0d112cf63c49584898f131c6164b37844a458250ec5750cae4daa1d0c78107425a6c8c64a1386c20fd48b34511827e17e428889ff90c222dc509486590ca27fa509c3830eaa5962432cd4326020ea46a59359142635243868b9d05c63c041a7827d14f6486438586e106be348c63a93c12a7a02bc2a9886502c928161f8883893ff003c6084289896e0a2238cc01f0e3127063c9886f0eee35aa144c28900f926be0c5923d031104c63b6912b0262271a4cdcd691ae21c4c6b6447989e6281c224847892a703f42ab48f180da024c293920c8d630c3435848c982464b6c48147d3854600aa0dec1bd206a37e2399c0e517bd0a4e135800f05251b4e2f595ba8d0b2afc3b482708d0318dc26f873327464e643ae8767222e27022f6c157049a4e5a2f2c7cb2c3911462e685d322550f16489891111a243fc22843c181e243f21dec51f09e648021dbc88312910ece40a888f0b8214b4aa38ea48643011403e87c301ea40b2154cda519120fd467241bda06a1f4a0adcef51f6e056c61d81a31df5056e7db8ee71dd104e601085e48253034c9a240298252056cb59907d064200a43c581bd07523cf483e806b0e5a1f143fa90bf027212dc34090c706660c3407b8737059a1eec8658a05202214bc36f82ed2086250c59e91fe8053056cb59812920fa0c8476088cf00520aa2190c3972a520b241618fa9213649fc83140299d82233c83e839706422324ace90b9095242fc0148139088e18dc47883b321961ce4166977102465152190d07d281e53c41908029a17e1a0c4ff90c90e6e00a41de43b39d82413c0f083c1262e085c36989fe85535acc7e8844b0642254a0adc15b025209620adc12902da056c76088cf064104a615483c52d663b0415b8f3d02521e2c3e283a90fea04e485f84b7218e1cdcbf187bb076e107c29b92db26121a14240965f153504a61e296b3056e3cf4157906300860acc84d80f71d820a9c20283b30bda2324ace84a9027201fc3f49213108a3ea4b9181f1262e04a419089fe8bdb19040b0814f0b5e49b4a788d450d0617b21d9d09b1fa2266c1d9895293372a6c3208a730b521a0c2d794f10b0617b686489ff16925c644d743c5878a17b23fad43728e21eea2f6c5ed02da056c153865f23ba0c821d9c637076517b615b816d02b60a9c86b816d0c6a2cdc85f85af0bda28747e887f51192418c09c899b1ac528765008c5d092e30f21d9cfd1143a254c80383b3040e076c81046d38c6e1b4a4a9c68321922d2461a813f16963714b6a8dcc919f1d8c4a943b3a00e3cf41cb83b31fa2233c08c949a967b08040ff90071f1a408259dc0890e3e4a9a59cc6850f750dde3c68376918f125c46340878e5a021a59bd437094a12a422e8626829718e40a54517a612145a59ac17f20892c4e603823115ed2c366b2864b1a9d2a56984851a951713245294a19a10e5b3c23384c922e128561b9834f14f64f0455f82e3015610542e486cd03ae108442c80b10de92846186912694035ba460d437786ee5efa1bac06522c6062a142c3750509278e320816124ba16aa13dc375054e44aca4b827a92a71d9c3b58d3e87ff21f40b0814f08420ffa4a3c5fd2af923f69f98dbc8b5f01d46de847f02c216ba41cc373278109663c582588c6718cc41c48e186e6105c9e0485d806200ea142c28521a51e3e2e4855305ce1e3c37d4263a82256541318a8b2562087c7e248398afe)))) (q (q (ReplayFast.packedGroup 6 0x45c7928003003a41ec0668ea1000a01040218fc720ba05dc83b8a991fde174c2e688c882ef0c9c2d8806f1f2a040c81481171e4a41f40018bf301d617447f7820102ed0c9e0378f9520fa045c79281032052069c5f99267003a41ec19390770a4201bc7ca907d022e3c9408190290fe222cc73c4327847e41d40018453264908fe83e81171e4a01bc7ca81032052069c00e907b0d2e0414837800317e605bc19087ed0fe220d445991c3077a420483c8845018e08fc211842520e61ee4b0f8ef1094901be08b8f2520fa000c00e907b01a20c9c83a83bb032615b40d287b11f8e41dc2e8806e87770c9c83a84ff019a035400180d3077640a48b2906f022e3c9483e8bf3003a41ec7a394a30fce1fc417682f505e2220c459905d20da4b5c9de90810dd21bdc7a89078864f13fc06680d50006034c1dd902922ca41bc08b8f2520fa2fcc00e907b0ab23d1ca5187f105da0bd417888b320ba41b496b93bd21021bdc193851f20f1156627f80cd01aa000c06983bb2052459408b8f2520fa007483d80d11d42064c2b681a51f8e01bc09185d30ba2173496d8903050e41da27fc01d09fe41ea1ddc1171e4a00fc83e800317e6007483d8697103e069c3f487ed242620d4423901f0ab241d41e084f109ea0eea2acc1171e4a41f401f8bf3103e1fa490983bf803a428483d411782023e5400e907b022e41d427e907d021240a434b8bf301d642843fe88b30ab1045e08b90770b4e000a08bc1011f2a0424814907d0006007483d80cd1d420efc83a80570c4213c427a907908aa482c78f905316ba183480f81ff0f6a24dc0e88fc7022e04742218fef0ba606bc96447b5905a22cc7b74621803a41ec2908109205204047ca907d17e6034479f88af115a48249098f0d1f8e1284004849b0b6216e47f781af00dd12860808f95078303ac05043bf821240a40808f95003a41ec07584fd00963cfca2588ac850f41bc82e8287249e1f821ddd05520f105be0808f2520ee2fcc075804500fa1f9c3f8921f1166007483d888f123e16c40819029020a41bc290806d17e603ac503855720f21a3c1dd901f011e07fc8e5816f21fa41cc840862120d90c9e5f9801d20f603aca268f228007000c00e907b20fe0686348907c800741fc51b907700063e540d090290212004c337907880270424792803f0026007483d852317e647bc087906f02123c94046806d003a41ec2918bf301d6035406880cd1d4213c427e832729fe41d483684552a360c2c27486e9077e2134908884f243e2004a898f47050e082c7f7819300c6407c09589ae877f0bc4185806d05aa50ec12e905d138e2fdc1e0820b041e407c0958fee83430234036801d20f62fcc4858013003a41ec29181a11e4a042c837830f061641cc8368845115a228c90983bf20f2113427a892707c6407a1dfc01d20f603ac06986f7064e1f8482e93bd05da0292193c4f109fa24fc22a90748343007483d852317e603ac0d088af09fe15420d0c03f17e6487c6004013a102004c837810b1e4a043c814806d17e6007483d80d1077e422c45788ab243e128446c8f470e3a0c9c0c98d51034216c45f444a197e60344904921f09423dcc7a385b11fde064c0d08be8877f40a4046801d20f62fcc4854013811a01b400e907b0a462fcc07580d501a23a8418891c3121622bc45688ab2052487c90988eb02f6461c0848287041e41cc80f8f250cde3fbc01f8f4720f204ac050819309e213f40c48f8d20ea0efc9bb912b138d000e51b907720fe000c83c81011e4a007483d907f17e61ed400990748f6b148c0229542802741e4049810320520414837806d003a41ec5f9801320da0c2c485401380ba040400e907b00260a1c17e8292850f3c94143905c8007000c009c7f11166004a001c01d20f6148c5f980eb0006155a009cbf3003a41ec29188088007040c81481011e4a01b400e907b0a462fcc07588af115648243da80c30006461c00981931aa2407c24d85b11f191ed6082906f01aa3a841878311061641cc840906d0dee2fc427490130f6a224a5f8c1011e4a00745fc907a946f007483d907f0a4628dc5f8907908b6300c7ca8101020a3c94837831106162114840906d115e24fc90f8bf98a162fe2601d07f003a41ec2918c030ffa22cc4224c03a0fe28dc5f8907908b603346018f2502160424837902906220c2c840906d127e1bdc27891410fc23c3431a905d1f8e481413593809807007483d852317e621144578bf7a43e3c8a5f8c01d20f6148c5f98bf7115e22b490f921317e241bc082810f02163e548148f25007e300640f907c97e3007483d831118023e548508bf120e930060808f252102007483d92f717f3225c83a4bf797e6007483d80eb0aa213d47ca81052fe241ba51bc01d20f641fc291800d1f2a040408188451e4a40a400e907b17e603ac0018a17834e41f2001c067115e22ac90f80c3000601f2422cbf3003a41ec404c0eb0aad003600e907b20fe148c5f980eb011a00347f78069041e23ac40488ab10ee154427884f520f21774306865d00ff16dc83e400d803a41ec83f852317e603ac06a80d3019a0034814810925663c94837803f1fd201fa337cf25007e007483d852317e619ba006c08d003a41ec83f852317e6034c42285b1142e220c061806700020034792810b20de129483c84f5146e) (q (ReplayFast.packedGroup 6 0x4bed4005801e059a001c7f11e4500060008f95020a41bc002907f001a40a400e907b0d2a148c5f98003223620da001c0011f2a0194082906f0202001483f800d2052081400e907b0d2a000c07580d1266e08dc212819320e60ee45ef4001800a41fc0069029003a41ec34a852317e603ac04684ff0aa222b445588b1242620d499b80a10002012401f80c320ba3c9415d906f066a0292006c00520fe035406880d321be043c7ca906f00263f1c03f8827001a04c480f820b2559003603f87f701a2034c06a90df1f2a0424792803f001a007483d80eb270a45fc051907520f213c4a8d407f80263f1c06880d301aa437c7ca81091e4a2fcc90f8f4700df069483e4013800a41fc0f0901f0416000c06880d301aa437c7ca808d02123c9401f810f20de007483d800520fe148c5f98505061e0c2c83983df20d90036306801d20f6001483f81a100de40a408480831f2a001483f807f018a00343379077002641e203fc01d20f62fcc002907f0a46020c7ca806f20520424792810f20de042c001865d0b6201fc7f78ac120e60c3c0bb410b97ee2372037c01d20f6001483f8523000603ac0688695040a042c839806f1fde01fc32e8877106e08dc0ce907c80ff001403f907e8217001483f801d20f6045c99b842520de042c792880d20f9045e002907f003a41ec5f99335106d020e00e907b000a41fc291800301d60344080810502063c94837902900ce1a54032806f20e610ec212830f266e20bc0bd86b713ed01be096820515820ee42d881890cba064c43b8837046d019600e907b000a41fc08190290d2a04040758fef1aa22a0c419921f022d00160329075000600140d39029024e2fcc00e907b01d601bc085810120de3e5427e90a10ff21ff441a88b312ba42041679073084a08ec34b907c80df01bc80f806520ea000c00281a72052049c5f9801d20f603ac792823f0642011484887e70fda08d47ca8823106a041411b906f0d1e10943db90730c1a2b040e8811d1fdd01be0329075000600140d39029024e1da43b2876b17e6007483d80eb1d4201bc792823f00ce0c84848921f1f2a04140b780ad20de2acca84906d20f2147c87e406f80ca41d40d3902917e6007483d80eb021604048378f9509fa428409887fb0ffa216c459895d21020b3c83984252585019683e806500de3c940808f95000600140d39029024e007483d8fbd106e22cc1a8808308a6115483b907909ea3cfa1a8c01d20f601940d39029000600140938fbd1062484c34b806f1e4a04047ca810b20de03ac8ec80a106ca13d422a9078824f080c100907315823fba041c1011f2a000c3b2876b019a3a84024804720ba3f1c093835080cb069c814800500061da43b280d11d42064c0ce80651fdd01be0d39029003a41ec03b823f01063fbc100806f20f90d9e2dc8a98864f41e404991ca8107000c0028ac120e6069c0419028847f069c00280030ed21d940688ea1032601946a841a7800a000c3b4876501a23a840848f25034e08fc83a80cd01aa034c8b2906f01a2437c7ca81091e4a2fcc00e907b064e13d483c8455121e0d9600180cd05ea417403191fc864f2fcc7a387e9242600fc1e0423f81aa034c06890df1f2a0424792801d20f6424406881091e4a001400187690eca3a840d3c19300ca15b2098c0030ed21d943b58ea105e204c2002c01d20f616c40029075034e0c9c79287c30fce1fb44478815106a247c83b85d120fa3fbc11f832d20e6407c491820d1f8e0d940f0902886cb1a5c86d4327834e001483a801d20f603ac0808109064e3e5481490770ba241f47f78697077e1fe441a8a82834f069c0849029064e41dc2e8907d033a3fba193c00520ea04047ca804b003a41ec27e85b1123e224490984a0834f16c40029075003a41ec79281a720ee01141b241a78ba215b2098cab320d901be34b806f022f3c945f99266800b007483d80050a4241dc29292f72101001683e8005000604c47928117034e15b40d29029077247447e3413180061d943b581310b4e176a098c1011f2a015c2d880030eca1dac5f9801d20f603341dc812d0ba25a5483b81af1f8e011c4b8907908aa47f208bc0050b62000c00e907b1e4a045c81483271fde174483b90ed106a3ef40ff8130864f045c8148bf3047e44cc3f69266847f16c411f8002822f16c40018bf301aa034406990df1f2a3d1c3f38815022e3fbc11fc32d02630f8480f411780060ee4096824926a900162d880030ed21d943b58bf3003a41ec06a80d3019a3a8483980051f2a045c814810922ca3c94837830f20fa05dc104820d203e3fbc2e89077047e3d1c3f3888f10c62514222907916ba04c42788286847f06940f08fc682ef3c9401f808d17e603ac4ac4117a0e608a40418f250216015c21d907d01063c94085906f084a0c3c10180051f2a02342d8800317e6007483d80d1019a1a5c08b8193034606747e38fef0ba24bb483b920f00da11145224117811a279c1b34083840600147ca8bf3003a41ec01f907d0d2e207c037c7ed106a436a002c01d20f6040408281031e4a41bc81484250406020c83e4003803a41ec001806f1f2a08fc83a8327000a3a8429285210a3e420483b90790b96173c2859500800b01bc7ca907d022e3c940819029034e007483d86972b7e0c9c2d8823f20ea01bc7ca81032052) (ReplayFast.packedGroup 6 0x3fbc5419028814b1f0c93783bc8147011440f40099d4223b40044083a0da08b4837407fa22a41da037d081062241ba029cf4701da4d5a025c73f20dd00160918053035e0012004c00d20fa002483a806f1e4a12fc1d48cc5092a011455192e9026e000c0078081185a1f9c3f7881510b6012c6f0807f0105012e2d8800314f206140f0804a8107344c1ac906f0e1a03dc19f407f86c24dec8bd406f801a41f424a806f20f600040048aa3035e44dc814807f2e121c341cc93b480ff41f455192e920ea000483f977713e21a4c98c91b1092a00cc6ae84711b9501be83e913720521a5c00490750976003455181af1fde01bc83b894b0a424824457895280df41f40049075097644dc8148697091a35746ac8f811aad0026006800925d241f2004c5b100fe41dc001907d01063c9425c80a309e201bc83d8521014a03e4814800910561fc408b400989e201fc83b800d0006251424d90790012263c03e93571f29029629084b91e7e22bc904921f0936002440f406f8006143c2818f9500de41e2051c07f20ee12e4006800300025f6422a907900de25147ca889503d6079c41a9029203e20340ff907f1f7a5c2483d4083a0fa16c403f907700c200340018001226e02240d790291fde175c10080832fb25c2422a907b20f212d47de91e11289020e100907d00fe41dc00184f1010641ec79f973d1f79020e006800f0c8613c4322907d00fe41dc09b8ea10a1e140c7ca90792eca03bc6168d1301063dc48bd885f21fe25948248cc48107149c22688171146484c26880a50dd20bb400d407f801a004e03092e0801b000c006907b20fa020c009807e805b16c42db84ad0a8241fa009c01320ee0474229800d20f6028c792907d005a3fbc04180030d2e1a44814907f0a8212b42d881e1203e0cb489987ed022f3d1c08b411d81463c94006907b20fa004c83b802d1fde020c2c8800320ea596c3e187e7102a047434b80eb205216c4093411d80061f0c3f888b30fda232c30483bd0b62237a051c00100a6055c0444083800212ec26090751e4a168c2d28157167500b683e800d20f6000401684bb098241d479285a30b4a06bc59d402da0fa003483d801320ee00b483f8691000601fe0ab8b24805b4e1cb2d913a802741f4006907b0b22000c750848d096a004c2d8857d025a048c08e86970d2240a483f913703d606b48e885d31e4a3e544aa802d007e01bc0b09075010641e490780a300fd04b6009857d0b6241f4006907b096a12340008fef0bae176c322878d0f1204b4792913700a60224814815d0d2e0cbc60a8d5f18ee0fec1b083a0825b000c8768367226640a4093c32d03c2407a08ec0130b6241f4006907b096a16440018b250c1206bc46590ed1e49004e83e800d20f612d44328157002503ae34b8691205241fc2a0911e809703ac7f7402d923e012c27e802c80731a44adf40138b6a16e483f93511fdd00360008013001a41d401c907908924c64b84907f20ee1644001907d096216d41a3886514a240a201cc0130a660034b2d84e700720094622411783d63e52006c5a50019042e82e80031e4a1d14837810985ea2792037c4b900dd03ae196901e818712e42dc806f8cd63d1a009c63f001b3a8498b40038002064c0099029000641ec0068f2520fa15b40d282151f8e413c8e8878d00de096c551857d12da59b4944406f802640a4001907b1d42446202ac405031d00360099029000641ec02a86ab0d4e41f40c992af20ea00041228253001a3f1c8fb81991fde1c640448021004a062c0c48e61222241f42cb907729da12c41f88d3d19a23f6c69d4055800641ec0c98055273e3f1a02ac00320f6064c957813720fa29cc55140038006004c81481eb1f8e01bc00181932a51000e02a800320ea064c000856d0e3e3c9202ac00320ea004c8148055209e030a062c0010e3d01560099029042a064c000805503124bb40108fc720fa06940448f2480ab000c83a805501873f1c0c980010e3e01be0378f2480ab16c4009902900aa000c83a8f950a8e064c0008ea10e3e030c0518099013641b483c8f25007e03cc2a3945b289e1fdc840920925ee41dc0b8894481873c9401f85b10a8e1154229907920ee05c44b840a380c20ddc3c6821500760f241918433217a003c0f093030922525c9a740838b623a84230845320f225c483b407f813641dc0308ea10baa240c221828709e23c7a02ac00320ea064c000871f00a90196079958101410156001907500aa003c7ca80f3002640a40c98ea11e4a0b3401f97f700c61fa4909907d0ada06947e3904f23a24c0c3c685bf155501560c980010e3e3c94024c4c120f9000e7ca80f30326000427e8003095e12f483b8f2505860224164905d004a41bc17a87e12a421fec840885b06220ce2001cf9509fa012c233854700aa01940018049013641e428a844908ee003c2c8802f003e064c4d08167027e3f1a024cf2509fa03cc00990290092513444b400380aa3c947ca888d0005019602a8f2520de3e545fb84fd0fee229445789010fc2257417682f120ba4204836826b13460cac17590790dd2605a02acf9500fe009402a905d09fa0b2483787e10ffa22cc4ae90812a42019203fc19300020222032d07d0f6241da024c5250a464204932907e803b13f45a2401380263f1c0d1907c8027285c792800d8326))) (q (ReplayFast.packedGroup 6 0x1ec0328f9520fa00247e38001013a187c30d803d0172165c83a850b2932017405f403d813a186c30f807b00ca3e540048fc7000200f402790750a16526405fcf1f14fa496a05cc0091f8e01ec80f811b0006433c04e860d00123f1c03d901f0236073a04ec53d00f6407c0328f9520fa00247e380030002547483a804f0b2e02e48148401043202748949141085a13ac01b907720f613c43d98885111a223c3f8894b123e1f0c7f785b11e4a06cc0c540b98236433c969409d8dd200247e3907d00ca3e5429e951d20ea165c02792d500f6407c08d800306120b9c83681451016488c05f82d704ba0984176902b20b901ee03d907b20fa01947ca809d20fe14f4311951d20ea00247e38597009e02e47f781e320521a5c1b140bf8dd20c2417382d920d902e604e907f043e14f40328f9501360024000812b03c602e48d4978706e6059494140b980ca3e5404e907f03c640a4311812b0a7a547483a821f0002026c074807b20f641f402880b909e202fc4e182e70746402423a40bf897600247e38597009e111422d847720ee22244578f3e817301947ca805120fa01ec83d809d20fe078c81486970c4604ac29e951d20ea12ec0048fc70b2e087c04d8003000249cc4f9950909d6111483b8ff1017e11942d8868c813b01ec83d80651f2a41f4001869103c640a410280fd046e20dc459801d2115020e79280f900a501ee04186251d4200040328f9500f6075400091f301063a8400080651f2a01ec83f85070a6641f404d84c903c641448148205013a13a405c8f2501ea014a05cc6e906120144939803b05da0b7412e919320da0b546778198813b1a4c0048fc70006111422a845b20ea41dc2cb84b10b6a02fa041cea1000201947ca807b20fe141c299907d00123f1c001951d0bba139c0f1907520ee1114814859709620d1a03dc5070136188c10f8b5d085a009436680b92786445c232922680cb0024000809d00f640a4032801720fe020c80f821f23e6188c29986a509d60b9c9cb81811269020e03d902900123f1c00b907d023607fc0d0880f12a205c483a8831221a209497e407ba0fa026c0048fc7000605bc79280ed14d641dc25c8f4700f6407c3ff8083002e05dc83a407b82de3c94001907d14d641dc25c8f470fda232c3f488870fce223c264807b20fe00247e38623002e443489090750b62165c22395331e5a182c23d852f169505be0b7845b2222005a0b7c00902de41d40bd801682df41dc83e81791fde16e40048fc7088e12c40b780172a6614bc0894179a0fa00247e38003000208540d980890042015c0c5907528324e3a0b7c597008e2244443850108ed0196264807b00123f1c023907d0006000475080ef040a1a4c9978017046e13c40bd883320ea48244a7806520ed01ee79280ed00a5019629d85dd117615a2029d07d20f200247e38f250082000c0298f5320f5014e83e8f25000214cc032856900123f1c020800309e2141c2818f9520ea12fc02940658d1e41f40048fc71e4a0104001807b0fce1fb444788cb00c641d425f8597129e05bc30440639e4a018c82e800300021d142b0873720de420407b831128261fbc42d883d06723e54176949880c7002400080630abe158403284811fc6008c78340f3a0ba0bd48378745002d019628685690c72120202ac4551df2177200ec4b514d641da00bd07b01e600247e38047000641f402a90750976165c850801d0fee005c17c4055a0fa41ec07980091f8e011c02a845300ca41e427a851f01421ff44598555018b1a44bc2907e80cb29ac02ad07d20f603cc0048fc7008e02740019077096a148403284f109ea41e404d8455035e40a406280550a122d749059053203e16a430681791e4a020c144417988aa122202ad07b20ee148483e84b5000641fc34895bf0aae3c9445583b31fde3bac02a40c5a0f641f483b852100123f1c02384b500ca13d483c8455035e40a4001817920fe175c34895bf1e4a06cc0624179a0fa41dc29080091f8e011c25a806509ea41e422a81af205213c407980010a7a142490590532df2100410c896b0dd20c248ed905d248641b48b78179035906be29080091f8e011c25a806509ea41e427880f300061a5c7b788b1106a08dc4238205203e2d7483f41ad9e4a4174001893d20dd069e0048f43131d05e64c78f9501e6069c22a90770a4200247e3800100ae022424184f120fa05e40d990291e1a491479f41798b6241dc04d8009000600047f785d70e82070c29e8401061207f4a44820d203e41cc0bc89c2834f41dc0d2c4b520f9020e0048fc702361f9c3f4882324260744000820b041241fc839853d236a42640414055842a06cc02a8f1c834700247e397e1102e484c27c8f0c82e300247e3811b000641f40b8930d1e4a05ec83a41a180123f1c41392d28333000c192833120de0574839417b88aa015c78b417180123f1c0ff89d320f605c407a880d0ffe41fc83a9387221a41dc30684b90ca105c60ff80091f8e046c7f781711e4a03d470287ff104e41d40e881778c1a44320b8c2290012070c7f78fc70236000c9579075261a202c40a91d5065a05be83b85b13001057607d92a08263253c8e3930c8023000c000932d084a0cdc7ca823d05da0044193882e825b16d483e412789e213d4241805d1f29047600195bf20f9045e00182230432) (q (ReplayFast.packedGroup 6 0x1ec80f821b012e03d40048fc70082007483c800b0a52081404980030002497c18480e90a724204188874520dd01ee79280091f8e007483c91a10015004600e9079001614a40048fc720fa1a4c03d801111b6407a008c09700fe002c83e8693003a41e429482050126000c000806d05860b2482e906f01f600448eb907306224b3c840407b8b6216d4025c9d720ed00567ca906f069e4b8a005c229003a41e40048fc720fe41f400585270a5641dc840804b002a3c94020881f0fce205403d9075270e114c7f7802d2fc101ee114907f003a41e4005852720ee14ac840804b20fa00247e380151e4a010440f87ed106a1fa444380c70a3a00042cb844908ee13dc2658f950ca2025480f821f033203a200ac22920fe007483c800b0a4e41dc28f907b0012005483a932900cb00247e3907d0b2e08a400e907900063fbc0e181192a52028c7ca404ba0fa0024000826f1e4a51c4a9085d1004a070c044401580ca4aba005d07d20fe08a400a9081001609bc792804b20f6005c03d8f9480970054840907d001609bc79280c1010641cc101907f0452007483c8093001200040259075255e070c11193871f8a41dc836831500da48e442d82c305924174787906e80970054840907d001609bc792907f003a41e42589077013e51c47ca85b10ba2068c7f7400b802a42040419073040641f483f801d20f2024c0048fc70002002c792804101ea207c07987ed061e0c5441a906f1f8a012c08b821f1f2a1a5c80f82fb20f61ffc971907480170054840808320e6030400580ed061e0142005d07d20fe08a400e907900123f1c005806d20ee044c83d80171f2a02fc83a859709e602e2089c06d20ee01a47f785d120fa00247e39387221641d4a9385971415030607e80fb018103b600a9081010641cc83e8203003a41e404988eb105e000c0ae8fbd018341bc39f907a8097080c001801702ba012a00ac08320e6080c83e907f0452007483c809300123f1c0018711063a005483a80c11f2a011c077801701da03cc79292af03864e1c83b806d089a478c9d382b3105e057483740f380ce044a076c0091f8e03047ca80ef002a41d40419073063a080c83e907f003a41e404980ed1e4a019c25c920d20ee38149c38fee81db03047ca80091f8e03bc00a9075010641cc18e820320fe08a400e90790126000402b808903864e1c83b806d1002484c16180f325d5030600a907520fa41fc11480011d4203040988f2500f603b2098c05d098212e483d90770a1e1262060c08320e60c74101907d003a41e404980091f8e03047928067008203d4089d1bb103d030600a9075010641cc18e907d20fe08a400480011d4202fc83b806d018203b683d85370a1e445c2b440c18406007483c809300064c2a05fd3870bc500560419073063a080c83e801d20f2024c0048fc70006165c04e8f25002a002c03690770146027c7ca40b9803a41e422480091f8e013c00184772886222a051c4f71e41005600e9079012641f4041907304060c7404e8f2500123f1c00a84b120ee027c7ca80ef09ee3a34400409fa0fe08a400495292652269a00ac01d20f2024c83e808320e6080c18e809d1e4a005407d8051859241ba00ac01d20f2024c101831d013a3c9422480091f8e165c0278003241a20049d3880f11124844417847709e213dc7ca805124e60bb40ae930d20de0054a3f881d20d9027603384bf01ea46ec0514083a0fa41fc114801d20f200247e38001044a020c29b916120da027483a804f0b2e112404f8f250392019c25f80f501461fa490f888708ee13dc7ca8095201242045a481ff0402407c7f7812b02ca4d5204fc0091f8e41f404e90750b2e41fc00e90790006000404f90811dc640247ca809709ee3c8408d901e813f002404e907f044a0004041853722c208a404f91091fcd027e00e907920da1bbc83a80011d4241bc161905d2876214445480c109e223b42b4409da0fe020c04e8f25044a000429b916120da0b0c164905d20de044c07d801d28ba41e204ed07f044a0004041853722c241b483e801d20f2024c0048fc7000603d404e84b904de41dc84089d7270e0c5c2d896b91fdd027607a80091f8e010483f82250002020c29b916120da41f440f87e9242602747ca809f045a0bcc15e906e813b1f9c9118225000214dc8b0906d003a02549719009169e0bb4a71830905ad020e83e80091f8e000c83d869701063c9402095be8107007483c907f20f603f483e80171f2a08a403d808320ee01dc0008095201202741599031241222bc7b7409d8452005c7ca907f20f603f483e807b010641dc0368051000202548049081003a41e4049906f067648244a285b10752179434194b725d1020e000809520124204112801d20f215048b0906d153a1a1c83a407ba0fa002425d84b52a5241d483b8065a70e070a02ac9212396214a029c8a3129218341d48682807b4a6c341401d801201947ca805300a2007401e90750a16015201ec01d08b614ec03d901f007a41fc10580091f8e046c0328f9520fa000c2cb930d1016204c41188cd03a21834273850720f612ec34886090b62129200ec03d20fe41f483b85b500a600247e3807b203e046c0328f95000604c483a81a702f641ec00e886480a700f483f80651f2a13247508f2500a6020c07b80f520f641bc9b99028807b) (ReplayFast.packedGroup 6 0x41f4a0c859716420084278824d09e64c6483d40218006002400b8fc720ea41f42cb8015003a41e4010907f08923c94020800b205211dc442888d11061fc44938f4700a2407a010c01f002e41d400a8f25002200247e380030ba2172c0e2907d0b56165c25f8b20803f00440059029003e12b422e802120f600e4012907f0d4e020a01cc01720ea0054792802d897e41f2012c0091f8e0054792804100060204432801d20f214a4012801720ea1124005902900061f9c44184cf0c1a195c1d48291049a2cba012c02120f600440008ea100fd008600e9079002e41d400a8f25000612f43e180a50fce1fa4347888300a60ea44a4916920fd007e00b9075002a3c94008801d20f2000c29a854120f641fc25e87c3014a21943f38647076d005e0048fc7002a3c9402080110006114c00b85b113ae12b483d851d0a8241fc01c907c802f00b40128021002e41ec00e90790022114c00a8f25000641f4260804720fe1a44693801f1649011e00b907b002a3c9483e84c1005a00940088453003a41e400480030ba2172c0e28b1f0896049a016c0151e4a005c83d80f9003a41e400892f7210214ac22980091f8e010400184f120fa130403e87f1116603142a84025802e41ec00a8f2500922192010c68f002a3c9400b907b003a41e400892f7210214ac0048fc70082047200bc0150022000400b80632631005e7508001002200847ca89d70a6a002c814800909e2005c7c2801502150086287807a803f46040934015a0fa004400f8453001640a40008057011206cc7f7802d00123f1c08c801d20f2005483d851f0126000c97b82c30592420482e906f062203fc8f6945d041e0834836907f20e615048da401f80123f1c83a804f003a41e4224801520f613cc83e8597097611dc4458811001640a4001801f164206cc7f781192619007e83a801d20f2005483d907d097600247e3804f0b2e439c30684f30022506443691f701d6349a00bc95727f24a2200ac011001640a40008ea1002a0934aae9318802b00440008089004a4dc2008c00b205241dc008817920ee3c9403280091f8e010400a801d20f241dc0018932802b005479285b1001640a40089077001241f425c85b520fe01b401092c90322093400b91f10105005e00f800b2052004410a8017008e3e5483d805d009641d2036d07720fa16d483f80151e4a16c40059029002208540048ea100da09340c788cf0896179a036d07720fa12e4005902900220854041900f002204bc0048fc70082002c8148215003a41e483b844d00da024c00191f1002e3e5404a81e3008e407c83d811b01f2012c03e90750fce115c3e8825d0075020e558907c80a3078c7ca4047af2e10748084017801640a40088215003a41e483b844d0a4e000c00080171e8e14dc89097970fce46d430687b91106538c26940158b62002c8148011042a41dc75081b3031e101478e907d0b6a41fc3548f69002e51147ca4011a0ee3fbc7ff801100123f1c7f78119003a41e483b844d0a4e01b400590290126005440b88a324263d5426886e900a241fc307901f03c63e5402380a101e2029c3ea906f05da097416896a120d901467f78011002a205c9098051013a020c80f409d801640a40048fc7012e078c9328f9520de011c07880a08107000c8494051a0ee007483c844d0a4e004400a8817114613443759080802b007483c90771fde00442268527002a00247e3811900da024c0018ea5065a248c83f901f20e60b0c82e804d00a2134445287d704c2163a028c001012e402400e83e329c500567f79077003a41e40048fc700063c940208051010600544a240839e4a41dc032c4b920f901467f78fff20ed012e00e907900061f0c07c87f11166281a00ac895105644cc3f885b32f1d00467f7801120f613c483b800b205200040258f9500ca3c94037907f041e0054078805080df1a9cb844015a0fa16e40048fc70232007483c85270126000c00a91ec80cb007483c8003018641f2025cfef002241ec00590291d4224ea008c4f100123f1c08c801d20f241dc226806d001640a40498003000213d42798f9520ea52640f1901f040e004407f906f05f60bfc83e906d20ba16e489a82612635004610380091f8e046483b800b2052007483c8011102e206441288f103a20c24307907f0432437c2a2908106220c5c83782fb20d9004610380091f8e41dc0018fff2f1d002e001800b040a004483d80fd0d2a08dc419804b0022005c7ca806520ea01bc278805d093101be008800b20f61a5407e801d20f214a41028003052d012e008907b20ee069400e9079089a4824008907b0096218a032c011001641ec34a801d20f214a4102800309e6019425d907c80cb03f42a893111161004600a801d20f2004483a800b0a520814114809300123f1c0008ea120fa165c04e8f2500de407c04b8065043629cc04184b120ee14d4074809f02523c9c352409f9d4218f498b4083801641f43498645045234d431e936680ff13c403dc8ed263101be08d860f12a2433449b404b825a002a00ac7450e6e01ba008c0111fde00247e3800b00965f8440c88330006005405e8a830d1e007483c800103463e5428792e30ad20d3c29c806e802b002c0088fef009600247e38119003a41e429482050126000c8f6828301de0052025c5b10b82012a008c0111e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x384595870d1e022b52073c3a9165e0384595895510de244c4778861001e00b438686e115aa1c2c1c08aff05c62c7c3a9835f2a7a593436c930908ce421a070c70500b5037e30185fd002903763bc8791123623a4a23965d0c9e34cc38e871b2da21a62069c6410afe52dca0081db01a61154b7c925b2e09034ea10813880f701ec98f40c78ef21b4a062c6410b5d030e36784dc80df044403740c18d020f3205fc3d50cc100c601a8030817b017406e40b9813227a205ac19307b1010e021925e815f19cc33e40a98b0e117a052d6bd07dd02862b794d90b3d016e6b1805b19ae0f5c60b80a11a6e5bccbb28b2680b7028469b8d6500b631e41b980a500a202a46a78d632dea21ba054c64500a22c34ac18d5680b7016c51080b5015e191451488e301523b843ad824504a21e3a05ac05b1aae02bc586805111c502be6b2805b1746555c17b800f2e82305a050cd6300b6028466b8d651436288450f877510de244448d891d21fe23a444080a509e201446a78bd91aae3fe458687110f5228a448683f107f22c7411485bb0745029602d88e28143016cb3688e280b7358c02d8cd706a61f346b280a11ac221bc48988d1070a34dc057875f016a19140528d570f9e3eb42038409247502d648890ff1aca46acb7a83f12ec6353a057c7cd070a34dc9db96310152353c9c68d28815323b40528d5681430d4c3e6880701421da49e187110582283488140a186a629ec40387cd157e0b040f1940c80b7028463c8a211aca0ea421183f51ac600ac17180a91aae5a4443280af162e2afca9e80d301ce1ca41a280830b92464c403805b0ece1d843668ff102be04acbcf40af884602846b1802b1aca31e43b4836d2786305c38894ad0b1102a61d484230056029e47680a385c61d7c12a8b168143101466b83731ac6028c96880a0814735946b187750f260284489891107e2234487f95350396028c3e58d571ac235944cf80511a9e2c3430a86eb1ff1028e05083f12a6a072c6b287750f26244c468899f014601448918d571a9e529469b40a59aca193c432864528062c32051cd650eea0dcc5108bd91a6e4f7c47697630146305c3ad8d4f22063f6c05093f50e2208a451488e301c62c9a051cd6506e61dd43c983f114425d8c05183e71a9e5bd469b80a510ca42dc71a8aa708b209e46de40a5863e3592051c3f11aca0dccbb18d4f0cae2194322863d0eea1f2c3cf937d17b21d7460b8d3727ea501459340a19aca440cad287110142355c5ec88ed0eb60d3c9e190e1133d02863228d652d222c34a018864813f313c012806d1891027645b88d1004100966258c05004a314462791f9122243fc04f8bfd0f4e41243888645013a00ac1718aa1278631242318767006650040a4409f813e520c1e5409f804a313c8fc891d1102244487f8c510efa301404e82ed135a26c404f910323564f64213871b0e3a485204fca05013900960128c230e163122012cc4f0eee1e4c48988ef013a26cc32180b718920d3c18386bd006609f4396878b0db21c1423383cb0e4a18741478025083e136487c409d96ea1c346244083868a077a040d1070eb61a7a03fc7790f222464479889f122623bc35e849718c243bc36c8f6b1522131203ec4651fe101ee02883a480cb1c343828ae28073003c016cafb15ee3f2c569802d15fa00e4577402d80da2bac01695a51fb60194322822915e6192c57a8ee115dd01960368aeb005a0194ad287110c8a49ac577406d880a0a8a032cafb15d600b4881406397d605940154057801e306a029c4090881014602880530f9604e2029c05300ae18d426f8ec716021c843d587010dfe057c0ee87670e52154c98486270152037a02bc05300a2076c8ad875f07d9014e02984df0c6a015cafb84d7013201443cf875f2ce20fa483082e52612018c3dc857680c718d402984df00a2015c3cf95f709ae1d7cb3882e50132418498492770aed015e311879f0ee213b2029d3b70eba58f2028c63500a2015c9cc8053067a1b241a78063060e0c0405782db1f8a4c243a4406380ae18d4029879f067a1b2444e91232732014413e806305b60bf45e24063869e1d7c364864506060f9c05783f120121d242a385610aba05945f5867f00563dfc0158b810f0a0e2c5aa95591252313c74a8cb880a7015c31a87c50f963acc3cc80b700a5015e02884db09ae188c04d863528423d6c10c90f909165394136890505b600ec984814f0269014631a8a4300a218d4ae78a430c4e1d742c58053016a2172029c63527323cc41e181df2611014644e804f801e13b2025c1db0c6e2594af187150f8a1d7c1a7867b16f25d8c33f903712ee1d22024c6752805011e11986dd0d4101062b783c4807301043c5872d007225341478543079500e601c804195f600cc57b40398e720ccc3e280391ebe546457a8afb15d60fc4b6482a080731e2c4a68f7526d24a02016c3f107ea20e457440258e5a5f8c20f8150804315bc0b9401fade6375200ec77701c21b9200bc0b1060500566e38dcb002200cc3858d74802349c46e5840519e600445e08a6111c20b8c41c8dcd07e221bc881891d0e22220437f84271b8e0ccc3858a7b1aea02bc37640118e1a371a005c63710b100261f98b3c80071ddc3c24001802a3c9400b9075005a007c00b90750022002c814801d20f200247e380030002) (q (ReplayFast.packedGroup 6 0x64648988d1026a01b43e6808f01262a249d5838514cd05e609a89fb032200cc0bc4191833227ec3e5863d0116064438689750f3e0ae43ad834f13ba29ec9e080ab02c9066609a819113f6008c3868975011628520c8ca030e0a27ea0c7c70d00b5062e32390f50aea1e0c24b85e9118505be00789a4826b04d40b7808b011e023404880b7156a1c1456582e30dea3e2c38b939a831312ac3e28a31220d061e0ed86cb0afe03544f186792285060631b81f70c9a0864319417d957e0b8c1bd83eb083601f20bcc70b13dd04d64cb870d156904160ed86370116023c049808d01221f349fd8b790ebe39f47408e630a7a04d449f8105020e25820b7ca550e162ad20a8c231158d008e385870d008e19043b7803300462ecc0b786451f3e2ec4325815082df1c34151803300462df4023877b0f26244487f8b870c821dbc824815192ca2eea011c0470c821dbc01987d305461e7c0a8940f1fda008c0adc15b1816271c37a415b85c61f94342821d0dfd05463b3857f0b021a2a023c0330fa61c340bc8047002a1c2c5d98d2702fa360409681511b39011e385816f02f200cc386815b15b6011c5cc415b82de130c0bc856f02fa00cc3e9870d02b611c426187510bee1e5c48988ef0db209f478087d282b72ebc5d88b6902b505ee5b8800b184105be01987d30e1a1c2c641817b04fa1b840b7417b9e022eb20bcc03305461c340bc85f300661f4c151870b170e333c261856f001633820bcc2a300661c2c671416da77e05b487a41738e16337a0b7c00f183d05b60e584c90d0901060058ce10c9601043b496f4808f00cc3e982a30bee465448989111236234487f88e9008e322c4e689cf001632147fc94a5251e2b1c862871d04121532023c7d30bee44043889193232a244487f90490ca6191448d88e91dde0fd4be5891d110200cca358047276208a4199831102c628f451d91fe82c718dc170934d0bbd056e5dd8b7d175a0fd42fb89250c8a192ca018bb082b30db41a041518066321c1fa870d147e29046cb95f32b4a440c48e85310e3a220421392151fb504b65b484aa8257509c36c40c78bd6465448d88e90c9e5a5c48888c12cba249418e85c3018e53a408ac48f114d03be4b4930881ab15fc36581db0556278c8fe40d381a621f205ac6432cee146c059816e80a702241e883590f9a3d3400d805301de0b2c16082b5016a11040a2969301024a244ee87690eb60fa40f29316816b533c0c98aa300361ba47a68423085e101c2049309016a03541f18114816b064c0838a250256016405a4115832607cc9778493170a09941d792a9211d03be39b805281ab108c0c980ef09262e1442490331fea066c79740538036533c7a6800f01120f441ac87cd0326014c3a480ef05961ca439380d5085e2fac05a811500b2079c1c440d58f9a05144e4405381120d643e68099003625a43a4872700a610bc12189c880a70224a67819300361c9c165896906b20f443e6844100a60f8c8b090ab090204b448b913901aa56740ad412d80b60a8c55240efa25e04b2044c1932f6e02240a8840506b21f3421194cf220e03bc2408aa3217251cc28982a300b505469168409080e471420283590f9a108c0888f4d299e10f498484810a6a2a8c85c85130546016c077839e828725ac0b640ef85860adc55195292f8d02263b78aa31d8100367a1857d281e19048c0800d13c602240b1814f026e3d2405494cf17b21b240768143005603bc0a8807508a65a540ac87652e3229fa0a1c6c9084205e40a840ef81c2336c6b88d5d18fe284c60d4089a26e022408081f6801b0d3c7a1816303ce3d2418183850f96003449a82e309d900367a181e7060e05840a7809702ee0c0ca6780a9070a3d24176800d08421cd437d400da30203b43e583e302c2053c04b803b03c2079c89786410ede0f94162800d0e6a00ac07680ef0286402c823839d02f5050e0158b8101da266c36f8173207e0b0c98b8453028505ce03580ed040605ec7fb9003073a0b0c98b80930a5605ca0bdcc6d160e08c465c40ef80d63ff47d290af212a40ec8598201011a03bc186923682f31154138417791320c1a0b8c70b1c21054601d91fd262902a6054857d0c8257c43b7878d06e644ac0a8895b216e20fc93640a986e602a40a8834f06021e342be876f216e525c36892db0b5502a60b88373216e3f341b981710f1a1dbc0544173a6c647fc18683111fe505c6a5a83730f1a15f43b7818726da018496d84850076525c504415186e605420b7c09b12f5057ea9488410111057607b830d227e1ac20a8cf430f1a053c1a7857d0ede52e40b0844281eb1f241ab9692801303d43c4911300121cc414f41458486110209acbeb07d104c62368946825f121c02e8306825b0fb44c483ea81ab034406a84a7031104ae89792ed03124b340f9412997c23872093cf091ec217047ab411d89820dba08bc11717b218c41aa4117822e18042f58864822f28bc38281168237016c3008116823307ec2ad4117acc6016a089c7c70ce60e3c35a410b8e5603a43de83230e9103f602287ae81eb035406d872f001103ce0eb8717220e1084934821d0df903c61d68f3681db003c1ee40eba32e04dc038827d0b25039e383870516661ba4382805116ae192c4379025122a1bacaa48fcf167e0dcca67802a81c3016c59680e704fa) (ReplayFast.packedGroup 6 0x1e4c3bb877910de37f409487930eee21bc71887930eee1e5c4378d6b0bf61c346ed80a917e904a609487970f261ddc3b99369034e2be433688a1029a0ea4ac18da726a504a63cb81290f261ddc1c84129825206b4054879710de06bc3008f7d00b506be1398e22835b1e5c4378cc482531e5c09481ad002a17ec1d441ad8f2e21bc2fb8601073504a63cb81290c020ea2094c0a90f261ddc09441a7822e1c94a58828b0ce104d654b898681bb04d421b4007800e037202ac00700a906960038b6c8087001c02141a1800e4d920ccc00723ad064600388fe831b001c8bb4121800e04820bcc007252505be0038fd28297001ca894145800e47b209ac0070fa9032e00380ca824b001c9064105800e48e207ec0070fad030e00391fe8127001c8f2407580ea3b02038c0710186024c07e828117b23c041d48bab17361dd438593f517321a045cf40fd8126003c5ec81930e1630345da85610249024e038800f17b23f2c1408705174e0d3c38590e11a5901c65ec80c303260ea40078093183a303c227870b181a01c45788051182501c6007813700e22ed2049c00f0e1a03f443789130126567c09f8a0f142a2e6a07ec193075234f42ff813f234d030e5ec827d0752003c06189c112261c345b796d71735030e17688ed069e438424082c1055e0b0c7278ead1d7603f400040939f961c14acf813f17b234e2047cb8d15ba2f52046c3590289022e5df870d1b7d01fe3868c42803b3554045808d072e023c6868e13003a01fc3858dc508ce364c0ab886c811b023c686808b011a384a047d7650117024c686808f04fa384c3868bdd0696122c045408f9c36024c686800f188e023c4db84051965024e0498e1b001e2d64623808f0186382c082827d0f2e469caba8913026e1d4c4778a7308ce1b647094105811e384c386879717ba247438588811b2628acb7740c397b2024e70d800f16b2311cb798dc4812304fc4ff408f9c26023c5ac86071c35023e0478e1b152617ec30085ef1b8a382c6f480bf0295023e70d808d05463432046c01d011a371203fc01d1b8a32cc70d870d17ba02a46f485ef0326023c659801d1b8a386c3868bdd015237a403f8e14811f00746e28397011b386c386802303f62f7200ece1b003a022e3858d92803b022c705870d0bee2f743cb80b7122649044778861116e1d343aa801d188e03ac36b9218803b022c3868bdd1c1602dc21180330bee1e5c92087051c3239446f4856b0c861644549937d079e0dac61886cf0d9a0072045c5910e1a06345ee4075827a39b202fc05f221d01ce03986c316d501ce3ed8b6500e60b8c42b4073ac8221c2031c09d143223949f7401d816e190c94880730726594428d895f0d5a4b12003c135000e244c08240078332003c00e800712e61c344dc401d800e05bc468817900c6108c09a800f17b20094006800b135205b44d54007800e068400e870d0e1625e200ec98b0e1e291a003c1a106fa05bc0bc808d0122001c00e847f13a20a4c60582c11f3100760b78861000e09f41c3813707021d540d0887d0039001e0b7863f02f20684430800708fe466c03a84df003b23440478093003901d631f886108fe466c468808f0126161402c887d003b064438686171305001e0b7807502de030c00e863f011605e400382e91e0d00760458179000e0ba492340078ea6001c045801d248d001e3a9863f0116001c0d2850b003a47aa0d2c0930122417c1bf8fc8800f02340488f9106fe001a00ec13502f2022c01a8b090d9e212c14a89430e220072061c16f122243fc0bc808b034a1d9c2c18c7110960ba438880c302f2018c09a803313b21e9c3c38aba834b05bc4308383026e4c820d1c76b06be0e0c09b81b7094647f20d0c063123a2204430817901160b8c0d08717163205e4031827d070e0e0409b835f27820fc42148229286506860bc80630846002c031816f123a22044308179034209f4562876b06be1da41c187eb209906860bc886102de04d400688d107021d540c8870b147228f40b68bd91481064604780930c2e2a220b7c179011606840c881a51466227453381a5034228cc0c8891d110229740b788d110c2023c04981a304fa51f41c041a5834206440bc808d0122069417180b729ca0b1c7cc41a58126023c46893ab02f2018c211800b1479068e0bc813500c62c140194191834606440d1870d12f2024c04788d12756260c060817883472344047809314ce291c9d580511511068638581a10e1e262a0d0ca670126023c46893ab02f2018c211800b15110646386897c82f305e40c881a10e16293a0d0c70502f106460bc870502f204d40318423005606443868a9f132606843cb891311a2068c53880a900a22a020d1c13502f206443868993153e06843cb891311a2023c04993ab00a22a3a0d0c13500c6108c01581170bee02a45384191826a0684489886f03222b3a0d0c8d10c76023c0498051151e277c9d5876f14e105e655781a1026a068c47c891502f1068e0d0894301260244a288aba8343250c0cc891311ee04d403184230056024c0488aaf0d8a105c97386f08333041409a4191826a1e5c08b808b0b3905e64378aba80c704d40318105abe6250a031c17903221f3409a808b011e024c046809100a218dc0ed93fb1cc62de4082875f1d0239f429e86cb2ec640bc03182fd28d9))) (q (ReplayFast.packedGroup 6 0x1dbc0028074812f0b1c72787451d7e015c2608ec0810f17e4031c64b00c501c6325856f13e9016e05580b110720dcc0b28abf237e075c210405780ae021c04b805b0fa601c44cf409780b6021c02b809714461c146ad87d3001e0f2c2788129122622dc43088ef016e028469c9217022655ba050c3a91ade289c3e980a910ca001c6b340979396021e02d83a900ae025c1518087014600cc47140078bd6001a04bc057031e025c05080e125b2043a089c59501d5043e02b8129123623a448988d1116e0ea45d58b9b06e22e8409c8b9f01eb15bc3258a5881c3015c1d480e100b503be36480b70ede190c07780c5269605da077d673050a1862070c129122243fc0368373079a009c05383f1082a104c984817f2ce602e4b208bab17422e948628b9e814f0fa41f3816b03a603ba050c057031e016c1d4806d264e009c50a4097801e01c447180958d922852038c05b00e23eec0704057954a015c5168a151281015e02b80f518fe0ea46b88781012a354c1be8361012e029c69d856f0fb222d4bb280e1140253040508d5d09de144a07ac05b0d7a2e02053c0970f9a3c6c02d409798fe0ea46b88cdb154a016c04a8d53012e357432597410e0a09f47808d6c812f2a941d4805b0e0a029c6b6409580a2239a043c05b010323b4011407d86f2498a025c2e300fa0c1453d834d051a012c342809b02f9012e171807d060a0a3453d834d012e012a03ec095015602c40be804b83ae074c03e40478012012c07a80af011a2e4c3e287250f76187411294b1010e011c3219107051e0204056875b021e1e1c1f181f6808f0024043804701ea02343e287250f76191430e83f1274224243c9891b11d21ccc2fb86990a8e0f1c19982a125e502be005818880972b9402540658bf6069a025c0af00ca021c00487c50096105c5ce976082172f6c5f340af810e006a032c00f015e580cb0c96f300ca4b72057c72d015e042c71d923f05820da2085c0af001e021c004936f0e5a0d3c3e28087011a0b0416587f509160c1c2188107056102be007808700124dbc014872d1c7648fc1b482af04b1021e046810b02261cb47ba808d26d218f400783690d92265485880e9015e4d34b7180ab150a021c0b3410ba6d218f43e386c101ea2be4392861d2962042c3dd81490ce60f8c5db825113aa46f2089c113299223d2089c72d1eea02349b4899501d2044c57295ec82271cb47ba86c10d7e1d0a085c63b0f8e1c942b0923302260d6c08540f5801200aa046d7d300430234010800901ea1dcc3ca89130f16011c3c48db511a2005401587610e4a1bec26490f50e2a36fa07ac08d00421e2c02380f5023e1e243b98795122622dc38a8d8d1eb20ea208fc78b001200ac3b987951226234408f87890ec2003c09a8c390e4a16f209ac56f0ee64fd43c587890ec21c9437d84c90c2e184487a86451946424c95e83612e7d047e30680090056062439940f58eb2591a010c02101ea1d649ea40f581ea2e0404687890ec207b439286fb094a12041d4851315d903d63c494e11b11008607a8b81011a1e2c3c487731302008408f8db919520d8409a94db0d7a37da09acd8908e637da08fc021170202343c58773023e327465c8cb1191e191c4638c7e823f00840aa90bb170203d409a811f02ab384409a80f506c200843c4898117021dcc3b0864702aa1c9437d84c903160ea20aac7ad038a4daa09ac0f500421e244c08b81011a1dcc00a8d9b026a1af4710413586c2408ca6d40218f12260407a8b81011a1e2c3b98135038a070c0aa8015197238847048021228e2f920e1c9811b7232a46f38df706c258843ab94db10be22d446a84670b3604dc42a976882ab2e0409a81c50f16070c0aa41c58d7a1b1471941c381ea0d843c4898117025d5445e83a921a2370c9ff8e10826b04d43c4898101ea2e04046878b0ee61d84392878707521bec87b84c9094a072424b81c52112439465c81c31c4107266548df706c242d20e2c497031645d48448e111962070e36d847106c2536a09ac0f517021e2c3c480151b7232746e18dd3023f0d8435e90d10751008665c88fb2eaa234c45e802081eb003c62b800f1322003c62b8fcb0ec24f12046c78925d100263e4800908220232004c349039e006c07a86430f921e7c3ac91590692070c20596bb026a071412787c9001211945918b3881eb073c08f83490386102cb5d866701ea002208fc789023e0a8c1a497650632003c3b981c30f921e5448888c10e662b5c1c281c92de624220e7c349048d07265ff8c43187245745a641358f7e15143de411f8252246c47494b30c8a047c20687c91e960f4449c843f076204d411485790f821a6a097d651025d071622096bb1a5d070e36081c306ba006a0e1c40b0f920d2c2208f112d7624e461386770d82003c2f0940105460c648be8791122621841148645280e027c5ad80152e8e32d20a2c20f028901ee028807b09da404c26a906129aa35320d9cdf303660d3c3858d85016e1c1453d8dfa82f31e9c824853107ea0d8444088670fc6109c2149017229a03ec102817883672f3c3868df2820b03fc2918104835b33d40d981ad004633ea0d9d30f19f657ac094870b1222337487f81ad002a33dc572883900a233f41f890c519e106b667a95eb069e1c2c8708cdc834f180400a414d880621d408241298252) (q (ReplayFast.packedGroup 6 0x2400e806d080a0d0c6568c4304fa21bc48988612916003c03a8c4280ff0004b18881a80eb5d94a678b57027e36fa037c06f02e23642037ce1114da4b644bf406980020e3405b88ed0c86121c8fe8069038201ec1e1817680d30e346de848680cf0dcc0b283e707d20b9c0e980e880bf11c402b405981f6030a029c0012209011603f8b7280871f14891403f801e301a01ec00f18b1004e1b083f50ef62f2c1d096db0d261f8ca7e4005801e2ffa000c04300ae011401e8013012e1dbc7618ead0622016475f80011d7a12c475d82c309023a5c27890830145000600980591d7e04340298057007e14d475d82c322da025c7568e9700260adc000825f032600f43ad87590ebe1dbc3ae85b12362001403a8e750bb206e4189921d1d7208948b086fd06023aa401582ef17da11c45e3405980ae011425a84bb1d7a00fc75d4053808a004c3ce87990ede2a8c2f385b10d7201d2022c01305963b0201ec03d00870b2c009403f80261dbcad9403d8e6e3afc760803f007a3af201fd2f71d7612ec02b403d896a015a009c05300264ca40214013807e00f402b80130972130402f85611da5010e0299437007a015c00984bf0ede00fc0228561090239dc02986a71d16080405587371da20c440cf80f70a821d642d886631f723b24295816f00863a8c1578e98808b025c3cc8058807f00f402b80130972014c04b87590f321dbc3ae92e9007e176c02280598e924bdc74740458eb200f43b792e90eba014c02b8013097200fc2ed8495154601140379319038e041c38680592769011601e805700261d643b792e90eba014c25c803f0bb614dc08784bf008a1a1c7374045807a015c0098053097200fc25f87590ede4ba43ae85db092a1c349da80452b0e019c75d403f821e1dbc55192e90ba239c40d88ebc802700f401f80131c8604d40348561021e39040d88e4e80d3004c721803d00ae014c3b784811ca612c49948e54802700f402b805302d2004c72984b11caa50dc04b8e4d007e00f40b487371cbe0c4403480530a6e1d64049868f0d4e198c2b08e471f7203ec0ce82011cae14ac0cc4093807a015c0b480131ca6393c3b7849500ca21cc38693b500cf02dc02cc0972279011604b805928c5004e01f803d0eb21dbc3ae84810ac24ba408785db0026390201fc03d00ae025c3cc87491cb212d425d8e5525ee394a01ece5b00a6025c3b7803d007e3ad476684812aca114c9c384f11cce11acb288e7b1ce6044c74e403f812e3ad401e8a6b00a600f402b84bd1db600fc39b8edf1db214ac22484670f3a146407b80670ba239ec18880451d820b0415a8e9d1d4e024c12f8e910e46078c7414067a86e014a01fc057097a014c01e854100ce19143ac806f22da3a4439b85d11dbe39ec188819b040200fc34786631f723b6429581a4807f1dbc0548872807b015c3b7803d007d02a67b2865a80bf015c3b7803f8902017a01ec05700be3b5402b84b709e2014c04b879d0eb21d7476d8eb50a6e1584281850f01ee3b64733803f015200f42ed8fbf0c1a2d447aa40a98e6e159402985370eb21d7c3cc867f0f79014e3ce87590f321dbc3ae80e10162015c06f80530baa017c24085030a1e13c42b0862725d23b5476c8e670a5a113439b87bb037a1c3448087f311061c14268405f9c4a12ca029c11f01be015c08480b101c21e743cc876f0a6a014c34785610ace1acc240805f097e45b43cc879d0d661d643b787710eba16c42ec813d036a39bcace913880bf1cdc07b80670eb21d7476f83110a6245b42d885d9036a03c476282110f464dd4065405381c245b408f80e10162017c39b810901523b7c1888ecd008a037c29a913908b62d8401b875901ee019c3ce876f0ee21d742ec82c1056a3a74753812f244a5674762821100aa030c4c680431d220bb47338053042a2e22097c193036a06441028e908153015c3ac876f0eba12fc55192e9021e17640d88e6e80bf047c05880e1012e1e743b784810a1e114c4eb84f129a211acb28812f02aa02a47338e732106017c1848b531d21055674e810f1cd5047e02b80b101c2151c04b876f1d6a12e40558eb10902114c7c2896f0ac204bc05440df9dba025c75b8057016203843b784bf09723b3c76b84810a1e3e1427885611cd2037c74f410981c202c404b8ead0ede3b0402b84bf09723aec75e84811f0a13c42b080a31d2e037e06f8108821f1dbc087411385ea065a058c79d0eb21e643b7875d1cba044c7218e5b0bb216dc08f813d1c824ba405886b28227044c72d8135812e39343b78771023e16c409e8e4102465c8ca2a8e3f060e392417a85f100ad047e3b785e68227393c3ce87990ede06d40d88e5b0d663904087c13d0b624ba2070c11301c23b6c02b80970f321d2408f80e10eb21d7425e810f1d99047e07080970f321d24a388e5b1662015a089ce5b01c31e643ce87590ede1d7435780e102d2176497440e1812e044c0708a5b01fe3932089ce590f321e7435780970e921d643b7875d00ae4ba4747810fa5ee1752070c7990f3a1abc0708e5d022622c441a8e431c9e043c0da81b11c8e390410289d282271a44291876f0aae155426084bb09e22d7a087c76f154503862608056816306ec72740ab812e393425f8eae8153015c3b780651259028e75d850f1cc902862708438812f0b2404b40058b62) (ReplayFast.packedGroup 6 0x2dfc05d8ca30bde099c48888c10e1e3224028801329d232ea05dc05700120014660802b00b232d43008a5f123623a465a8cc113b646040c38b0302a2004a02cc0010d46001201cc00100120014006803f0162244487f80391982328c02c88ed1969016601592312cba0fc4525403f801a015c06481fb023500e6002800d19560024007802b007e1e4c48890ff0016004c02c8c59007230e202cc6e104ae1f7a01fc005001200ac1c2800f07e20fd49e08c590ed60de41bd943102b6413201cc657231900160048057000a003c0c98047007e06b46038059000217ec058891b11d2244487f89131a3600ac01c8b910e1e339432180c100262b1c4ef8d0e80b317ec058891b11d2244487f891311a222dc6348fdd028204ec09b89b71a3627e411495530072004c5c8865504fe11a407e80cb106602ea01fc193008e00fc4da8bff18b230bc1fa85fb2bfa51ac49291b91222247432282050a6243fc44093b101f60c440cc962f0c9630e4a018012807f00040c98047005600fc02c80b11226244448d891d116e234487f886911d203846608c9716fe1c3c64488ed00a2190c65a8013158e08a411c40e191a222dc02386e90ef60d847ee89b715a201340458dd517de04ec387827f1b4a0304009856f0caa11a407e82f7104e229492a92d327561144309408b9fba26dc02683610ef62b4444095a322020fd449294a902f24ec48a685310622081436d829901f6049409091a480b3000402c403f800200fc02cc8ed00c900fe17680470162244c488891d21fe21a44408039192e298c6ea83612f0605e49d887a72b4641248a6820f05361c6c02c4039916e00ac005801305c615bc776809d1b4a3224154874b23490016023800900ae4d4c03f803d0012015c9a9807f0072002402b935300fe0014004805726a601fc02380b1122243fc045803f2b46412411482310c8a003c0128b770e1e3b84612403f8012015c9a9807f007d022e004805726a601fc01f80010012015c9a9807f008e02c448e8881122243fc48988b700564ec43d395a320920ccc3888229046219148c981630026084c32a809d11da196a03fc04701622444434891310c201fc07082ed01d6022c64b935d035903ae058891d1102244443490ff1606258c53b8b1520925b6c9d8830d03410386023807f0162244c430891d110203845818a7715c2584458a40e1808e02c448e8881122221a44898861011606b464b9783218606548bd408b808e02c4048891280ff011c075400980ae01fc0459765299e0a8c00480e101d733045b393611ba9038615180e115c21c3c0518b3281c31dd41519353001202c4489891b11d2244487f88d101be004c9fa8c9714c63f7405580cb0029037e000977e8197192cbe58ff9251e2b1cb4b83fd07f63bbc2a7818d019622a441492d32816184c375857b09a102c68ca96ae8157000458d408b8116028e321800127f5022e02b807f01260024151808b1982388c6d2877b0c02152c3ca9153122622dcbb286451b4a015c5b381311baa003453481bc8117000403f809305461dd43e69765276e56dc0098795122243fc460808b196a2d6c9fa8bd1002a00346f54093800223b203fc35907ae0a8c02b809318a646b448988b700fd024e3038601005a3d1404f408b80021f341a98a4d276e004a03fc0010f9a4fec1c293b70c8630bc0098eed184901d602d8a7a80df0b8c1f38b4708c60cc40a4404580b61bd200ecf49008d004e0008013003a01bc023864112c9004e0458e0d0002024c176808b11da380c022806f00ea01fc0458d09195a0fd4b488de300260a6c0518dbf230256d4b638b5681470d841fa969126c217dc45f94a92b464404492813b046614c40a240938002022c037807500fe024c47680a31a122a1c6568e0307ea004cb488de31c1a003414d8dbf0bee068449240a38126022c037807500fe00ac3d081591885024e5eb808b800201fc040806e80ff0004045807f0dd20dcc47687052c92023c007807a811f02dc041864306e63a6c28b81d3082a0fa2045c00100fe1ba48ad407f800201fc8ad8001012601fc0378129123623b4045808f0e1a380c2fb881b00ae003c4628c431bc65bcc45f878d16ae04dc0c280a301530fc45ce40a38c8601d4037870d1a123a6c094891d1102440c2148711045224341ea974d02662d0a047cbd7000201bc4768bd50bee1c2c5d880a307e2023a051c00111da0dcc74d806f0252244c45b83e707d225a45d481d703a64c2405a8467138a166424e856b0f1a2acc22186f90166535a047c0010c8601d45c688ed1d3601bc3ba910327b21c44114808f1076038c09984208127000403f806f0eea01d432080931d360dccb1a89df0e1a2f545c6881b014e0fc4ad293d925724604047409787e2029a049c07f1d360dcc5eb8e0f012659a42be86cf0d9a23f43878d8c8127000432089df1c0601bc6f1969107e2029c40d407f800201bc03f8641001a024c7078de313be380c5029690812701fc0348092812b003c07740698002003c36488ed25b20dcc03d9629030611f40344093acae003c04a407f800223b40378129122622dc43088ef00fe024c00792d906e60f2c03d8dc1179a03aa049d2d91c1d01fe007807f012a595a03fc6c9142a383a022c00f008901d6037806d000201d470796312c9101d603f800f00de)))) (q (q (ReplayFast.packedGroup 6 0x37e011812900260dcc38696cd0e160c7c5d740bd86e646040854039a302055c12697a12d0633542f68039023202f203dc07b0c7a190c31b80df002502862fd805680f704242c88047004e008c386801b0252246c48e88e91102028406f801303b6051c365807d0076054c48383d3045201245c78b97282e01ea06fc02306e604a42c880472d9a5fac07240a1804604a448988b70182004c4de8056811b072c0eb83e315164eaa012c42318b200941fa952c80930124004408b9622004a024c24d2302012406f808c809304a448988b72302093400a808b0092004c02b85fb2e660282045d1810496011c124808a81bf019402b408b804e022a050c24d011a08a41258129123a220468780a908510236114824d2302092c0468129123a220448d88e9072e011c350948d0a46028406f8ab91a3610ac21480ff061e08440a640df845204a448d88e9291a19140c2878d158e453c00940a18452523432281850f1a453c0948913116e004cb9a8056811b06b4008948d0252246c47486a1123a22041cb8047085210ac1878211011a29d492c8104811b04a448e888108520fc448d88e9158e2994009408781be023468c80ab011a34640b281491c4205540398013014238dc00680871ba6050c6d14155811a5d9468c40a1811a34640b280a10b8e02340518d188143003c62b8df7011a34642028cbf06c2037c055801305c6052471b877f1c42024438886ff09924f0c35d8a1c812315d47b68d251252072c4688b0b0d0902360aa81491c6e02440a480df002638dc6fb81cd0efe02343d48931110210a4213822901f6024c71080a1231601ca046c1491c6e024c04641498292038607881ec81bf038406f8d19021e1f1471b809181260242070c0e11c6e1f1408740e1824237dc06f8d19001e315c710808d01c248c43278cbf125242b4430822922f604dcaa94143a30a015a048c143011a388455b8163012202940ac842910f621e40f688d121fe014404787a9002613249c940918036435c7108163011a0244214887921fe29bc3d440918c86050c1b9878d011a38842118ab7045208c45b283cf026620ec048811303ea01f444d4159828638841188b65079e08a40b1808d08462adc05281ed01223d6a052c37302b62afc02d8013039629ec05291a28287388465f8163028642b41188b64828732fc8c08dd3032616c40468e2102c646348568929125608a443088d110d6003c62b978322f6424c09b918f0283554c00940e1811a38846fb923112622204070918b16c90386710808d1bee48c44988881079e315c21482330452038400980a19bee15d4710923112522344327975121e6072c0508641230502867108df7246224bc4748929116e193c3d08dd32406028446281410b3211e434c40e1811a37dc07084151c4248c449888810f42076c1e98633026e480a070c37314ca0fa482c8012811b388455b83f107ea32fc1b98a6507d20f9c00981cb02de003c0468df71a4a493438888d7110210acb77815921ae457c1148b6505d2243441d9252811b0fc41fa8cbf06e60fa40e581d714ca004c0b78e2102c62adc3c6808d0c8200342be91810036044c5b28161028621fa046c00f07e20fd465f837307d2072c0eb81d314ca004c1f3816f12d2388455b8dd3294a235c0ac888121ae457c046842b05d24c245b28229016a20ec07083a282df003c21283f5197e0dcc1f88e21156e056486b915f014e374c046856f16ca2e74050880282b30fd465f837302b207b40b4c001011d02467108d1918ae190c0e58ab703b6075c0e9816300260294213833301222fb405b808309162a540bb89c70a2d029643d887911a243fc7ef409185ee2e04862892910c223448d98380811b1a3c0528dd302ca34640468e3702c60242046cdd3001e02343e2851118ad059605190d682c71a3c322864f2436500c6fb40919a3208c4048869a82b7076c31b82e300160fac587870317d5021e0438dd281232394048815482b30fc41fa8839197d05560078c568293012c5f682ed01e2435a0a2c47f1b7904f61d58056823b047480a413b9a0201ec3868b8b0e0a4b64682407b82e63402000c00100f504d6000843481e70004079413180020dd2097c00104f50496000873c8243000445d411f8002158a089c0010885043e00093b6821b000437941098002277a083c00124f503f6000944481ef0004b4540f18002591a077c001220d03b6000934a81d7000498b40e180024b6a065c0010f3d0326000876c817700044b240b18c2657a434d409780021d9c120408b82ca2e72040c13f20d2553202cc001010100e69e785ed2d0652843b38c0b00ba1c04174840e8013000404080058012015c002800f007231a4603877b06c20164687860101163404a6681371e85022e004803918d21dec02b80591a1e18043ca8911118200140458b1502ae025c0698012812f1804323857504ed022e2d8819301da05d201cc001000a19044b28009001e001402b80390176022c62c8bd917de2af40158e230c0202c44db8913123a2184440822105ee068c04b8426811702ec004800f000a0fd404980c906c2032cadb80b12b463f74a558911123a065404540cb8012001400780bb012603240c99181023602c4488891d011743fc434808a81930fd401284c72d22568c61c9181162502ee01c80571982) (q (ReplayFast.packedGroup 6 0x440028395232a003caf28373006603b200ac011000a0e54003800b008e0d3c245827d0102008c00a4025880a0022002c005000e00240948913014200b409b80250c8602dc04e81f9007b076c00940258126001400480a10252246c4748913116e0f54023801100ae120401282290092010485c914b0cb6505c6d24025800a00240498057004a09f4050802d026e001ca5a803c8083120402b80111b0611b485c403d8252001c0238011142a0dccaa980132bca00cc9524025814200b409b8129122622dc430891b000e002c023801107021d541af85990cb611b46d28a49118a28546c1803300920502002c007008e00446ea8a63000a00f467a80250f9601043ba800705da440cad293d90fbe14c4102804480830fc441c80532b8d00960038011000a00f41a78cf507aa011c6ea8a6300ae00542a4802501521dd400382ed220656949ec87df0ca608cc061403d802200141ea800706964e9400a802500922f8a012c011000a015c0238dd50a920194094891b11d2298c6da9691282e015484d400780120094008803d19ea011c6ea8bc314c60e5c09489131222246c48e88d121fe230441088e91102024c00a870f2c321c24484808b07e20fdc6e7837300a2004c06f8ff90c962cfc1ea91b709c236d403d8006807b00940518908804b024c0088025092a00b2012c0090022125400d800b027e04dc0238025009a010456b97650079013600892fe808304a448e88810e660dcc1e997eb002500f600892f2804b190ca68800b027e04dc0238011004a06bc5b386430252246c474891311a200440608373002615bc058956f037a02cc02480bf0f1a025c0998112804b04a448d88e91226234445b800b027e04dc008802516b603d4045801307e22992012c64329a2015c32184f10252244c46880110182004c01280391bd601245ce81f52e9a0232016c8bf001500962fb9195123623a448988d1116e0102005c093001e002cbb2802d01120f44004400b801e011c04f8011042600f42fb9195122243fc026800b00465722005c011001e301c4dd800b142a004c0128bfe809b003c04f85f7232a246c474891311a222dc0088b7700361c3c61280c101ea004a020d05b0c9615bc09b80b08073244487f891311a202b432b90f30dd65a3a019c9150022192c18f8fcf2dea00cc0068d83099a37d2019cdd1099a35da011c01101460144015801302520dcc0478913122a132400080dd1f9e07046ea40118e16004401c800d009a01040198093299e008c671813b19da339c1b9965d009e1c4c67189eb0026031c0034041809a01040088bd90066004401c800d1b16367401183730ef21e4c48988d100b2013c0094059806600e40b68f7a809f15fc155404d9e920042022c0fb018501060088bd9008200cc0088039001a011401980110072108c006802b009a21bc48988d107e254d40e587051b0e366492694b7002501363d0804d07e254d449a804e809b00cc022c7051b0e5a446cc4041884600cc0088039001a010441c83f12b4a2f6402280132a2e5d3a022ce9b016901065ec802280230164007809302521c140368047006600e4008870b008a33b4671804119d10116019804504fa04a4489870b008e1c144308039009a295c6158dad07021d3c02d8839158629ea026c06d008a004413e803902521c2c382803305da0dcc026809f07965fac0bd404d8252244c02f8b2880231c1401c803300221c2c0238a351afa35e441c83f12a2e056c0094045806600e4a5a804d0026024c3858044809b00e4019812101a6013402b80650902003c0948913072e0bb41a7865f017a427c0af80d521723d3c15a806a81a700cc090805700ca12041ea90b9017b013401c803300ae11bc3828f011af101ae0ae9084809b00cc2408121021e015c03284710252244c47788b701a616642b885730b4201341cb90b9056a1cd484290dd00d6097c05e40458e0a00e4094804706e60114af28dad0c965bd46bc40ed8026316c0b3899c81ab2ca4a8240d388e204aa019c039006603541be80d306e604340b440e58c7e122c50482df01ca03b484340e588fa051206ec5f7013903560078fcb01a74b6401c408b8252244487f91032356545c388808a807300e43e680ef00720a8c1e880892eca2b5a05ec31b01b902d61b980d3250a03540a781610f1a0a9201cc70b019e024c0118129123a22043868039017a004c0728bb3171e261456f8ae5035e02d41f88429084e5694881822b045e1964061c311018502d674d8129122622dc1b983e907ce029c0eb81d312d20ba44f6801126125c0405a40e5817a004c04980231d36033c1b981290e1a00e40728ad715ca2b9c32595172dea0fc40538ad881cb02f4009809300463a6c0678129123a220448d88e91042244c46888b7072e1c3430280df13c22b943218b97251e2b1c32595170a8e08a477f83f102d606b206fc60527ee479cb77823102a203fc187948d03560844324814c817b024c01180390272299407289e11e2a2b5a056c911118243fc48988d12d1e195c03d831d235501ee2ba85c3233e04548794039807201ec049804700461c34008812906e62f2448484fb00260c7ca8b80a9177900e60ab91810c825aa401c80230036034c1b980bd0d06089c06f81b7014e104c98496731b7a02e401a86cf14a6210c26c80ad1559) (ReplayFast.packedGroup 6 0x1e7a680268007008401480030136033406b80d901b6009c00a80ab24f1000e049802901960084000801b000e000c022801500921514896400792d20fb41f587691681000e01480010036000c03e800703ee07d4483925323fa00ec1f68023006e048c1ed8b37044a012403681010df203dc13483a6800f00a4003801504324b02003c00100360024014800300fa002c06881110022494c8fe803b2c3e4d3c01180370df2001c29f4011a4ba1f7489c813c801703a42008217037e004a004c2430d11000e01c80410091000600287050002012c004400181260044002805f000600f400040038006002c000c2e300020faa005c0110015000e0e5803f000a0044021804700be192c00087e5154220e403584c90e22000c9fe940a807f0014008803e802b00f4014804c8023190c00081250029003e0078010800f1e3400340518bd2015a027c5f500ad004e3148012809b18ac00940498c5a004a022c4e30025010627280128073162c00940378b1a004a014c6370025007672580e28023004400480050e1a1c2c00e92d900a50086010842301e200a4057800a805303c402e40218d8e1f1407780050e160122006c70b0e1a0152000c01500023d2496c80210002024c1a78f01051a52e4002800d002e056c385804f08ea004c02380290e220242000c001012600dc005812d1a5500de007800101260fc401b804100d6001436486bd0e160124023802900b21df40ad801300e2192c1af80a500dd00de000800a802f0dec4df4001801e008404980171eb6539407783e10e8e0002010c2e30029005e1a794b90082008420c83310652104c0418301002e07bc0f581e304da00140d4803708ea00e2010c093042e0104010825b020629ec00a4021a972024c10b804104924924010846300ea0052000d2d900025b3a010d4b908323d240108804808302aca6783530f9a108cbb2806d154603bc06580650902010407e81f103d254a47ea404186a6427c044805708460bb49e68fab057e0ab47a7908500f2284201fc70b005100e63828008802b0024008c7050009002600480150086013402880cf007e18fc084805b0022011401c81c101ca01a41e5827d2e820102031c70d0009010e3858004807f00fc0098051001500fe004801500e600fc02180cf00164cc40314073821a002a002c005010d01b6002807280d700145c04065800a144a02fc0050c5d017600290d680b70014a854059800a35ea02ac0051771014e0028c28809f00146c4404d800a36aa024c00519d5011e0028d9a808b001468f4043800a3772020c005199100fe0028e28807300145664033800a2f1a018c00517c900be0028b94805b00145fd402b800a2662014c0051b5d00960028b82803f00145e9401d800a2dea00ac0051c79004600287cd01de07b2005c00503d9002607080058016043400e8025000a006c7b3800b016e00140068009002a11fc23e920f0022007c7a4834f0d06122c0bb818103b2041a008c00500220074006801a8023004400e80051e9200a2011d0510025004600e800b000a005423e847f0022008c554801b006236f2011c5b1002a53c402b80050c82125c01580bb004500ae02b85ef21c5008e00280090016005423f847d0c8204a448c889f08ce015c2f790ef0a8e16c4a7884971f82483c26280f900ee1de4008801f003a23cc1cb81bd0a4615fc82892ab27ce075408f803b0d7609d426b825d18c21b9c940831b059a0a741ea91c10262052c08e401f803a00243c5878d004600a400f800b00a21a0a014c00b001204a448890ff002206cc6fc8df513fa01440de401f800a1904075801f0016007400280090f1a045c00a847d1de643240048057076a0b2c09390e3096e43aa00fc02300121e343c58011037a0144005401d8016001400a847d001200743b187610f161e3477980230016098c7258005001202549e78009001e00a415a801e803b008c0028009003a1dac005801508fe1d9c7258583026a0a9c142857d0afe11f42548043003f004408d800b09e2015c34181bd2192438c84682c1058e0b2c83590a71ec20c3484184b71f664b8c875401d800a0024005801508fe04bc062800b000a190404c802f1f821cdc23a4015800a002c371800b00460054b3b84c9003a0014a07857f002615ac00880090252244c46881bd0c210056002864101d5002e005801515ca0022005c015000a0024094802506e6009c50a801f001615ac2be8023002600440de8ac90441002e00a8025004e007c009800500122854094891b11d21904008800b23021e34b34812f0d9a4a346de95b702c216b4399822100ba5b0c563400b802a0094013801f0026002450a8129123623a402b80110046046c0de873304425a5c005402397b2001200fc00500120dcc012857f016a2994a5b81db151a19a454d866508264544252807d029e54341ff4015800a002432080150afe00741b982d32cd2042415540158026001402b80112bda003401f8f49254a002c3838df5018e024caf2400b801204a402b80110072360a003c373019100160058005004a0044003807f01260e52003c005002200540238b6712ce001c50a8b6301ce024c5ad40158126005400580470022007a00ac007001e0094002936f00220e540058015142a01fa00ac011000a0e548ca8913002a001c32f80250056))) (q (q (ReplayFast.packedGroup 3 0x29cb39817f07e236f42e2803500a22cd400f40118aca1574033400f81de0036000805c8017000400640098002024c484800781460004002800900020084002800f0006002c031802f005a192c00380250f020fd41b097410daa01c2003c021000200b4003800306e60fa403583f1218a24a449788b711a223a402780f4801700040054007801e00040e581d301460014004800700171c34019400780020084003801b01de001432180030e1a00bc016864b294a234c46a88b9125e5304824806d004a0dcc035877d218a1e941f8871107ce24344b482e900320e8c98494eb155a018424f40098e1a00c2001c03d0005) (ReplayFast.packedGroup 2 0x412402e8929125e22dc46888e90022002407a869721590046b39817f1b7a02e4079807c801f0004015801b0042003c018802d0006192c3cd802f00ba00440129049125e23a434e8229046201b441d83db0842007439d8729000e05fc0424011800200ac00d802100ba00c4016800306e601ac3be8011000e)) (q (ReplayFast.packedGroup 1 0x151c0048373000e0034b39816b02fe0fc405c801707da2cd40e59751003d001e003800a8013003c2a380010062008401680030c9600ac00d802f004a) (ReplayFast.packedGroup 0 0x6301260004051800c8003000400d802b004200b40018005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42087 : (runProg 6 (evenMask 217) (s42087,get4 s42087 0) p42087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h84 h93 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R Z7250 u28 28),(R u1 Z3 1)⟩,⟨(R u7 Z710 7),Z4454,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1578,Z5323,Z1578,Z1578⟩,⟨Z2259,(R Z5816 u124 124),Z2259,Z2259⟩⟩,⟨⟨(R Z165 u20 20),Z3619,(R Z7596 u28 28),(R Z165 u20 20)⟩,⟨Z882,Z4607,Z882,Z882⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5453 u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2446,Z6270,Z2446,Z2446⟩⟩,⟨⟨(R u71 Z361 71),Z3823,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4803,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u54 Z1943 54),(R Z5619 u114 114),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6754 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z525,Z4222,Z525,Z525⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5218,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5718,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z6897 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3437,(R (R Z7358 u28 28) u108 108),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R (R Z4492 u100 100) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1604,Z5365,Z1604,Z1604⟩,⟨Z2334,(R (R Z5841 u114 114) u124 124),Z2334,Z2334⟩⟩,⟨⟨(R Z269 u14 14),Z3661,Z7713,(R Z269 u14 14)⟩,⟨(R Z942 u20 20),(R Z4666 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,Z5474,Z1790,Z1790⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6410 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z3868,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),(R Z4839 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),(R Z5653 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2849 u56 56),Z6799,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z557,Z4272,Z557,Z557⟩,⟨(R Z1363 u28 28),(R Z5251 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5739 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3211,Z6987,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R Z7448 u28 28),(R u1 Z37 1)⟩,⟨(R u78 Z785 78),Z4527,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1656 u94 94),Z5390,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5958,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z3716,(R Z7751 u28 28),(R u7 Z309 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4702 u115 115) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1836,(R Z5498 u114 114),Z1836,Z1836⟩,⟨(R u57 Z2515 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z460,Z3947,Z460,Z460⟩,⟨(R u84 Z1209 84),(R Z4863 u115 115),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2021 71),(R Z5673 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6847 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R Z594 u108 108),Z4298,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1388,Z5270,Z1388,Z1388⟩,⟨Z2207,Z5764,Z2207,Z2207⟩,⟨(R Z3261 u125 125),Z7075,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R Z7508 u108 108),(R u65 Z70 65)⟩,⟨(R u1 Z817 1),Z4564,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z5413 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2427,Z6030,Z2427,Z2427⟩⟩,⟨⟨(R u71 Z329 71),Z3756,Z7824,(R u71 Z329 71)⟩,⟨Z1056,(R Z4778 u114 114),Z1056,Z1056⟩,⟨Z1908,Z5600,Z1908,Z1908⟩,⟨Z2633,Z6713,Z2633,Z2633⟩⟩,⟨⟨(R u78 Z484 78),Z4022,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u57 Z1239 57),(R (R Z4889 u114 114) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2070 120),(R (R Z5694 u100 100) u114 114),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2955 121),(R Z6878 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4354,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u93 Z1485 93),(R Z5293 u115 115),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,(R Z5788 u124 124),Z2243,Z2243⟩,⟨Z3337,Z7188,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3390,(R Z7254 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z719 7),(R Z4470 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1582 93),(R Z5347 u115 115),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2264,(R Z5821 u124 124),Z2264,Z2264⟩⟩,⟨⟨(R Z189 u100 100),Z3635,(R Z7614 u108 108),(R Z189 u100 100)⟩,⟨Z895,(R Z4627 u114 114),Z895,Z895⟩,⟨(R Z1763 u114 114),(R Z5458 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2451,Z6314,Z2451,Z2451⟩⟩,⟨⟨(R u71 Z365 71),Z3835,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,(R Z4826 u100 100),Z1129,Z1129⟩,⟨Z1955,(R Z5626 u114 114),Z1955,Z1955⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6760 u108 108),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z540,(R Z4230 u114 114),Z540,Z540⟩,⟨Z1317,Z5237,Z1317,Z1317⟩,⟨(R u121 Z2125 121),(R Z5723 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3056 121),(R Z6913 u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,(R Z7413 u28 28),(R u65 Z25 65)⟩,⟨Z758,(R Z4498 u100 100),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5371 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2344 u125 125),(R Z5848 u124 124),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z286,Z3670,(R Z7729 u108 108),Z286⟩,⟨(R u84 Z948 84),(R (R Z4676 u114 114) u115 115),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5479 u124 124),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2490,(R Z6454 u28 28),Z2490,Z2490⟩⟩,⟨⟨(R u65 Z422 65),Z3882,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R (R Z4844 u100 100) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),(R (R Z5657 u100 100) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2855 120),Z6813,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z569 u28 28),Z4279,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1370,(R (R Z5256 u100 100) u124 124),Z1370,Z1370⟩,⟨(R Z2185 u108 108),(R (R Z5745 u115 115) u124 124),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6997 u28 28) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7461,(R u1 Z41 1)⟩,⟨(R u78 Z795 78),(R Z4532 u114 114),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u1 Z1666 1),(R Z5397 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2403,Z5974,Z2403,Z2403⟩⟩,⟨⟨(R u7 Z316 7),Z3727,(R (R Z7763 u28 28) u108 108),(R u7 Z316 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4714 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1871,(R Z5504 u124 124),Z1871,Z1871⟩,⟨(R u57 Z2524 57),Z6606,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z469,Z3982,Z469,Z469⟩,⟨(R u120 Z1217 120),Z4868,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2035,(R (R Z5678 u100 100) u124 124),Z2035,Z2035⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6853,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R Z598 u108 108),Z4318,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1392,Z5276,Z1392,Z1392⟩,⟨Z2214,Z5770,Z2214,Z2214⟩,⟨(R u126 Z3294 126),Z7112,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3572,(R Z7557 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z840 65),(R Z4570 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1714,(R Z5437 u114 114),Z1714,Z1714⟩,⟨Z2431,Z6090,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z333 71),Z3762,(R Z7839 u108 108),(R u71 Z333 71)⟩,⟨(R u93 Z1067 93),Z4784,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1920,Z5604,Z1920,Z1920⟩,⟨Z2719,Z6733,Z2719,Z2719⟩⟩,⟨⟨Z493,(R Z4030 u115 115),Z493,Z493⟩,⟨(R u57 Z1251 57),(R (R Z4896 u115 115) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2078 u100 100),(R (R (R Z5700 u100 100) u115 115) u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4422 u100 100),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5298 u114 114) u115 115),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2247,Z5795,Z2247,Z2247⟩,⟨Z3352,Z7199,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,(R Z7268 u108 108),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),(R Z4478 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1589,(R Z5354 u100 100),Z1589,Z1589⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5826 u114 114) u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3644,(R Z7644 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z907,Z4646,Z907,Z907⟩,⟨Z1768,Z5463,Z1768,Z1768⟩,⟨Z2459,(R Z6334 u108 108),Z2459,Z2459⟩⟩,⟨⟨(R u71 Z369 71),Z3858,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),Z4830,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1965,Z5634,Z1965,Z1965⟩,⟨Z2825,Z6779,Z2825,Z2825⟩⟩,⟨⟨Z545,Z4237,Z545,Z545⟩,⟨Z1338,(R Z5241 u114 114),Z1338,Z1338⟩,⟨Z2136,(R Z5730 u124 124),Z2136,Z2136⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6947,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,Z7420,(R u65 Z29 65)⟩,⟨Z777,Z4514,Z777,Z777⟩,⟨Z1639,Z5378,Z1639,Z1639⟩,⟨(R u126 Z2377 126),(R (R Z5856 u114 114) u115 115),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u78 Z290 78),Z3692,(R (R Z7737 u28 28) u108 108),(R u78 Z290 78)⟩,⟨(R u84 Z1001 84),(R Z4680 u114 114),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1820,(R Z5486 u124 124),Z1820,Z1820⟩,⟨(R Z2502 u108 108),Z6506,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u65 Z430 65),Z3886,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),Z4849,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),(R Z5662 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2866,Z6832,Z2866,Z2866⟩⟩,⟨⟨Z575,Z4287,Z575,Z575⟩,⟨Z1375,Z5260,Z1375,Z1375⟩,⟨Z2189,Z5753,Z2189,Z2189⟩,⟨Z3247,(R Z7027 u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,Z7469,(R u65 Z62 65)⟩,⟨(R u78 Z799 78),Z4540,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1675 1),Z5402,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2409,Z5994,Z2409,Z2409⟩⟩,⟨⟨(R u71 Z320 71),Z3735,(R Z7787 u108 108),(R u71 Z320 71)⟩,⟨Z1030,(R Z4730 u124 124),Z1030,Z1030⟩,⟨Z1894,(R Z5588 u100 100),Z1894,Z1894⟩,⟨(R (R Z2556 u114 114) u115 115),Z6626,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨Z476,Z3998,Z476,Z476⟩,⟨Z1222,(R Z4874 u124 124),Z1222,Z1222⟩,⟨Z2052,(R (R Z5682 u100 100) u115 115),Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z6860,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4330,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1425 84),Z5281,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2233,(R Z5775 u114 114),Z2233,Z2233⟩,⟨Z3317,(R (R Z7133 u28 28) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3609,(R Z7584 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),Z4575,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5443 u100 100),Z1726,Z1726⟩,⟨Z2435,Z6142,Z2435,Z2435⟩⟩,⟨⟨(R u7 Z337 7),Z3780,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z4789,Z1079,Z1079⟩,⟨Z1924,Z5609,Z1924,Z1924⟩,⟨(R Z2745 u61 61),Z6741,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z503,Z4046,Z503,Z503⟩,⟨(R u121 Z1271 121),Z5197,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),(R (R Z5707 u100 100) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6889,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z696 78),Z4430,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,(R Z5303 u115 115),Z1553,Z1553⟩,⟨Z2251,(R Z5800 u124 124),Z2251,Z2251⟩,⟨Z3359,(R Z7223 u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R Z7283 u108 108),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),(R Z4486 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1594 93),(R Z5359 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2321 u61 61),Z5834,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3651,(R Z7692 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z932,(R Z4654 u115 115),Z932,Z932⟩,⟨Z1779,(R Z5468 u115 115),Z1779,Z1779⟩,⟨(R (R Z2475 u46 46) u64 64),Z6370,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3862,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),Z4834,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1975 u118 118),(R (R Z5641 u114 114) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2840,Z6787,Z2840,Z2840⟩⟩,⟨⟨Z550,(R Z4248 u124 124),Z550,Z550⟩,⟨Z1352,(R Z5247 u100 100),Z1352,Z1352⟩,⟨(R (R Z2157 u46 46) u58 58),Z5734,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3200 126),(R Z6972 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,(R Z7440 u108 108),(R u65 Z33 65)⟩,⟨(R Z781 u14 14),Z4519,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1651,(R Z5384 u114 114),Z1651,Z1651⟩,⟨(R u126 Z2386 126),(R (R Z5864 u115 115) u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z296,Z3710,(R (R Z7744 u28 28) u108 108),Z296⟩,⟨(R u84 Z1007 84),(R Z4689 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1827,(R Z5492 u124 124),Z1827,Z1827⟩,⟨(R Z2506 u108 108),(R Z6534 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z443,(R Z3927 u100 100),Z443,Z443⟩,⟨(R (R Z1205 u20 20) u56 56),Z4858,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2013 71),(R Z5668 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6841 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z583,(R Z4291 u114 114),Z583,Z583⟩,⟨Z1379,(R Z5266 u124 124),Z1379,Z1379⟩,⟨Z2198,(R Z5759 u124 124),Z2198,Z2198⟩,⟨Z3257,(R Z7043 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3548,(R Z7479 u108 108),(R u65 Z66 65)⟩,⟨Z803,Z4554,Z803,Z803⟩,⟨(R u65 Z1695 65),(R Z5407 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2415,Z6010,Z2415,Z2415⟩⟩,⟨⟨(R u71 Z325 71),Z3750,(R Z7808 u108 108),(R u71 Z325 71)⟩,⟨(R Z1049 u29 29),Z4774,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1900,(R Z5594 u100 100),Z1900,Z1900⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6658 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z480,Z4010,Z480,Z480⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4882,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2056 u56 56),(R (R Z5688 u100 100) u115 115),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2949 121),Z6866,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4347 u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1434 84),Z5288,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2238 u108 108),(R (R Z5781 u115 115) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3323,(R Z7154 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z156,Z3614,(R Z7591 u28 28),Z156⟩,⟨(R u65 Z856 65),Z4590,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R (R Z5448 u100 100) u114 114),Z1735,Z1735⟩,⟨Z2440,Z6206,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z341 7),Z3805,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,Z4795,Z1103,Z1103⟩,⟨(R u54 Z1934 54),Z5613,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2764,Z6747,Z2764,Z2764⟩⟩,⟨⟨Z518,Z4211,Z518,Z518⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5204,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2099 57),Z5713,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),Z6893,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4445 u114 114),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1563,Z5309,Z1563,Z1563⟩,⟨Z2255,(R Z5806 u114 114),Z2255,Z2255⟩,⟨Z3376,Z7241,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R Z7251 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z713 7),Z4455,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u29 29),Z5342,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2260,(R Z5817 u114 114),Z2260,Z2260⟩⟩,⟨⟨(R Z166 u20 20),Z3620,Z7602,(R Z166 u20 20)⟩,⟨(R Z885 u20 20),(R Z4614 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1760 u100 100),Z5454,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2448,(R Z6278 u108 108),Z2448,Z2448⟩⟩,⟨⟨(R u71 Z362 71),Z3824,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4807 u114 114),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1951,(R Z5620 u115 115),Z1951,Z1951⟩,⟨(R Z2771 u125 125),Z6756,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z526,Z4223,Z526,Z526⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5220 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z5719 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z6898,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3441,(R Z7373 u108 108),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),(R (R Z4494 u100 100) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,Z5366,Z1606,Z1606⟩,⟨Z2336,(R Z5842 u114 114),Z2336,Z2336⟩⟩,⟨⟨Z270,Z3663,(R Z7714 u108 108),Z270⟩,⟨Z943,Z4670,Z943,Z943⟩,⟨Z1791,(R Z5475 u114 114),Z1791,Z1791⟩,⟨Z2482,Z6418,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z415 65),Z3875,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R Z4840 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R Z5654 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u56 56),(R Z6802 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z559,Z4274,Z559,Z559⟩,⟨(R Z1364 u28 28),(R (R Z5252 u100 100) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2171,(R (R Z5741 u114 114) u124 124),Z2171,Z2171⟩,⟨Z3231,(R Z6988 u108 108),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R (R Z7449 u28 28) u108 108),(R u1 Z38 1)⟩,⟨(R u78 Z787 78),(R Z4529 u114 114),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1658 u94 94),(R Z5391 u114 114),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5962,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u7 Z312 7),Z3719,(R Z7753 u28 28),(R u7 Z312 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4703 u115 115) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1839 u52 52),(R Z5499 u115 115),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2516 57),(R Z6566 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z3955 u115 115),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1210,Z4864,Z1210,Z1210⟩,⟨(R u71 Z2022 71),(R (R Z5674 u100 100) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6849,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R Z595 u108 108),Z4300,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1389,(R Z5271 u114 114),Z1389,Z1389⟩,⟨Z2210,(R Z5766 u124 124),Z2210,Z2210⟩,⟨(R Z3263 u125 125),(R Z7078 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R (R Z7527 u28 28) u108 108),(R u65 Z71 65)⟩,⟨(R u1 Z823 1),(R Z4565 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5414,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2428,Z6038,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z330 71),Z3757,(R Z7827 u108 108),(R u71 Z330 71)⟩,⟨(R u93 Z1058 93),Z4780,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1911,Z5601,Z1911,Z1911⟩,⟨(R Z2634 u52 52),Z6724,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4025 u114 114),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u57 Z1244 57),(R Z4890 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2071,(R (R (R Z5696 u100 100) u114 114) u124 124),Z2071,Z2071⟩,⟨(R u121 Z2956 121),(R Z6880 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4356,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u93 Z1487 93),Z5294,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2244,(R Z5790 u114 114),Z2244,Z2244⟩,⟨Z3339,(R Z7192 u28 28),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R Z7256 u28 28),(R u1 Z9 1)⟩,⟨(R u7 Z720 7),(R Z4473 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1583 93),Z5348,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2266,Z5822,Z2266,Z2266⟩⟩,⟨⟨Z194,Z3637,(R Z7623 u108 108),Z194⟩,⟨(R u84 Z901 84),(R Z4630 u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5459 u115 115),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2452,Z6318,Z2452,Z2452⟩⟩,⟨⟨(R u71 Z366 71),Z3837,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),Z4827,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z5628,Z1957,Z1957⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6761,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z541,(R Z4231 u114 114),Z541,Z541⟩,⟨Z1328,Z5238,Z1328,Z1328⟩,⟨(R u121 Z2126 121),Z5724,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),Z6920,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3447,Z7416,(R u65 Z26 65)⟩,⟨Z764,(R (R Z4506 u100 100) u124 124),Z764,Z764⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5372,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2345 u125 125),Z5849,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u78 Z287 78),Z3689,(R Z7733 u28 28),(R u78 Z287 78)⟩,⟨(R Z969 u115 115),(R Z4677 u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1816 u100 100) u115 115),Z5480,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2495,(R Z6478 u108 108),Z2495,Z2495⟩⟩,⟨⟨(R u65 Z424 65),Z3883,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z4845 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R (R Z5658 u100 100) u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2859 120),(R Z6814 u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z571 u28 28),Z4283,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1372,(R Z5257 u100 100),Z1372,Z1372⟩,⟨(R Z2186 u108 108),(R Z5748 u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3244,(R Z7012 u108 108),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,Z7463,(R u1 Z42 1)⟩,⟨(R u78 Z796 78),(R Z4535 u115 115),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u1 Z1669 1),(R Z5398 u115 115),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2404,Z5978,Z2404,Z2404⟩⟩,⟨⟨(R u7 Z317 7),Z3729,(R (R Z7765 u28 28) u108 108),(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4715 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1873,Z5505,Z1873,Z1873⟩,⟨(R u57 Z2525 57),Z6610,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z470,Z3986,Z470,Z470⟩,⟨(R u84 Z1219 84),Z4869,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2041,(R Z5679 u100 100),Z2041,Z2041⟩,⟨(R u57 Z2939 57),Z6856,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,(R Z4322 u100 100),Z599,Z599⟩,⟨Z1393,Z5277,Z1393,Z1393⟩,⟨Z2226,(R Z5772 u124 124),Z2226,Z2226⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7129 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3575,(R Z7561 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),(R Z4571 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,Z5439,Z1720,Z1720⟩,⟨Z2432,Z6114,Z2432,Z2432⟩⟩,⟨⟨Z334,Z3763,(R Z7843 u108 108),Z334⟩,⟨Z1072,Z4786,Z1072,Z1072⟩,⟨Z1921,(R Z5606 u124 124),Z1921,Z1921⟩,⟨(R u54 Z2722 54),Z6735,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z496,(R Z4031 u115 115),Z496,Z496⟩,⟨(R u121 Z1265 121),(R Z4899 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,(R (R Z5701 u100 100) u115 115),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6886,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4425,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5299 u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2248,(R Z5796 u114 114),Z2248,Z2248⟩,⟨Z3353,Z7208,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,Z7273,(R u1 Z14 1)⟩,⟨(R u71 Z733 71),(R Z4480 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1590 93),(R Z5355 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5827 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3645,(R Z7669 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z915 u114 114),Z4648,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1770,Z5465,Z1770,Z1770⟩,⟨Z2461,Z6346,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z370 71),Z3859,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),Z4831,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1971 u118 118),(R Z5636 u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2836,(R Z6783 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z546,Z4239,Z546,Z546⟩,⟨(R Z1339 u94 94),Z5243,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2140,Z5731,Z2140,Z2140⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6955 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,(R Z7430 u108 108),(R u65 Z30 65)⟩,⟨Z778,Z4515,Z778,Z778⟩,⟨Z1640,(R Z5380 u124 124),Z1640,Z1640⟩,⟨(R u126 Z2380 126),(R (R Z5858 u114 114) u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u78 Z291 78),Z3696,(R Z7740 u28 28),(R u78 Z291 78)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4686 u114 114) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1822,Z5487,Z1822,Z1822⟩,⟨(R Z2503 u108 108),Z6514,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u65 Z431 65),Z3895,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R Z4853 u114 114),Z1182,Z1182⟩,⟨(R u71 Z2007 71),(R Z5663 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2877 u115 115),Z6834,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z577,Z4288,Z577,Z577⟩,⟨Z1376,Z5261,Z1376,Z1376⟩,⟨Z2191,Z5754,Z2191,Z2191⟩,⟨Z3254,(R Z7031 u108 108),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R Z7470 u108 108),(R u65 Z63 65)⟩,⟨(R u78 Z800 78),(R Z4546 u124 124),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1689 65),(R (R Z5403 u114 114) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2411,Z5998,Z2411,Z2411⟩⟩,⟨⟨(R u71 Z321 71),Z3737,Z7798,(R u71 Z321 71)⟩,⟨(R Z1044 u29 29),Z4768,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1897,(R Z5589 u100 100),Z1897,Z1897⟩,⟨(R u54 Z2566 54),Z6634,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4002 u100 100),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u120 Z1223 120),Z4875,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2053 u56 56),(R (R Z5685 u100 100) u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2946 57),Z6863,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4334,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1426,(R Z5283 u124 124),Z1426,Z1426⟩,⟨Z2234,(R (R Z5777 u114 114) u124 124),Z2234,Z2234⟩,⟨Z3318,Z7145,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R Z7588 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),(R Z4582 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R Z5444 u100 100),Z1729,Z1729⟩,⟨Z2437,(R Z6154 u108 108),Z2437,Z2437⟩⟩,⟨⟨(R u7 Z338 7),Z3784,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,Z4791,Z1082,Z1082⟩,⟨Z1925,Z5610,Z1925,Z1925⟩,⟨Z2757,Z6743,Z2757,Z2757⟩⟩,⟨⟨Z512,Z4191,Z512,Z512⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5200,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2093 57),Z5709,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,Z6890,Z3018,Z3018⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4434,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1558,(R (R Z5305 u115 115) u124 124),Z1558,Z1558⟩,⟨Z2252,(R (R Z5802 u114 114) u115 115),Z2252,Z2252⟩,⟨Z3372,Z7226,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R Z7287 u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),(R (R Z4489 u100 100) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1595 93),(R (R Z5361 u100 100) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2323,(R Z5837 u124 124),Z2323,Z2323⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3653,(R (R Z7693 u28 28) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z935,(R Z4655 u115 115),Z935,Z935⟩,⟨Z1787,Z5469,Z1787,Z1787⟩,⟨(R (R Z2477 u46 46) u64 64),Z6382,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3863,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z4836 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1976 u118 118),(R Z5642 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2842,Z6788,Z2842,Z2842⟩⟩,⟨⟨Z551,Z4254,Z551,Z551⟩,⟨Z1355,(R Z5248 u100 100),Z1355,Z1355⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5736 u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3202 126),(R Z6978 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R Z7444 u28 28),(R u65 Z34 65)⟩,⟨(R Z782 u14 14),Z4521,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1653 u94 94),Z5386,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2388 126),(R (R Z5868 u115 115) u124 124),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3712,(R Z7747 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1008 84),(R Z4691 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1829,(R (R Z5494 u114 114) u115 115),Z1829,Z1829⟩,⟨Z2507,(R Z6538 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z450,Z3931,Z450,Z450⟩,⟨(R Z1206 u56 56),Z4859,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2016 71),(R (R Z5670 u100 100) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2912 120),(R Z6843 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z584,(R Z4292 u114 114),Z584,Z584⟩,⟨Z1384,Z5267,Z1384,Z1384⟩,⟨Z2200,Z5760,Z2200,Z2200⟩,⟨(R Z3258 u125 125),(R Z7049 u108 108),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R Z7483 u108 108),(R u65 Z67 65)⟩,⟨Z809,Z4558,Z809,Z809⟩,⟨(R u65 Z1698 65),(R Z5408 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2417,(R Z6014 u108 108),Z2417,Z2417⟩⟩,⟨⟨(R u71 Z326 71),Z3752,(R Z7812 u108 108),(R u71 Z326 71)⟩,⟨(R u93 Z1051 93),Z4775,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1902,(R (R Z5596 u100 100) u124 124),Z1902,Z1902⟩,⟨Z2626,(R Z6674 u108 108),Z2626,Z2626⟩⟩,⟨⟨Z481,Z4012,Z481,Z481⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4883 u114 114),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2058,(R Z5689 u100 100),Z2058,Z2058⟩,⟨(R u121 Z2951 121),(R Z6870 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z4348 u114 114),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u84 Z1437 84),(R Z5290 u124 124),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2239 u108 108),(R Z5782 u115 115),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3325,Z7155,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3615,(R Z7592 u28 28),(R Z162 u20 20)⟩,⟨Z859,Z4594,Z859,Z859⟩,⟨Z1736,(R (R Z5449 u100 100) u115 115),Z1736,Z1736⟩,⟨Z2441,(R Z6218 u108 108),Z2441,Z2441⟩⟩,⟨⟨(R u7 Z342 7),Z3806,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,(R Z4797 u124 124),Z1105,Z1105⟩,⟨(R u54 Z1936 54),(R Z5615 u124 124),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6749,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z519,Z4212,Z519,Z519⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5206 u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2100 57),(R Z5715 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),Z6894,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4447 u114 114),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1571,(R Z5312 u124 124),Z1571,Z1571⟩,⟨Z2256,(R Z5807 u115 115),Z2256,Z2256⟩,⟨Z3378,(R Z7244 u108 108),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,(R Z7252 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z714 7),(R Z4462 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1580 93),Z5345,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2261,(R Z5818 u115 115),Z2261,Z2261⟩⟩,⟨⟨(R u84 Z181 84),Z3632,(R Z7608 u108 108),(R u84 Z181 84)⟩,⟨(R u84 Z891 84),Z4618,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5456,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2449,Z6298,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z363 71),Z3830,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4809,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1952,Z5621,Z1952,Z1952⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6757,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z529,Z4225,Z529,Z529⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5235 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2121 121),(R Z5720 u115 115),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),Z6900,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3443,Z7404,(R u65 Z23 65)⟩,⟨(R u71 Z751 71),(R (R Z4495 u100 100) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,(R Z5367 u114 114),Z1614,Z1614⟩,⟨Z2339,(R (R Z5845 u115 115) u124 124),Z2339,Z2339⟩⟩,⟨⟨(R Z271 u14 14),Z3665,(R Z7723 u108 108),(R Z271 u14 14)⟩,⟨(R u84 Z944 84),(R (R Z4674 u114 114) u115 115),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1813 u100 100),(R Z5476 u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2488,Z6422,Z2488,Z2488⟩⟩,⟨⟨(R u65 Z418 65),Z3880,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z4842 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R Z5655 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2853 120),(R Z6808 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨Z561,Z4275,Z561,Z561⟩,⟨(R Z1365 u28 28),(R (R Z5253 u100 100) u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2180,(R Z5742 u114 114),Z2180,Z2180⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6992 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z7450 u28 28),(R u1 Z39 1)⟩,⟨(R u78 Z788 78),(R Z4530 u114 114),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1659,Z5393,Z1659,Z1659⟩,⟨Z2401,Z5966,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z314 7),Z3722,(R (R Z7755 u28 28) u108 108),(R u7 Z314 7)⟩,⟨(R u84 Z1013 84),(R Z4706 u115 115),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1842 u52 52),(R (R Z5501 u115 115) u124 124),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2518 57),(R Z6586 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z3967 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u120 Z1212 120),(R Z4866 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2023 71),(R (R Z5675 u100 100) u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6851,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4306 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1390,Z5273,Z1390,Z1390⟩,⟨Z2212,Z5767,Z2212,Z2212⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7088,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z7547,Z88⟩,⟨(R u1 Z825 1),(R Z4566 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z5432,Z1706,Z1706⟩,⟨Z2429,(R Z6062 u28 28),Z2429,Z2429⟩⟩,⟨⟨(R u71 Z331 71),Z3759,(R Z7829 u108 108),(R u71 Z331 71)⟩,⟨(R u93 Z1060 93),(R Z4782 u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1914,(R Z5602 u114 114),Z1914,Z1914⟩,⟨(R Z2635 u52 52),(R Z6727 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z486,(R Z4026 u114 114),Z486,Z486⟩,⟨(R u57 Z1245 57),(R (R Z4892 u114 114) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2072 120),(R (R Z5697 u100 100) u114 114),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2957 121),Z6882,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4362 u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u93 Z1490 93),(R Z5296 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2245,(R Z5791 u115 115),Z2245,Z2245⟩,⟨Z3341,Z7195,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3413,Z7258,(R u1 Z11 1)⟩,⟨(R u7 Z722 7),(R Z4474 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1586,(R Z5352 u100 100),Z1586,Z1586⟩,⟨Z2295,(R (R Z5823 u114 114) u115 115),Z2295,Z2295⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3641,(R Z7627 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z902 84),(R Z4631 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z5460,Z1765,Z1765⟩,⟨Z2453,Z6322,Z2453,Z2453⟩⟩,⟨⟨(R u71 Z367 71),Z3840,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),Z4828,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1961,Z5631,Z1961,Z1961⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6772,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z543,(R Z4232 u114 114),Z543,Z543⟩,⟨(R Z1336 u94 94),Z5239,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5726 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),Z6939,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3449,Z7418,(R u65 Z27 65)⟩,⟨Z768,(R (R Z4508 u100 100) u124 124),Z768,Z768⟩,⟨Z1637,Z5375,Z1637,Z1637⟩,⟨(R Z2346 u125 125),(R Z5852 u124 124),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u78 Z288 78),Z3690,(R Z7734 u28 28),(R u78 Z288 78)⟩,⟨(R u84 Z998 84),(R Z4678 u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1817 u115 115),(R Z5482 u114 114),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2500,(R Z6494 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u65 Z427 65),Z3884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R (R Z4847 u100 100) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),(R Z5659 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2860 120),Z6822,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z573,Z4285,Z573,Z573⟩,⟨Z1373,Z5258,Z1373,Z1373⟩,⟨Z2187,Z5749,Z2187,Z2187⟩,⟨Z3245,Z7017,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R Z7464 u108 108),(R u1 Z43 1)⟩,⟨(R u78 Z797 78),Z4537,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1672 1),Z5399,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2406,Z5986,Z2406,Z2406⟩⟩,⟨⟨(R u71 Z318 71),Z3732,Z7777,(R u71 Z318 71)⟩,⟨(R u84 Z1017 84),(R Z4716 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,(R Z5508 u124 124),Z1879,Z1879⟩,⟨(R u121 Z2550 121),(R Z6614 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u78 Z472 78),Z3988,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1220 84),(R Z4870 u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2045,(R Z5680 u100 100),Z2045,Z2045⟩,⟨(R u57 Z2940 57),Z6858,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4325,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u84 Z1422 84),(R Z5279 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2228,Z5773,Z2228,Z2228⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7130 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3577,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z845 65),Z4573,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R Z5441 u124 124),Z1723,Z1723⟩,⟨Z2433,(R Z6130 u28 28),Z2433,Z2433⟩⟩,⟨⟨(R u7 Z335 7),Z3764,(R Z7845 u108 108),(R u7 Z335 7)⟩,⟨Z1076,(R Z4787 u100 100),Z1076,Z1076⟩,⟨Z1922,Z5607,Z1922,Z1922⟩,⟨(R u54 Z2725 54),(R Z6738 u28 28),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z4903 u124 124),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u57 Z2086 57),(R (R Z5703 u100 100) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6887,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z691 78),Z4426,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5301 u114 114) u124 124),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2249,(R Z5797 u115 115),Z2249,Z2249⟩,⟨Z3355,(R Z7211 u108 108),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R Z7274 u108 108),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R Z4482 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1591 93),(R Z5356 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5831 u115 115),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3647,(R Z7688 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z917,(R Z4650 u114 114),Z917,Z917⟩,⟨Z1771,Z5466,Z1771,Z1771⟩,⟨Z2463,Z6358,Z2463,Z2463⟩⟩,⟨⟨Z386,Z3860,Z386,Z386⟩,⟨(R u7 Z1143 7),(R Z4832 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1973 u118 118),(R (R Z5638 u114 114) u115 115),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2837,Z6785,Z2837,Z2837⟩⟩,⟨⟨Z547,(R Z4246 u124 124),Z547,Z547⟩,⟨(R Z1340 u94 94),(R Z5245 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2145,(R Z5732 u114 114),Z2145,Z2145⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6961 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R Z7434 u28 28),(R u65 Z31 65)⟩,⟨(R Z779 u14 14),Z4516,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1642,Z5382,Z1642,Z1642⟩,⟨(R u126 Z2382 126),(R Z5859 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z292,Z3707,(R Z7741 u28 28),Z292⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4687 u114 114) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1823,(R Z5488 u114 114),Z1823,Z1823⟩,⟨Z2504,(R Z6518 u108 108),Z2504,Z2504⟩⟩,⟨⟨Z436,Z3915,Z436,Z436⟩,⟨Z1184,Z4855,Z1184,Z1184⟩,⟨(R u71 Z2010 71),(R Z5665 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6835 u108 108),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z578,(R Z4289 u114 114),Z578,Z578⟩,⟨Z1377,(R Z5262 u114 114),Z1377,Z1377⟩,⟨Z2194,(R Z5755 u114 114),Z2194,Z2194⟩,⟨Z3255,(R Z7033 u108 108),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z7471,(R u65 Z64 65)⟩,⟨Z801,(R Z4547 u124 124),Z801,Z801⟩,⟨(R u65 Z1692 65),(R Z5404 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z6002,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z322 71),Z3739,(R Z7799 u108 108),(R u71 Z322 71)⟩,⟨Z1046,(R Z4772 u100 100),Z1046,Z1046⟩,⟨Z1898,(R Z5591 u100 100),Z1898,Z1898⟩,⟨(R u54 Z2567 54),(R Z6638 u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4004 u100 100),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u120 Z1224 120),Z4876,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2054 u56 56),(R Z5686 u100 100),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2947 57),Z6864,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4338,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1428 84),Z5285,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2236 u108 108),(R Z5778 u114 114),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3319,(R Z7148 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3611,(R Z7589 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),Z4585,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1732,(R Z5445 u100 100),Z1732,Z1732⟩,⟨Z2438,(R Z6194 u28 28),Z2438,Z2438⟩⟩,⟨⟨(R u7 Z339 7),Z3789,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,Z4792,Z1088,Z1088⟩,⟨Z1928,(R Z5611 u114 114),Z1928,Z1928⟩,⟨Z2758,(R Z6744 u108 108),Z2758,Z2758⟩⟩,⟨⟨Z514,Z4203,Z514,Z514⟩,⟨(R u121 Z1276 121),Z5201,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5710,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R Z6891 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4438,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1560,(R Z5306 u115 115),Z1560,Z1560⟩,⟨Z2253,(R Z5803 u114 114),Z2253,Z2253⟩,⟨Z3373,(R Z7234 u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3428,(R Z7289 u108 108),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R (R Z4490 u100 100) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1597,(R Z5362 u100 100),Z1597,Z1597⟩,⟨Z2325,(R (R Z5838 u114 114) u115 115),Z2325,Z2325⟩⟩,⟨⟨Z247,Z3654,(R Z7694 u28 28),Z247⟩,⟨(R Z938 u20 20),Z4658,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,(R Z5471 u124 124),Z1788,Z1788⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6386 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3864,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z4837,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,(R Z5643 u115 115),Z1977,Z1977⟩,⟨Z2843,(R Z6789 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z553,Z4262,Z553,Z553⟩,⟨Z1358,(R Z5249 u100 100),Z1358,Z1358⟩,⟨(R Z2160 u58 58),Z5737,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3205 126),(R Z6982 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R Z7445 u28 28),Z35⟩,⟨Z783,Z4523,Z783,Z783⟩,⟨(R Z1654 u94 94),(R Z5388 u124 124),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5871 u124 124),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3713,(R Z7749 u28 28),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4692 u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1831,(R Z5495 u114 114),Z1831,Z1831⟩,⟨(R u57 Z2509 57),(R Z6542 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z454,Z3939,Z454,Z454⟩,⟨(R (R Z1207 u20 20) u56 56),Z4861,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),(R Z5671 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2913 120),(R (R Z6844 u28 28) u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z589,(R Z4293 u115 115),Z589,Z589⟩,⟨Z1385,Z5268,Z1385,Z1385⟩,⟨Z2202,Z5761,Z2202,Z2202⟩,⟨(R Z3259 u125 125),Z7050,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R Z7491 u28 28),(R u65 Z68 65)⟩,⟨Z811,Z4559,Z811,Z811⟩,⟨(R u65 Z1700 65),(R (R Z5410 u115 115) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,Z6018,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z327 71),Z3753,(R Z7814 u108 108),(R u71 Z327 71)⟩,⟨Z1053,Z4776,Z1053,Z1053⟩,⟨Z1903,Z5598,Z1903,Z1903⟩,⟨Z2629,(R Z6690 u108 108),Z2629,Z2629⟩⟩,⟨⟨Z482,Z4014,Z482,Z482⟩,⟨(R u120 Z1228 120),(R Z4887 u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2059 120),(R (R Z5691 u100 100) u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2952 121),(R Z6874 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4350 u115 115),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1443 u124 124),Z5291,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R Z2240 u108 108),(R Z5784 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3326,(R Z7163 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z163,Z3616,(R (R Z7593 u28 28) u108 108),Z163⟩,⟨Z864,(R Z4602 u115 115),Z864,Z864⟩,⟨Z1743,(R Z5450 u100 100),Z1743,Z1743⟩,⟨Z2443,Z6246,Z2443,Z2443⟩⟩,⟨⟨(R u7 Z343 7),Z3808,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1108,Z4798,Z1108,Z1108⟩,⟨Z1937,Z5616,Z1937,Z1937⟩,⟨(R (R Z2767 u118 118) u125 125),Z6750,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z522,Z4215,Z522,Z522⟩,⟨Z1288,Z5211,Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z5716,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),Z6895,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z705,(R Z4450 u115 115),Z705,Z705⟩,⟨Z1572,Z5320,Z1572,Z1572⟩,⟨Z2257,(R Z5810 u115 115),Z2257,Z2257⟩,⟨Z3380,(R Z7248 u28 28),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,(R (R Z7253 u28 28) u108 108),(R u1 Z6 1)⟩,⟨(R u7 Z716 7),Z4466,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1581 93),(R Z5346 u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2262,Z5819,Z2262,Z2262⟩⟩,⟨⟨(R u84 Z184 84),Z3633,Z7613,(R u84 Z184 84)⟩,⟨(R u84 Z892 84),(R Z4625 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5457,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2450,Z6302,Z2450,Z2450⟩⟩,⟨⟨(R u71 Z364 71),Z3833,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4811 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1954,(R Z5623 u124 124),Z1954,Z1954⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6759,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z535,Z4228,Z535,Z535⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5236,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z5721,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z6910,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3445,(R Z7407 u108 108),(R u65 Z24 65)⟩,⟨Z754,(R Z4497 u100 100),Z754,Z754⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5369,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2342 u125 125),(R Z5846 u115 115),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R Z272 u14 14),Z3668,(R Z7727 u108 108),(R Z272 u14 14)⟩,⟨(R u84 Z945 84),(R (R Z4675 u114 114) u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1814 u100 100) u115 115),Z5477,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2489,(R Z6434 u108 108),Z2489,Z2489⟩⟩,⟨⟨(R u65 Z421 65),Z3881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R (R Z4843 u100 100) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),(R Z5656 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2854 120),Z6811,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z564,Z4278,Z564,Z564⟩,⟨Z1369,(R Z5254 u100 100),Z1369,Z1369⟩,⟨(R Z2183 u108 108),(R Z5743 u115 115),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6996 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R Z7452 u28 28),(R u1 Z40 1)⟩,⟨Z791,(R Z4531 u114 114),Z791,Z791⟩,⟨(R u1 Z1663 1),Z5396,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z5970,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z315 7),Z3725,(R (R Z7759 u28 28) u108 108),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4707 u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1844 u52 52),(R Z5502 u115 115),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2521 57),Z6602,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u78 Z467 78),Z3971,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z4867,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2030,(R Z5676 u100 100),Z2030,Z2030⟩,⟨(R u120 Z2924 120),(R Z6852 u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R Z597 u108 108),Z4310,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1391,(R Z5275 u124 124),Z1391,Z1391⟩,⟨Z2213,(R Z5768 u114 114),Z2213,Z2213⟩,⟨(R u126 Z3293 126),(R Z7097 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R Z7548 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z827 1),(R Z4567 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z5434,Z1712,Z1712⟩,⟨Z2430,(R Z6086 u108 108),Z2430,Z2430⟩⟩,⟨⟨(R u71 Z332 71),Z3760,(R Z7837 u108 108),(R u71 Z332 71)⟩,⟨(R u93 Z1064 93),Z4783,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1919,(R Z5603 u115 115),Z1919,Z1919⟩,⟨(R Z2637 u52 52),Z6731,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z490,(R Z4028 u114 114),Z490,Z490⟩,⟨(R u57 Z1250 57),(R Z4893 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2076 120),(R (R Z5698 u100 100) u115 115),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4421 u100 100),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5297,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2246,(R Z5794 u124 124),Z2246,Z2246⟩,⟨Z3351,(R Z7198 u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,Z7262,(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R Z4476 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1588,(R Z5353 u100 100),Z1588,Z1588⟩,⟨Z2310,(R Z5824 u114 114),Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3642,(R Z7629 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z904 84),Z4635,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1767,(R Z5462 u124 124),Z1767,Z1767⟩,⟨Z2454,Z6326,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z368 71),Z3854,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),Z4829,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,(R Z5632 u114 114),Z1963,Z1963⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6775 u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z544,(R Z4235 u115 115),Z544,Z544⟩,⟨(R Z1337 u94 94),Z5240,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2131,Z5728,Z2131,Z2131⟩,⟨(R (R Z3069 u115 115) u124 124),(R Z6942 u108 108),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,(R Z7419 u108 108),(R u65 Z28 65)⟩,⟨Z775,(R Z4510 u100 100),Z775,Z775⟩,⟨Z1638,(R Z5376 u114 114),Z1638,Z1638⟩,⟨(R Z2347 u125 125),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z289,Z3691,(R Z7735 u28 28),Z289⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4679 u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1819,Z5484,Z1819,Z1819⟩,⟨(R Z2501 u108 108),Z6502,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u65 Z428 65),Z3885,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z4848 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),(R (R Z5661 u100 100) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2865,(R Z6825 u108 108),Z2865,Z2865⟩⟩,⟨⟨Z574,Z4286,Z574,Z574⟩,⟨Z1374,Z5259,Z1374,Z1374⟩,⟨(R Z2188 u108 108),(R Z5752 u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3246,(R Z7018 u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z7468,(R u1 Z44 1)⟩,⟨(R u78 Z798 78),Z4539,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u1 Z1674 1),(R Z5401 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2407,(R Z5990 u28 28),Z2407,Z2407⟩⟩,⟨⟨(R u71 Z319 71),Z3733,(R Z7778 u108 108),(R u71 Z319 71)⟩,⟨Z1023,Z4719,Z1023,Z1023⟩,⟨Z1893,(R Z5587 u100 100),Z1893,Z1893⟩,⟨(R u121 Z2551 121),Z6618,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u78 Z473 78),Z3990,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z4872,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2048,(R (R Z5681 u100 100) u114 114),Z2048,Z2048⟩,⟨(R u57 Z2941 57),(R Z6859 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),Z4327,(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨Z1423,(R Z5280 u115 115),Z1423,Z1423⟩,⟨Z2232,(R (R Z5774 u114 114) u115 115),Z2232,Z2232⟩,⟨(R u126 Z3306 126),(R Z7132 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3579,(R Z7578 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),Z4574,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,Z5442,Z1724,Z1724⟩,⟨Z2434,Z6138,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z336 7),Z3776,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z4788,Z1077,Z1077⟩,⟨Z1923,Z5608,Z1923,Z1923⟩,⟨Z2735,Z6740,Z2735,Z2735⟩⟩,⟨⟨Z499,(R Z4042 u124 124),Z499,Z499⟩,⟨(R u121 Z1270 121),(R Z5196 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z5704 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6888,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z693 78),Z4427,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5302 u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2250,Z5798,Z2250,Z2250⟩,⟨Z3357,(R Z7217 u28 28),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,Z7275,(R u1 Z16 1)⟩,⟨(R u71 Z739 71),(R Z4485 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1592 93),(R (R Z5357 u100 100) u114 114),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5833 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3649,(R Z7689 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z928,(R Z4652 u114 114),Z928,Z928⟩,⟨Z1773,(R Z5467 u114 114),Z1773,Z1773⟩,⟨Z2472,(R Z6362 u28 28),Z2472,Z2472⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨(R u7 Z1145 7),(R Z4833 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1974 u118 118),(R Z5639 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2838,Z6786,Z2838,Z2838⟩⟩,⟨⟨Z548,(R Z4247 u124 124),Z548,Z548⟩,⟨Z1341,Z5246,Z1341,Z1341⟩,⟨Z2151,(R Z5733 u115 115),Z2151,Z2151⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6967 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,Z7437,(R u65 Z32 65)⟩,⟨(R Z780 u14 14),Z4518,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1649,Z5383,Z1649,Z1649⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z5862 u114 114) u124 124),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R u78 Z293 78),Z3708,(R Z7743 u28 28),(R u78 Z293 78)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4688 u114 114) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1825,Z5490,Z1825,Z1825⟩,⟨(R Z2505 u108 108),Z6522,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z440,Z3923,Z440,Z440⟩,⟨(R Z1203 u20 20),(R Z4857 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z5666 u100 100) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z580,(R Z4290 u114 114),Z580,Z580⟩,⟨Z1378,Z5264,Z1378,Z1378⟩,⟨Z2196,Z5757,Z2196,Z2196⟩,⟨Z3256,Z7038,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R Z7475 u108 108),(R u65 Z65 65)⟩,⟨Z802,Z4552,Z802,Z802⟩,⟨(R u65 Z1694 65),(R (R Z5406 u114 114) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,Z6006,Z2413,Z2413⟩⟩,⟨⟨(R u71 Z324 71),Z3741,Z7800,(R u71 Z324 71)⟩,⟨(R Z1047 u29 29),Z4773,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1899,(R (R Z5592 u100 100) u114 114),Z1899,Z1899⟩,⟨(R u54 Z2579 54),Z6642,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u78 Z479 78),Z4006,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1225 84),(R Z4877 u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2055 u56 56),(R (R Z5687 u100 100) u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6865 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4342,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u84 Z1431 84),(R Z5286 u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2237 u108 108),(R Z5779 u115 115),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3321,Z7153,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3613,(R Z7590 u28 28),Z141⟩,⟨(R u65 Z854 65),Z4586,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,(R Z5447 u100 100),Z1734,Z1734⟩,⟨Z2439,Z6202,Z2439,Z2439⟩⟩,⟨⟨(R u7 Z340 7),Z3803,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u54 Z1089 54),(R Z4793 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1931,(R Z5612 u115 115),Z1931,Z1931⟩,⟨Z2761,Z6745,Z2761,Z2761⟩⟩,⟨⟨Z515,(R Z4206 u100 100),Z515,Z515⟩,⟨(R u121 Z1277 121),(R Z5202 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),(R Z5711 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),Z6892,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4443,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1562,(R Z5308 u124 124),Z1562,Z1562⟩,⟨Z2254,(R (R Z5805 u114 114) u124 124),Z2254,Z2254⟩,⟨Z3375,(R Z7238 u28 28),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,(R Z7322 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),(R (R Z4491 u100 100) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1598,Z5363,Z1598,Z1598⟩,⟨Z2332,(R Z5839 u114 114),Z2332,Z2332⟩⟩,⟨⟨(R Z268 u14 14),Z3656,(R Z7708 u108 108),(R Z268 u14 14)⟩,⟨(R Z940 u20 20),Z4659,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1789,Z5472,Z1789,Z1789⟩,⟨(R Z2479 u64 64),Z6390,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z3866,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1158 71),(R Z4838 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),(R Z5648 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2848 u56 56),Z6790,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z555,(R Z4266 u100 100),Z555,Z555⟩,⟨Z1361,(R Z5250 u100 100),Z1361,Z1361⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5738 u114 114) u115 115),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z6985,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R Z7446 u28 28),(R u1 Z36 1)⟩,⟨(R Z784 u14 14),Z4525,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R Z1655 u94 94),Z5389,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2391 126),Z5954,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3715,(R (R Z7750 u28 28) u108 108),(R u7 Z306 7)⟩,⟨(R u84 Z1010 84),(R Z4695 u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1833,(R (R Z5497 u114 114) u124 124),Z1833,Z1833⟩,⟨(R u57 Z2512 57),(R Z6550 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z456,Z3943,Z456,Z456⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z4862 u114 114),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2019 71),(R Z5672 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2914 120),(R Z6845 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z593,(R Z4295 u115 115),Z593,Z593⟩,⟨Z1386,Z5269,Z1386,Z1386⟩,⟨Z2204,(R Z5762 u114 114),Z2204,Z2204⟩,⟨(R Z3260 u125 125),(R Z7072 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,Z7506,(R u65 Z69 65)⟩,⟨(R u1 Z814 1),Z4562,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5411 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2426,Z6026,Z2426,Z2426⟩⟩,⟨⟨(R u71 Z328 71),Z3754,(R Z7823 u108 108),(R u71 Z328 71)⟩,⟨(R u93 Z1054 93),Z4777,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1905,Z5599,Z1905,Z1905⟩,⟨Z2632,(R Z6698 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u78 Z483 78),Z4018,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1235,Z4888,Z1235,Z1235⟩,⟨(R u120 Z2064 120),(R Z5692 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2953 121),Z6875,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4351 u115 115),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1484 93),(R Z5292 u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z5785,Z2241,Z2241⟩,⟨Z3333,(R Z7167 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3618,(R Z7594 u28 28),(R Z164 u20 20)⟩,⟨Z869,(R Z4603 u115 115),Z869,Z869⟩,⟨Z1756,(R (R Z5452 u100 100) u124 124),Z1756,Z1756⟩,⟨Z2444,(R Z6254 u28 28),Z2444,Z2444⟩⟩,⟨⟨(R u7 Z344 7),Z3818,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,(R Z4801 u100 100),Z1114,Z1114⟩,⟨(R u54 Z1940 54),Z5618,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6753,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z523,Z4218,Z523,Z523⟩,⟨Z1296,(R Z5216 u114 114),Z1296,Z1296⟩,⟨(R u121 Z2115 121),Z5717,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),Z6896,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4451 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u29 29),(R Z5321 u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2258,(R Z5812 u124 124),Z2258,Z2258⟩,⟨Z3382,(R Z7249 u28 28),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42087 ok42087)
