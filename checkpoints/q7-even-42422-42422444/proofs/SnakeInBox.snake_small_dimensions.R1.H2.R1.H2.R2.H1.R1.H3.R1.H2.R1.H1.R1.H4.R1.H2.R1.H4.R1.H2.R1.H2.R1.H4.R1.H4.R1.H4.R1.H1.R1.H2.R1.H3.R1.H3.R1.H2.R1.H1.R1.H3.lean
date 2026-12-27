import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35088 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 53328528777241) (lf 8855401009271242670104) (lf 53328528777241) (lf 53328528777241)) (node (lf 139650796011694) (lf 8634085131775761973300) (lf 139650796011694) (lf 139650796011694)) (node (lf 12986944728738332016672) (lf 8781316788803793485836) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 6198790635083801870468) (lf 3408249) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875298467) (lf 8634085118581622439964) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 9371999931821271629878) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 7453367393773962166294) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1237139) (lf 963870384875814966) (lf 1237139) (lf 1237139)) (node (lf 103915728511117) (lf 8634058103580927934504) (lf 103915728511117) (lf 103915728511117)) (node (lf 46734814781461) (lf 8634085149367948017748) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 8781541996272953114686) (lf 974931) (lf 974931))) (node (node (lf 88520954929301) (lf 6715371531134182948888) (lf 88520954929301) (lf 88520954929301)) (node (lf 103366241058964) (lf 8634103141776224976940) (lf 103366241058964) (lf 103366241058964)) (node (lf 16711884953) (lf 8855473108646722584676) (lf 16711884953) (lf 16711884953)) (lf 3162383))) (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 9150611964845915668504) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 9150666023434607001652) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806307) (lf 7010438369321756573716) (lf 6778806307) (lf 6778806307))) (node (node (lf 112710479093893) (lf 136348502523915) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786647049) (lf 8264916056523206393896) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398221003) (lf 8634085135074296856634) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856929895) (lf 8781505947684724785178) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 86321931657349) (lf 1035944471588290644) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468967) (lf 9372026945722454507560) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 8486484176279750525014) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693419988264484952) (lf 999907975236288582) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 50031738724379) (lf 8855211858086892765208) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120623157) (lf 8633895980591412068404) (lf 8120623157) (lf 8120623157)) (node (lf 120960977551514) (lf 9372063014101892137072) (lf 120960977551514) (lf 120960977551514)) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130211) (lf 8633850931400998748188) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377247941) (lf 8855355989767643299894) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 7969849205141493235732) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 954848891969896476) (lf 1187975) (lf 1187975)) (node (lf 92919873962120) (lf 9371756729744811786280) (lf 92919873962120) (lf 92919873962120)) (node (lf 120960038027460) (lf 8412679180088710447180) (lf 120960038027460) (lf 120960038027460)) (node (lf 132507192058031) (lf 8191327234213792120864) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 7822239236948668891180) (lf 62125695672361) (lf 62125695672361)) (node (lf 122060220711062) (lf 9372026971011221946454) (lf 122060220711062) (lf 122060220711062)) (lf 1720444884026638398)) (node (node (lf 15944730714125) (lf 7527091320773662916632) (lf 15944730714125) (lf 15944730714125)) (node (lf 172627486793770) (lf 8265060178308352278580) (lf 172627486793770) (lf 172627486793770)) (node (lf 69825498701915) (lf 6125039683181291503624) (lf 69825498701915) (lf 69825498701915)) (lf 3162411))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 8633895967397272535068) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 8855419040162426601526) (lf 15503843527) (lf 15503843527)) (node (lf 66527500754985) (lf 7969687076654419230742) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9731940489) (lf 819754091852234759) (lf 9731940489) (lf 9731940489)) (node (lf 837765199746654370) (lf 9371783751342576058408) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13893198023) (lf 8855491109851092566092) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 8781505954281794551846) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 1117021359509012586) (lf 1253401) (lf 1253401)) (node (lf 1080961229026295952) (lf 8855355984270085161004) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441764505) (lf 9150666044325327929434) (lf 119311441764505) (lf 119311441764505)) (lf 3162371)) (node (node (lf 8117414157133615939732) (lf 8412634115505134338072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058205) (lf 8043744285419708792884) (lf 12685058205) (lf 12685058205)) (node (lf 122610245099727) (lf 972852293282758664) (lf 122610245099727) (lf 122610245099727)) (lf 3359035)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 87046200935750735069642768) (lf 8412697165899917639704) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228259873) (lf 8486529193584326639668) (lf 4228259873) (lf 4228259873)) (node (lf 123710025179297) (lf 6493947545257412608012) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 614411) (lf 3506553) (lf 614411) (lf 614411)) (node (lf 8486322021408760414342) (lf 8634103132980131954716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 8043699252721969889338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772237994) (lf 972859989864153110) (lf 15772237994) (lf 15772237994))) (node (node (lf 29139004497941) (lf 1035927976698888203) (lf 29139004497941) (lf 29139004497941)) (node (lf 846773498580123788) (lf 8486511172588747358248) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12544182333624451366932) (lf 8634103163766457532500) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147495) (lf 104460584615998) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507017) (lf 8264898033328603856920) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691307031) (lf 8855491092258906521644) (lf 3691307031) (lf 3691307031)) (node (lf 1558297154224275530) (lf 9150639028225121796196) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293455))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 1351843) (lf 8855491081263790243864) (lf 1351843) (lf 1351843)) (node (lf 13758931139) (lf 7822257256844736544822) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 7969687075554907602964) (lf 1876069) (lf 1876069))) (node (node (lf 918820095555379332) (lf 810731504870522904) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 57727112224777) (lf 6715425583125804515368) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 8855464078357723643962) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 7010510433512864399392) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108257235077) (lf 1144030862645379156) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819243183) (lf 7822230229749414133804) (lf 12819243183) (lf 12819243183)) (node (lf 65427317907527) (lf 8486511197877514797142) (lf 65427317907527) (lf 65427317907527)) (node (lf 2040024) (lf 122052770775120) (lf 2040024) (lf 2040024))) (node (node (lf 102814874558611) (lf 7527082313574408159256) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120623129) (lf 7822257255745224917044) (lf 8120623129) (lf 8120623129)) (node (lf 14832853197) (lf 630578719991365640) (lf 14832853197) (lf 14832853197)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 7527082315773431414812) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 8412670160794827784246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 8191237155624174780436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 1053928083772227612) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 7896026211044618059816) (lf 58827831877675) (lf 58827831877675)) (node (lf 120960037978252) (lf 9150566957436944203852) (lf 120960037978252) (lf 120960037978252)) (node (lf 131407411994831) (lf 7010510435711887654948) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546404981246148614) (lf 1117015861950873696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62125695639569) (lf 8633895976193365557292) (lf 62125695639569) (lf 62125695639569)) (node (lf 48934106603545) (lf 8855446081551400173658) (lf 48934106603545) (lf 48934106603545)) (lf 140754603065566)) (node (node (lf 1279038238836817932) (lf 8264961083723387158552) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 8855355988668131672116) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909938767) (lf 8191075019440519381000) (lf 52232909938767) (lf 52232909938767)) (lf 3326251))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 9150422815860589019164) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 8634085132875273601078) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 7969714098252183502870) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456905) (lf 918833289090400308) (lf 11879456905) (lf 11879456905)) (node (lf 1053944579064422562) (lf 8855355982071061905448) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714439) (lf 9372026965513663807564) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913489) (lf 855777394668585002) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214797335) (lf 6198808653873847435288) (lf 2214797335) (lf 2214797335)) (node (lf 1482899) (lf 8412670155297269645356) (lf 1482899) (lf 1482899)) (node (lf 16711885015) (lf 8855464099248444571744) (lf 16711885015) (lf 16711885015)) (lf 3318163)) (node (node (lf 2214846491) (lf 8043735262827291246616) (lf 2214846491) (lf 2214846491)) (node (lf 4228341815) (lf 8634040095779488186420) (lf 4228341815) (lf 4228341815)) (node (lf 1144037465621479638) (lf 6051198665889813790732) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3506491)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 123705863905425) (lf 8486511163792654336024) (lf 123705863905425) (lf 123705863905425)) (node (lf 4765294659) (lf 9371972909123995729972) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942040) (lf 6493974566855176880140) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 22542605918217) (lf 8855491083462813499420) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 8634031091878768312378) (lf 120410282221763) (lf 120410282221763)) (node (lf 876589) (lf 7305631313796454940698) (lf 876589) (lf 876589))) (node (node (lf 46732801187861) (lf 1035930175722176523) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 8634103139577201721384) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 9150621005030519259220) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800663) (lf 8781623061066245931070) (lf 8523800663) (lf 8523800663))) (node (node (lf 119307817394313) (lf 9371702677753190219800) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819292327) (lf 6863008549512073887796) (lf 12819292327) (lf 12819292327)) (node (lf 12765570287405265141786) (lf 9372063007504822370404) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3277145) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 9372062965723380514840) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 8412553067204515938358) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047258149) (lf 7969714097152671875092) (lf 7047258149) (lf 7047258149))) (node (node (lf 253969) (lf 963853892201398296) (lf 253969) (lf 253969)) (node (lf 7046766601) (lf 7896017203845363302440) (lf 7046766601) (lf 7046766601)) (node (lf 42336231399437) (lf 8855491099955487916090) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332299202606) (lf 7969849211738563002400) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117110136348821) (lf 1035945568885194763) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 8412526040109193527340) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881991) (lf 8855464093750886432854) (lf 122610110881991) (lf 122610110881991)) (lf 1810621)) (node (node (lf 102265051635858) (lf 8264952076524132401176) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120606761) (lf 8486340042399976734772) (lf 8120606761) (lf 8120606761)) (node (lf 15101304989) (lf 7969660047360073564168) (lf 15101304989) (lf 15101304989)) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 8412526031313100505116) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736546106338197510) (lf 8043744286519220420662) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15973802150) (lf 909808493958610964) (lf 15973802150) (lf 15973802150))) (node (node (lf 1140957193) (lf 1008898684568207400) (lf 1140957193) (lf 1140957193)) (node (lf 102816082665643) (lf 8486322021404397453352) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 9150593979034708475980) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452495) (lf 8191210142822503530532) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118207768879251) (lf 1117018060974129252) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 8412553061706957799468) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769429) (lf 9150612001129799385178) (lf 66526963769429) (lf 66526963769429)) (lf 140203706269886)) (node (node (lf 121506572230805) (lf 8855256894083166552088) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325083) (lf 8043735278220454035508) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424395685918) (lf 7969849198544423469064) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309873))) (node (node (node (lf 9740061028098951421958) (lf 3359091) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 88859811120682653817520134) (lf 9150503880653881835548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564253833) (lf 8855464076158700388406) (lf 14564253833) (lf 14564253833)) (node (lf 13282196226605860044840) (lf 7305658333195195957270) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1543675923) (lf 1026919680147488820) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 8634031081983163662376) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 8634040113371674230868) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7583965233) (lf 7305793463174249873470) (lf 7583965233) (lf 7583965233))) (node (node (lf 5972893719) (lf 7822122132363240767512) (lf 5972893719) (lf 5972893719)) (node (lf 1532067) (lf 8855401020266358947884) (lf 1532067) (lf 1532067)) (node (lf 136904298930389) (lf 9150621011627589025888) (lf 136904298930389) (lf 136904298930389)) (lf 3211529)) (node (node (lf 2080595991) (lf 8634031073187070640152) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 8265123228703135580212) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 7010429357724455305228) (lf 1843297) (lf 1843297)) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 123156108116112) (lf 9371954879332323426328) (lf 123156108116112) (lf 123156108116112)) (node (lf 13624713411) (lf 9371981916323250487348) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909216) (lf 855760901994168332) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727649128487) (lf 9372062967922403770396) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314800843) (lf 9371909862027747311674) (lf 129207314800843) (lf 129207314800843)) (node (lf 827469) (lf 7969759136447480545306) (lf 827469) (lf 827469))) (node (node (lf 117108257235091) (lf 1117004866834595916) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 9150620980841263448104) (lf 3154468903) (lf 3154468903)) (node (lf 118761551593620) (lf 9150666041026793046100) (lf 118761551593620) (lf 118761551593620)) (node (lf 7986667575) (lf 999906875724660804) (lf 7986667575) (lf 7986667575))) (node (node (lf 972861642219094152) (lf 7822194189957278826520) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 104465886920854) (lf 8043600170231632674868) (lf 104465886920854) (lf 104465886920854)) (node (lf 122610245001371) (lf 9372063008604333998182) (lf 122610245001371) (lf 122610245001371)) (lf 3326231))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 8855193845887406506012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931077) (lf 9150422830154240180278) (lf 13758931077) (lf 13758931077)) (node (lf 1876164) (lf 7969786154746709934100) (lf 1876164) (lf 1876164))) (node (node (lf 385055) (lf 1116976279532273688) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 8486313014205142695976) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793849541) (lf 9372062984415078187066) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090831) (lf 7969876233336327274528) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7822230220957885309074) (lf 1035947767908483083) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8781505959783715651750) (lf 9150395803058917769260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122060287959238) (lf 9371981935014948159574) (lf 122060287959238) (lf 122060287959238)) (lf 69826438225983)) (node (node (lf 119859250946194) (lf 8855247886883911794712) (lf 119859250946194) (lf 119859250946194)) (node (lf 991257) (lf 9371783757939645825076) (lf 991257) (lf 991257)) (node (lf 8265136760400524181660) (lf 8191029983444245594120) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227943))) (node (node (node (lf 188423) (lf 3228009) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 9150395794262824747036) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893165251) (lf 9150548930943806783542) (lf 13893165251) (lf 13893165251)) (node (lf 66527500755045) (lf 8191327227616722354196) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957257) (lf 819749699241558060) (lf 5435957257) (lf 5435957257)) (node (lf 129205167038635) (lf 9371765736944066543656) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 9150611993433217990732) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 7231979452087373643814) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963853893275631750) (lf 1080990361923141643) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030800529) (lf 7896125292435443646508) (lf 132503030800529) (lf 132503030800529)) (node (lf 12691900407449987498008) (lf 9371981937213971415130) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 17249018097)) (node (node (lf 103914386137229) (lf 8412553050711841521688) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107381) (lf 8634031088580233429044) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862875) (lf 882780299124572168) (lf 140202833862875) (lf 140202833862875)) (lf 3424565))) (node (node (node (lf 92919001391241) (lf 3506547) (lf 92919001391241) (lf 92919001391241)) (node (lf 127004935774371) (lf 9150539909450900865052) (lf 127004935774371) (lf 127004935774371)) (node (lf 13289160840) (lf 9150620988537844842550) (lf 13289160840) (lf 13289160840)) (node (lf 7181262891) (lf 7969849206241004863510) (lf 7181262891) (lf 7181262891))) (node (node (lf 10134659219) (lf 1116991672695062580) (lf 10134659219) (lf 10134659219)) (node (lf 103915460059301) (lf 8855401018067335692328) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 8634058127770183745620) (lf 6107603027) (lf 6107603027)) (node (lf 140753663541424) (lf 8781532989073698357310) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5972893717) (lf 8855139800492854706200) (lf 5972893717) (lf 5972893717)) (node (lf 169328347742228) (lf 9150566939844758159404) (lf 169328347742228) (lf 169328347742228)) (node (lf 136903762026649) (lf 9371999954911015813216) (lf 136903762026649) (lf 136903762026649)) (lf 3326217)) (node (node (lf 6375596055) (lf 8043744270026546003992) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833775) (lf 9150566944242804670516) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332287299617) (lf 666609716033650700) (lf 53332287299617) (lf 53332287299617)) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 6509830173) (lf 9150548914451132366872) (lf 6509830173) (lf 6509830173)) (node (lf 1144019321196298414) (lf 8855446060660679245876) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1585320401054597152) (lf 7231799293808627335180) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 127005875364007) (lf 8855446047466539712540) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 9150666024534118629430) (lf 58829979623499) (lf 58829979623499)) (node (lf 15973834954) (lf 882787995705966614) (lf 15973834954) (lf 15973834954))) (node (node (lf 1269907) (lf 1008906381149601846) (lf 1269907) (lf 1269907)) (node (lf 103915460010125) (lf 8855419032465845207080) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 8855446078252865290324) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 7969903271426765963326) (lf 811091) (lf 811091))) (node (node (lf 84122774184073) (lf 7527028270378879615000) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 8855464070661142249516) (lf 1499191) (lf 1499191)) (node (lf 9150593986187843240088) (lf 9150621013826612281444) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3211535))) (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 9371972893730832941080) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 9372026952319524274228) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 7969669061156398088212) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552835717) (lf 702645113813434392) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727649128485) (lf 8412490009113151242280) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173263995074) (lf 8855446063959214129210) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 69826572574827) (lf 972862187813601306) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339658901) (lf 1035944469373550603) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 9372062974519473537064) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 8855419057754612645974) (lf 52232775720983) (lf 52232775720983)) (node (lf 17181909208) (lf 8191327255104513048646) (lf 17181909208) (lf 17181909208))) (node (node (lf 85231410240267290920763402) (lf 9150359763266782461976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 450601) (lf 8855256909476329340980) (lf 450601) (lf 450601)) (node (lf 122060489179290) (lf 5460866824533992112136) (lf 122060489179290) (lf 122060489179290)) (lf 3375389))) (node (node (node (lf 11074084997) (lf 3293535) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 9150359765465805717532) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289221) (lf 9150503894947532996662) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 855765300040679444) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433745) (lf 963856091224653852) (lf 1433745) (lf 1433745)) (node (lf 96768366002312) (lf 6863008542915004121128) (lf 96768366002312) (lf 96768366002312)) (node (lf 112713499443340) (lf 8634040108973627719756) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735759) (lf 972865487422292000) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47832447000599) (lf 1035951066443415563) (lf 47832447000599) (lf 47832447000599)) (node (lf 7583703085) (lf 8043600165833586163756) (lf 7583703085) (lf 7583703085)) (node (lf 1777753) (lf 9372062999808240975958) (lf 1777753) (lf 1777753)) (lf 141304358887647)) (node (node (lf 18143888187405) (lf 7822239225953552613400) (lf 18143888187405) (lf 18143888187405)) (node (lf 172627486793754) (lf 8412634130898297126964) (lf 172627486793754) (lf 172627486793754)) (node (lf 53332690001999) (lf 7010483398720960593928) (lf 53332690001999) (lf 53332690001999)) (lf 3195179))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 9150404801462079504412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 9150566945342316298294) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642341) (lf 6125039690877872898070) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715085) (lf 819754097288069172) (lf 10805715085) (lf 10805715085)) (node (lf 1053937981860438178) (lf 8043699242826365239336) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14966972619) (lf 9150639015030982262860) (lf 14966972619) (lf 14966972619)) (node (lf 7584211049) (lf 7969885243834116915238) (lf 7584211049) (lf 7584211049))) (node (node (lf 18143619768341) (lf 1144042957273284714) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499317) (lf 9150503889449974857772) (lf 1499317) (lf 1499317)) (node (lf 15101272279) (lf 9372026973210245202010) (lf 15101272279) (lf 15101272279)) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 8855355973274968883224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 8265105214304626065460) (lf 12684992669) (lf 12684992669)) (node (lf 140202699612375) (lf 5534689831825006821388) (lf 140202699612375) (lf 140202699612375)) (lf 3391803)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 88521223381137) (lf 9150566928849641881624) (lf 88521223381137) (lf 88521223381137)) (node (lf 401441) (lf 8634103146174271488052) (lf 401441) (lf 401441)) (node (lf 141302345490593) (lf 7010456379322219577356) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 8486322024707362447494) (lf 8855464061865049227292) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 113813212455107) (lf 8855355991966666555450) (lf 113813212455107) (lf 113813212455107)) (node (lf 925803) (lf 6125039693076896153626) (lf 925803) (lf 925803))) (node (node (lf 46731190542357) (lf 1053942377423388726) (lf 46731190542357) (lf 46731190542357)) (node (lf 846771849111306380) (lf 8855446054063609479208) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531270608053633044) (lf 8855464092651374805076) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147479) (lf 1071961172301447230) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954912905) (lf 8412471985918548705304) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638307581975) (lf 9150638997438796218412) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 9371999957110039068772) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326223))) (node (node (node (lf 873787397950718084) (lf 3408215) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 9150638986443679940632) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 7896044233139708969014) (lf 14295802051) (lf 14295802051)) (node (lf 7047258211) (lf 6493974571253223391252) (lf 7047258211) (lf 7047258211))) (node (node (lf 918828891648401540) (lf 810731499300257803) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288670217) (lf 6862999535715749363752) (lf 3288670217) (lf 3288670217)) (node (lf 5436448843) (lf 9150611983537613340730) (lf 5436448843) (lf 5436448843)) (node (lf 69826438324303) (lf 7010555469509138186272) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136316053) (lf 981902375571374166) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 7896017206044386557996) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 8855446079352376918102) (lf 52232641372183) (lf 52232641372183)) (node (lf 17181909208) (lf 999917871512141912) (lf 17181909208) (lf 17181909208))) (node (node (lf 120407060603027) (lf 7822230218754297856024) (lf 120407060603027) (lf 120407060603027)) (node (lf 434217) (lf 8043618184630142189620) (lf 434217) (lf 434217)) (node (lf 14832853149) (lf 5534689829625983565832) (lf 14832853149) (lf 14832853149)) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 7822230220953321111580) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 8634031089679745056822) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 8781532965983954173972) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695919) (lf 1116978478555529244) (lf 1695919) (lf 1695919)) (node (lf 90067113590792198824411146) (lf 8043600163634562908200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 9371927886321861476428) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 747687705076613156) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279848181766) (lf 1144037459715145824) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 91882494582086001678942224) (lf 8855256905078282829868) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769431) (lf 9150593986731289870426) (lf 66526963769431) (lf 66526963769431)) (lf 140754603065534)) (node (node (lf 1279039888305586188) (lf 8412535036313332006936) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105016045559963) (lf 9150503893848021368884) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 720650714149552136) (lf 69825364451415) (lf 69825364451415)) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 3309935) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540153895) (lf 9371783744745506291740) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 9150593966940080570422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 8191075027137100775446) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11879587985) (lf 954862086109429812) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 9150503887250951602216) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 9372062994310682837068) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913457) (lf 8781505956480817807402) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48930482233367) (lf 6641530511643681980440) (lf 48930482233367) (lf 48930482233367)) (node (lf 1532087) (lf 9150539918246993887276) (lf 1532087) (lf 1532087)) (node (lf 14564384921) (lf 9150612004428334268512) (lf 14564384921) (lf 14564384921)) (lf 3350935)) (node (node (lf 2214846487) (lf 8265096191712208519192) (lf 2214846487) (lf 2214846487)) (node (lf 4228341791) (lf 8855401024664405458996) (lf 4228341791) (lf 4228341791)) (node (lf 1144037465621479630) (lf 6124985642184786214924) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522875)))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (node (lf 88521156264080) (lf 8634085116382599184408) (lf 88521156264080) (lf 88521156264080)) (node (lf 5033730115) (lf 8634112153373526245428) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714764448) (lf 7010483400919983849484) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727112241189) (lf 9150638988642703196188) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206375243971) (lf 9150539925943575281722) (lf 129206375243971) (lf 129206375243971)) (node (lf 925797) (lf 7969714100451206758426) (lf 925797) (lf 925797))) (node (node (lf 46732801122309) (lf 1116994971229945914) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288719399) (lf 8855464068462118993960) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 8855491114249139077204) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 999903577860980798) (lf 8523800631) (lf 8523800631))) (node (node (lf 720660063086346376) (lf 6641602569237720039448) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819292311) (lf 7527091336166825705524) (lf 12819292311) (lf 12819292311)) (node (lf 122610379350219) (lf 9150639029324633423974) (lf 122610379350219) (lf 122610379350219)) (lf 3227927))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 6641584557038233780252) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182403) (lf 8486340043499488362550) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 8191075026037589147668) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385041) (lf 1008889888475185176) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 8043591156435308150824) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448837) (lf 9150639005135377612858) (lf 5436448837) (lf 5436448837)) (node (lf 110621361574202983892762670) (lf 855771897110446112) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117110136283269) (lf 1053959969609433174) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226791) (lf 8486313016404165951532) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881943) (lf 9150611998930776129622) (lf 122610110881943) (lf 122610110881943)) (lf 17181671612)) (node (node (lf 119857237680274) (lf 8412526029114077249560) (lf 119857237680274) (lf 119857237680274)) (node (lf 8120606745) (lf 8633913994989921583156) (lf 8120606745) (lf 8120606745)) (node (lf 14832804045) (lf 5903633718300100444168) (lf 14832804045) (lf 14832804045)) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905424130181) (lf 8486313007608072929308) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504384708614) (lf 8412679167994082541622) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503769766) (lf 7969903248337021779988) (lf 15503769766) (lf 15503769766))) (node (node (lf 5435957261) (lf 1035920282332479528) (lf 5435957261) (lf 5435957261)) (node (lf 129204361732267) (lf 8633895973994342301736) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 8486529206778466173004) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 855774096133701668) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782161559) (lf 1117018059967332363) (lf 118209782161559) (lf 118209782161559)) (node (lf 97318390276241) (lf 9150422824656682041388) (lf 97318390276241) (lf 97318390276241)) (node (lf 53332287332377) (lf 9371972930014716657754) (lf 53332287332377) (lf 53332287332377)) (lf 17249067257)) (node (node (lf 88521223348365) (lf 9150404799263056248856) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911211163) (lf 8265096207105371308084) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658223678075989245982) (lf 855758702970912776) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326257))) (node (node (node (lf 92919001325701) (lf 3391859) (lf 92919001325701) (lf 92919001325701)) (node (lf 88859811120685952419553286) (lf 8043735265026314502172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564237449) (lf 9150611981338590085174) (lf 14564237449) (lf 14564237449)) (node (lf 13282196226605860028456) (lf 7969741119849947774998) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1812111379) (lf 1035926877187244043) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292645) (lf 8855392010868080934952) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078771728) (lf 8855401042256591503444) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129454063665) (lf 7969876249829001691198) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143619751945) (lf 8264843990133075312664) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532051) (lf 9150548925446248644652) (lf 1532051) (lf 1532051)) (node (lf 123709622493337) (lf 9371981940512506298464) (lf 123709622493337) (lf 123709622493337)) (lf 3227913)) (node (node (lf 4228112411) (lf 8855392002071987912728) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 8412697181293080428596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018385) (lf 7231790286609372577804) (lf 53332690018385) (lf 53332690018385)) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 1335429) (lf 1335429)) (node (lf 123156108083344) (lf 8486529178191163850776) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624729795) (lf 8855491096656953032756) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214430691488) (lf 8191327223218675843084) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 112710479126669) (lf 3506559) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751782921) (lf 6641602578033813061672) (lf 2751782921) (lf 2751782921)) (node (lf 129207314768067) (lf 8634058113476532584506) (lf 129207314768067) (lf 129207314768067)) (node (lf 827437) (lf 7969786158045244817434) (lf 827437) (lf 827437))) (node (node (lf 99516339626131) (lf 963886877550231636) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 8855491090059883266088) (lf 4228243499) (lf 4228243499)) (node (lf 120960574849172) (lf 9372026969911710318676) (lf 120960574849172) (lf 120960574849172)) (node (lf 2039929) (lf 8191327254005001420868) (lf 2039929) (lf 2039929))) (node (node (lf 972865490711134344) (lf 8264916047727113371672) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 450613) (lf 8264961099116549947444) (lf 450613) (lf 450613)) (node (lf 122060556427466) (lf 9150666053121420951658) (lf 122060556427466) (lf 122060556427466)) (lf 3195163))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 9150341751067296202780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369674949) (lf 8043699250522946633782) (lf 15369674949) (lf 15369674949)) (node (lf 1876132) (lf 7231979442191768993812) (lf 1876132) (lf 1876132))) (node (node (lf 647199) (lf 1143997877296545816) (lf 647199) (lf 647199)) (node (lf 792726454291169416) (lf 8633886966795087544360) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 112713566560397) (lf 8412670172889455689804) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090799) (lf 8191237162221244547104) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230218758660702340) (lf 1117012563415990362) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1450033) (lf 9371756731943835041836) (lf 1450033) (lf 1450033)) (node (lf 122060287959190) (lf 8855491115348650704982) (lf 122060287959190) (lf 122060287959190)) (lf 1720444884563640414)) (node (node (lf 1286173) (lf 9150395792063801491480) (lf 1286173) (lf 1286173)) (node (lf 8120508441) (lf 7822338320538517733428) (lf 8120508441) (lf 8120508441)) (node (lf 1826911) (lf 675614717875765256) (lf 1826911) (lf 1826911)) (lf 3260711))) (node (node (node (lf 319495) (lf 3309929) (lf 319495) (lf 319495)) (node (lf 125906229436549) (lf 6863008536317934354460) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430036163) (lf 9371909859828724056118) (lf 14430036163) (lf 14430036163)) (node (lf 57731273498665) (lf 8781623037976501747732) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288604689) (lf 1008900883591462956) (lf 3288604689) (lf 3288604689)) (node (lf 129204361715875) (lf 8264979106917989695528) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989319) (lf 9371972922318135263308) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762365821102) (lf 7969849215037097885734) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7896026202252887867526) (lf 1117019160485757030) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 797232803100295312) (lf 8265060173910305767468) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709622509781) (lf 8855491117547673960538) (lf 123709622509781) (lf 123709622509781)) (lf 17249018081)) (node (node (lf 121506572181645) (lf 9150422813661565763608) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107373) (lf 8855392017465150701620) (lf 12685107373) (lf 12685107373)) (node (lf 123710025162959) (lf 8191246156226359771144) (lf 123710025162959) (lf 123710025162959)) (lf 3506485))) (node (node (node (lf 10268844169) (lf 3539315) (lf 10268844169) (lf 10268844169)) (node (lf 100617059377319) (lf 9150548916650155622428) (lf 100617059377319) (lf 100617059377319)) (node (lf 118760544960648) (lf 9371981917422762115126) (lf 118760544960648) (lf 118760544960648)) (node (lf 61030076604459) (lf 8191210135125922136086) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403094675) (lf 1144013270459334708) (lf 10403094675) (lf 10403094675)) (node (lf 95119232770189) (lf 9150548923247225389096) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 9150566961834990714964) (lf 6107619411) (lf 6107619411)) (node (lf 16175186096) (lf 7969885257028256448574) (lf 16175186096) (lf 16175186096))) (node (node (lf 2214797321) (lf 9150287705672744402968) (lf 2214797321) (lf 2214797321)) (node (lf 12685058213) (lf 8412724198492798189612) (lf 12685058213) (lf 12685058213)) (node (lf 16711950553) (lf 9150666047623862812768) (lf 16711950553) (lf 16711950553)) (lf 3178765)) (node (node (lf 6375858207) (lf 8265105198911463276568) (lf 6375858207) (lf 6375858207)) (node (lf 105015844192430) (lf 9371927873127721943092) (lf 105015844192430) (lf 105015844192430)) (node (lf 1585320401457315920) (lf 7969660049559096819724) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 6509830169) (lf 9371909843336049639448) (lf 6509830169) (lf 6509830169)) (node (lf 516145) (lf 9150593965840568942644) (lf 516145) (lf 516145)) (node (lf 123710025212065) (lf 7453160222693544607756) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 6715398561535624495238) (lf 9150593952646429409308) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979639883) (lf 9372026953419035902006) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973834922) (lf 909809593470238742) (lf 15973834922) (lf 15973834922))) (node (node (lf 1220629) (lf 1026920779659116598) (lf 1220629) (lf 1220629)) (node (lf 846773498580123812) (lf 9150566937645734903848) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531272257522516036) (lf 9150593983432754987092) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 203417570787410) (lf 972881979022901310) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 88520954929289) (lf 7822176175558769311768) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228309031) (lf 9150611975841031946284) (lf 4228309031) (lf 4228309031)) (node (lf 1794139) (lf 9371981942711529554020) (lf 1794139) (lf 1794139)) (lf 3244303))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 8855473066865280729112) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021381) (lf 9372062981116543303732) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913024067) (lf 8191029990041315360788) (lf 6913024067) (lf 6913024067))) (node (node (lf 112711552966797) (lf 756688302966505483) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751766537) (lf 8855211866882985787432) (lf 2751766537) (lf 2751766537)) (node (lf 1053962173398212802) (lf 9150593969139103825978) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 69826572574823) (lf 8191327230915257237530) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525703317) (lf 1053958870097805396) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 6715425585324827770924) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 9150566962934502342742) (lf 48934106488855) (lf 48934106488855)) (node (lf 2097401) (lf 972886378143219782) (lf 2097401) (lf 2097401))) (node (node (lf 85232590831888008332066826) (lf 6715425574329711493144) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 450585) (lf 9150404814656219037748) (lf 450585) (lf 450585)) (node (lf 15101305051) (lf 7231754255613330292744) (lf 15101305051) (lf 15101305051)) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 6715425576528734748700) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 7896161326730020814902) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 8781505944386189901844) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 1026906486007955484) (lf 1695889) (lf 1695889)) (node (lf 96768365985928) (lf 7527091329569755938856) (lf 96768365985928) (lf 96768365985928)) (node (lf 120960038027404) (lf 9150548943038434689100) (lf 120960038027404) (lf 120960038027404)) (node (lf 140203907735727) (lf 999887085186564128) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84022336846697872777953286) (lf 1053965467167572064) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672337) (lf 8264961094718503436332) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348821) (lf 8412724223781565628506) (lf 53332287348821) (lf 53332287348821)) (lf 141304358887615)) (node (node (lf 1279039888305635348) (lf 7896026202248525037592) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814563866) (lf 8486421107193269551156) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701911) (lf 7305631303900850290696) (lf 69825498701911) (lf 69825498701911)) (lf 3244331))) (node (node (node (lf 1630343) (lf 3244399) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 9371765730346996776988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486173379) (lf 9371927874227233570870) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227497) (lf 7010483406417541988374) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456909) (lf 819754091852234763) (lf 11879456909) (lf 11879456909)) (node (lf 1053944579064430763) (lf 8412634124301227360296) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040714443) (lf 9371999943915899535436) (lf 16040714443) (lf 16040714443)) (node (lf 7584211025) (lf 999890383050244134) (lf 7584211025) (lf 7584211025))) (node (node (lf 1677910037) (lf 1117024658043895920) (lf 1677910037) (lf 1677910037)) (node (lf 1532085) (lf 9371864818334892130348) (lf 1532085) (lf 1532085)) (node (lf 136904298930391) (lf 9372063002007264231514) (lf 136904298930391) (lf 136904298930391)) (lf 3227907)) (node (node (lf 8117414155484147122316) (lf 9150503878454858579992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 851282596235411612) (lf 8412679166894570913844) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 140202699579599) (lf 5682263784414951669772) (lf 140202699579599) (lf 140202699579599)) (lf 3440955)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 123705863938201) (lf 9371927857734559154200) (lf 123705863938201) (lf 123705863938201)) (node (lf 175926021586976) (lf 8855464075059188760628) (lf 175926021586976) (lf 175926021586976)) (node (lf 123709890961569) (lf 7453178237092054122508) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 9150611967044938924060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 9150503897146556252218) (lf 120410416455883) (lf 120410416455883)) (node (lf 876645) (lf 6493974574551758274586) (lf 876645) (lf 876645))) (node (node (lf 46732801155093) (lf 1116992772206690358) (lf 46732801155093) (lf 46732801155093)) (node (lf 846773498580074636) (lf 9150593959243499175976) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531272257522401300) (lf 9150611997831264501844) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147447) (lf 8191327250706466537534) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307817394325) (lf 8855193843688383250456) (lf 119307817394325) (lf 119307817394325)) (node (lf 65424633159703) (lf 9150666019036560490540) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224209946) (lf 9150666049822886068324) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195157))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 9150666008041444212760) (lf 1368227) (lf 1368227)) (node (lf 15369543875) (lf 8043618185729653817398) (lf 15369543875) (lf 15369543875)) (node (lf 6778806341) (lf 7010483405318030360596) (lf 6778806341) (lf 6778806341))) (node (node (lf 918828892453732493) (lf 819738704125280280) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7046832169) (lf 7527082322370501181480) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 9371972912422530613306) (lf 44535388921869) (lf 44535388921869)) (node (lf 110620845065368920025317422) (lf 7969786161343779700768) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626117) (lf 1008923973335646294) (lf 99516339626117) (lf 99516339626117)) (node (lf 11745452199) (lf 8043591158634331406380) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 9150593984532266614870) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105565)) (node (node (lf 120409073885339) (lf 7896017195049270280216) (lf 120409073885339) (lf 120409073885339)) (node (lf 434201) (lf 8264979113515059462196) (lf 434201) (lf 434201)) (node (lf 15101305045) (lf 5903624711100845686792) (lf 15101305045) (lf 15101305045)) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 125905692598437) (lf 8043591149838238384156) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687883331) (lf 9150539923744552026166) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 7969885233938512265236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113261375783046) (lf 810740300963545128) (lf 113261375783046) (lf 113261375783046)) (node (lf 90068884478223274941366282) (lf 8264961092519480180776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 8412724216084984234060) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485263) (lf 7305766427282834440228) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84023517546408279781031942) (lf 1035953265466703883) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318524526761) (lf 9150404810258172526636) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348761) (lf 8634103167064992415834) (lf 53332287348761) (lf 53332287348761)) (lf 140754602934462)) (node (node (lf 88521223397525) (lf 8486322012608304431128) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107355) (lf 9371864822732938641460) (lf 12685107355) (lf 12685107355)) (node (lf 69825364451407) (lf 7010510420318724866056) (lf 69825364451407) (lf 69825364451407)) (lf 3211569))) (node (node (node (lf 9740061023700435124228) (lf 3342703) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88858040197222780681601030) (lf 8412634117704157593628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564253893) (lf 8486529194683838267446) (lf 14564253893) (lf 14564253893)) (node (lf 13282160193960349040680) (lf 720658410730946582) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 792721505079361672) (lf 963869285364187188) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 26941055131685) (lf 7896161319033439420456) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 8265105231896812109908) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 7969849220534656024624) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677910025) (lf 6715317487938654404632) (lf 1677910025) (lf 1677910025)) (node (lf 1499299) (lf 8412679162496524402732) (lf 1499299) (lf 1499299)) (node (lf 136903762043033) (lf 9371972933313251541088) (lf 136903762043033) (lf 136903762043033)) (lf 3514795)) (node (node (lf 4228128799) (lf 8412670144302153367576) (lf 4228128799) (lf 4228128799)) (node (lf 8523341883) (lf 9150548929844295155764) (lf 8523341883) (lf 8523341883)) (node (lf 1144037465621446862) (lf 6272559594774731063308) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3162431)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837687255184) (lf 8855446045267516456984) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5033746499) (lf 8855473082258443518004) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397716005191840) (lf 7453340366678639755276) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288670247) (lf 9150666010240467468316) (lf 3288670247) (lf 3288670247)) (node (lf 129207314784459) (lf 9371900854828492554298) (lf 129207314784459) (lf 129207314784459)) (node (lf 925773) (lf 720660609754202138) (lf 925773) (lf 925773))) (node (node (lf 83417800140907063963435012) (lf 1144016568994218042) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 9150611973642008690728) (lf 4228259887) (lf 4228259887)) (node (lf 120960776315076) (lf 9150639019429028773972) (lf 120960776315076) (lf 120960776315076)) (node (lf 7986798679) (lf 8781650082664010203198) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969714099905612644488) (lf 6715389545532692463640) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282290327) (lf 7822239241346715402292) (lf 12282290327) (lf 12282290327)) (node (lf 122610379350171) (lf 9150666050922397696102) (lf 122610379350171) (lf 122610379350171)) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 6715371533333206204444) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295867589) (lf 8633913996089433210934) (lf 14295867589) (lf 14295867589)) (node (lf 6778560549) (lf 7969741118750436147220) (lf 6778560549) (lf 6778560549))) (node (node (lf 647185) (lf 1035911486239457304) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 8264952085320225423400) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 9150666026733141884986) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090855) (lf 8781505950983259668512) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6641530511650192507012) (lf 1117010364392734806) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 8633886968994110799916) (lf 16040452263) (lf 16040452263)) (node (lf 119311441649815) (lf 9371972927815693402198) (lf 119311441649815) (lf 119311441649815)) (lf 2089087)) (node (node (lf 119859250954395) (lf 8486313005409049673752) (lf 119859250954395) (lf 119859250954395)) (node (lf 335897) (lf 8855274923874838855732) (lf 335897) (lf 335897)) (node (lf 14832803997) (lf 7010438362724686807048) (lf 14832803997) (lf 14832803997)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 8633886960198017777692) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504854511622) (lf 8486466144289054965814) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 130857387475110) (lf 972858889278717972) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 2214731785) (lf 1035920280117379083) (lf 2214731785) (lf 2214731785)) (node (lf 102815948431523) (lf 8855256902879259574312) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 8634103159368411021388) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017742) (lf 8781505953182282924068) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 118209782145171) (lf 1053968765702455398) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833321) (lf 9371783753541599313964) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426865689) (lf 8634112174264247173210) (lf 66526426865689) (lf 66526426865689)) (lf 17249067249)) (node (node (lf 121506840682645) (lf 9371765728147973521432) (lf 121506840682645) (lf 121506840682645)) (node (lf 12550758555) (lf 8412670159695316156468) (lf 12550758555) (lf 12550758555)) (node (lf 123710025195735) (lf 8781505937789120135176) (lf 123710025195735) (lf 123710025195735)) (lf 3375413))) (node (node (node (lf 10268778629) (lf 3424627) (lf 10268778629) (lf 10268778629)) (node (lf 88859811120685952352403462) (lf 8412670146501176623132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14497136836) (lf 9371972910223507357750) (lf 14497136836) (lf 14497136836)) (node (lf 1925227) (lf 7231979443291280621590) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 1053941277911760948) (lf 1812127763) (lf 1812127763)) (node (lf 103915728511147) (lf 9150539916047970631720) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396716473473078755344) (lf 9150548947436481200212) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 141303419363505) (lf 8191237178713918963774) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214797333) (lf 8412417942723020161048) (lf 2214797333) (lf 2214797333)) (node (lf 837769598329962642) (lf 8412697176895033917484) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 16711885013) (lf 8855491120846208843872) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 6375596059) (lf 9150539907251877609496) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 8634058110177997701172) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018337) (lf 7305577262904345001996) (lf 53332690018337) (lf 53332690018337)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 8634103130781108699160) (lf 1335331) (lf 1335331)) (node (lf 111063963566275) (lf 9150639001836842729524) (lf 111063963566275) (lf 111063963566275)) (node (lf 6913040483) (lf 972854492306014220) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 7046766631) (lf 6715389554328785485864) (lf 7046766631) (lf 7046766631)) (node (lf 981897982156300482) (lf 9150566947541339553850) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 630829) (lf 7969849208440028119066) (lf 630829) (lf 630829))) (node (node (lf 117108525670547) (lf 1008922873824018516) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 9150638995239772962856) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573102740) (lf 9372062998708729348180) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147497) (lf 999906876395864132) (lf 8121147497) (lf 8121147497))) (node (node (lf 972865490711117960) (lf 8412490000317058220056) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691421737) (lf 8412535051706494795828) (lf 3691421737) (lf 3691421737)) (node (lf 122060556427418) (lf 9372026982006338224234) (lf 122060556427418) (lf 122060556427418)) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3162463) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552483) (lf 6715389547731715719196) (lf 95119098552483) (lf 95119098552483)) (node (lf 14295801989) (lf 8412634131997808754742) (lf 14295801989) (lf 14295801989)) (node (lf 15369535652) (lf 7453340371076686266388) (lf 15369535652) (lf 15369535652))) (node (node (lf 647215) (lf 810733703893778460) (lf 647215) (lf 647215)) (node (lf 96768366002340) (lf 8855247895680004816936) (lf 96768366002340) (lf 96768366002340)) (node (lf 121509793849485) (lf 8634031101774372962380) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735783) (lf 972865486348484640) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957683957892) (lf 1144034161180262490) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288703017) (lf 6863008545114027376684) (lf 3288703017) (lf 3288703017)) (node (lf 118761685827734) (lf 9150639020528540401750) (lf 118761685827734) (lf 118761685827734)) (lf 1720444884563640382)) (node (node (lf 18143888236565) (lf 9371756720948718764056) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 7896125296833490157620) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 5903651732698609958920) (lf 53332690034775) (lf 53332690034775)) (lf 3309863))) (node (node (node (lf 581639) (lf 3342697) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 8043600157037493141532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503777987) (lf 8412697182392592056374) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 5903651740395191353366) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436088337) (lf 1035922479140667403) (lf 5436088337) (lf 5436088337)) (node (lf 129205167055019) (lf 8855274917277769089064) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 8855473095452583051340) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762097385646) (lf 8191210143922015158310) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 963870386017198214) (lf 1117019159478976523) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8855234388183685070992) (lf 8412634126500250615852) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384981) (lf 9150639022727563657306) (lf 14564384981) (lf 14564384981)) (lf 17248952545)) (node (node (lf 6936696433977169445004) (lf 9371783742546483036184) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 9150539922645040398388) (lf 12685107357) (lf 12685107357)) (node (lf 140202833862871) (lf 909801896888844296) (lf 140202833862871) (lf 140202833862871)) (lf 3522869))) (node (node (node (lf 11342585993) (lf 3252619) (lf 11342585993) (lf 11342585993)) (node (lf 127005338443943) (lf 8634058096983858167836) (lf 127005338443943) (lf 127005338443943)) (node (lf 14497136776) (lf 8855491097756464660534) (lf 14497136776) (lf 14497136776)) (node (lf 58830516477995) (lf 855766399552307222) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1220755) (lf 1144013269854748683) (lf 1220755) (lf 1220755)) (node (lf 103915728511141) (lf 9371909852132142661672) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151123) (lf 8412724220483030745172) (lf 5839151123) (lf 5839151123)) (node (lf 140753663541424) (lf 8191246185913173721150) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5972959257) (lf 6346436649659320827928) (lf 5972959257) (lf 5972959257)) (node (lf 12685058197) (lf 8634085127377715462188) (lf 12685058197) (lf 12685058197)) (node (lf 15101272217) (lf 9372026976508780085344) (lf 15101272217) (lf 15101272217)) (lf 3195149)) (node (node (lf 1318945) (lf 8412679151501408124952) (lf 1318945) (lf 1318945)) (node (lf 139650796044470) (lf 8412724202890844700724) (lf 139650796044470) (lf 139650796044470)) (node (lf 1585320401457315872) (lf 8191020978444014092300) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 6509830161) (lf 8265123213309972791320) (lf 6509830161) (lf 6509830161)) (node (lf 516129) (lf 9371954894725486215220) (lf 516129) (lf 516129)) (node (lf 141302345490649) (lf 675616915288408076) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 352267) (lf 3473785) (lf 352267) (lf 352267)) (node (lf 8486285992611741450374) (lf 8486529180390187106332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291179273090748661770) (lf 9372062982216054931510) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 8191327228716233981974) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46732801122323) (lf 1035927978913873974) (lf 46732801122323) (lf 46732801122323)) (node (lf 792728653582860428) (lf 9371927866530652176424) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522515988) (lf 8486529211176512684116) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523817079) (lf 999903577189777470) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307817394327) (lf 7895963151853741735960) (lf 119307817394327) (lf 119307817394327)) (node (lf 4228309015) (lf 9150620983040286703660) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 8855491123045232099428) (lf 52232909840411) (lf 52232909840411)) (lf 3260687))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 9150620972045170425880) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512599404548) (lf 7527109351664846848054) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913024035) (lf 7010456383720266088468) (lf 6913024035) (lf 6913024035))) (node (node (lf 774704907479523460) (lf 810731499300257799) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7046766629) (lf 9150359772062875484200) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 8634103149472806371386) (lf 1679437) (lf 1679437)) (node (lf 62129856897071) (lf 7969732118148251156512) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516071190661) (lf 1117009264881107028) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702695) (lf 7527082324569524437036) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 8412724221582542372950) (lf 52232641470535) (lf 52232641470535)) (node (lf 17181909208) (lf 118754235842640) (lf 17181909208) (lf 17181909208))) (node (node (lf 85232590957989897410068490) (lf 6862999526919656341528) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991287) (lf 9371765743541136310324) (lf 991287) (lf 991287)) (node (lf 14832853205) (lf 7453115184498247565320) (lf 14832853205) (lf 14832853205)) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 6862999529118679597084) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 8265096208204882935862) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 7969876226739257507860) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433735) (lf 1035913683047514123) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 7822239234749645635624) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 9371909871923351961676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773485287) (lf 8781650066171335786528) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 84023517438318590189256710) (lf 1080987064931844192) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7583703081) (lf 8412535047308448284716) (lf 7583703081) (lf 7583703081)) (node (lf 66526426882133) (lf 8486511200076538052698) (lf 66526426882133) (lf 66526426882133)) (lf 140203773386943)) (node (node (lf 1279039888305635340) (lf 8043600154838469885976) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 172627285327898) (lf 8633995059783214399540) (lf 172627285327898) (lf 172627285327898)) (node (lf 69825498701855) (lf 7969714090555602108424) (lf 69825498701855) (lf 69825498701855)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3260783) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855876) (lf 7822257242551085383708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044291) (lf 8412724203990356328502) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738601) (lf 7305631311597431685142) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715081) (lf 837768495797583924) (lf 10805715081) (lf 10805715081)) (node (lf 1053944578930204834) (lf 8633995053186144632872) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14966972615) (lf 9150666036628746534988) (lf 14966972615) (lf 14966972615)) (node (lf 7584210993) (lf 8191327237512327004198) (lf 7584210993) (lf 7584210993))) (node (node (lf 18143619768329) (lf 1144050653854679160) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482915) (lf 8265096202707324796972) (lf 1482915) (lf 1482915)) (node (lf 123709622509721) (lf 8634103170363527299168) (lf 123709622509721) (lf 123709622509721)) (lf 3252619)) (node (node (lf 8117414157133615890572) (lf 7896161310237346398232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 8486466143189543338036) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973774) (lf 5903624713299868942348) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3473723)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 8412724187497681911832) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 9150611980239078457396) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 7969687071156861091852) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1384489) (lf 9371972895929856196636) (lf 1384489) (lf 1384489)) (node (lf 129206509478091) (lf 8412670162993851039802) (lf 129206509478091) (lf 129206509478091)) (node (lf 876621) (lf 7010483408616565243930) (lf 876621) (lf 876621))) (node (node (lf 46731190509573) (lf 1144014369970962486) (lf 46731190509573) (lf 46731190509573)) (node (lf 1433647) (lf 8486529186987256873000) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 9371972926716181774420) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800679) (lf 972881980096708670) (lf 8523800679) (lf 8523800679))) (node (node (lf 119307280490633) (lf 9150341748868272947224) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437512784544503480342) (lf 9372062976718496792620) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558295504352788506) (lf 9372026978707803340900) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162391))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 9372026936926361485336) (lf 1400995) (lf 1400995)) (node (lf 117111747289283) (lf 8264979114614571089974) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258181) (lf 720657309608706068) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828892453707908) (lf 954846692946640920) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57727649128457) (lf 7822230227550390878248) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167996997) (lf 9371981919621785370682) (lf 5167996997) (lf 5167996997)) (node (lf 110621361578709332567638062) (lf 855771895499833376) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117108525670533) (lf 1035945571099918422) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226795) (lf 8264952087519248678956) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 8634103164865969160278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105533)) (node (node (lf 120409073868947) (lf 8043591147639215128600) (lf 120409073868947) (lf 120409073868947)) (node (lf 991285) (lf 8412553066105004310580) (lf 991285) (lf 991285)) (node (lf 15101305037) (lf 7010429355525432049672) (lf 15101305037) (lf 15101305037)) (lf 3244321))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063557) (lf 8264952078723155656732) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027664488512300269574) (lf 9371900852629469298742) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15973802182) (lf 8191246162823429537812) (lf 15973802182) (lf 15973802182))) (node (node (lf 1187857) (lf 819747500218302504) (lf 1187857) (lf 1187857)) (node (lf 90068884532267569981440010) (lf 8412535045109425029160) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 8634085144969901506636) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 7969849213937586257956) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615582834835) (lf 1117018059967332359) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 9371765739143089799212) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882073) (lf 8855464095949909688410) (lf 66526426882073) (lf 66526426882073)) (lf 1153061708313116862)) (node (node (lf 86322065875085) (lf 8633895965198249279512) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325099) (lf 7896161325630509187124) (lf 12819325099) (lf 12819325099)) (node (lf 105784551419033653416149022) (lf 7231979435594699227144) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244337))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811084653856798556166) (lf 8633995046589074866204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277897) (lf 8634103147273783115830) (lf 13356277897) (lf 13356277897)) (node (lf 13282196222757368004648) (lf 8781370837496880168982) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1204243) (lf 1008905281637974068) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 8265096200508301541416) (lf 3288703019) (lf 3288703019)) (node (lf 12396644407632502292496) (lf 8412679184486756958292) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584161873) (lf 972874283515314224) (lf 7584161873) (lf 7584161873))) (node (node (lf 48929945346057) (lf 6862891440528599253016) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499283) (lf 8634040091381441675308) (lf 1499283) (lf 1499283)) (node (lf 15101272277) (lf 8855473106447699329120) (lf 15101272277) (lf 15101272277)) (lf 3178761)) (node (node (lf 6375612447) (lf 8486457120597125791768) (lf 6375612447) (lf 6375612447)) (node (lf 8523341879) (lf 9371909858729212428340) (lf 8523341879) (lf 8523341879)) (node (lf 1144036915530088654) (lf 6493920523659648335884) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3244351)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 123156108116120) (lf 9150593950447406153752) (lf 123156108116120) (lf 123156108116120)) (node (lf 13356277955) (lf 9150620987438333214772) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564941984) (lf 7969849200743446724620) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 26940786663433) (lf 9372026939125384740892) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509461699) (lf 9150548933142830039098) (lf 129206509461699) (lf 129206509461699)) (node (lf 925741) (lf 7969732114849716273178) (lf 925741) (lf 925741))) (node (node (lf 86321931657363) (lf 1035940071326973963) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 8855473075661373751336) (lf 7449485359) (lf 7449485359)) (node (lf 120960776315028) (lf 9371999948313946046548) (lf 120960776315028) (lf 120960776315028)) (node (lf 7986798647) (lf 1071961172301643838) (lf 7986798647) (lf 7986798647))) (node (node (lf 972865490711134356) (lf 7527046284777389129752) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642742935) (lf 7896026217641687826484) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 9372026979807314968678) (lf 121510733373595) (lf 121510733373595)) (lf 3293463))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 8264898035527627112476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369609413) (lf 8855274924974350483510) (lf 15369609413) (lf 15369609413)) (node (lf 13134550210374361710628) (lf 7010555462912068419604) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 253963) (lf 1035911484024225803) (lf 253963) (lf 253963)) (node (lf 97318121824393) (lf 8412526037910170271784) (lf 97318121824393) (lf 97318121824393)) (node (lf 5167947789) (lf 9372026955618059157562) (lf 5167947789) (lf 5167947789)) (node (lf 140203907735787) (lf 882793493264105504) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822122132367603810436) (lf 1144031962157006934) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 8855247897879028072492) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 9150621006130030886998) (lf 122609976533143) (lf 122609976533143)) (lf 69826975227999)) (node (node (lf 981886983818403986) (lf 8633886957998994522136) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 991273) (lf 9150422829054728552500) (lf 991273) (lf 991273)) (node (lf 14832738461) (lf 7969669054559328321544) (lf 14832738461) (lf 14832738461)) (lf 3211559))) (node (node (node (lf 73735) (lf 3178857) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 8855247889082935050268) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 8634040096878999814198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 999880487445594132) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473609) (lf 1116985075625295912) (lf 3288473609) (lf 3288473609)) (node (lf 129204227498147) (lf 9150404808059149271080) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 8855464088253328293964) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762366017710) (lf 8191237164420267802660) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 819738705199775878) (lf 1053968763756265483) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 132503030833297) (lf 7822338316140471222316) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769369) (lf 9150621008329054142554) (lf 66526963769369) (lf 66526963769369)) (lf 17249067233)) (node (node (lf 103914654638221) (lf 7822257240352062128152) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844155546) (lf 8486457135990288580660) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195727) (lf 7453367386077380771848) (lf 123710025195727) (lf 123710025195727)) (lf 3391797))) (node (node (node (lf 11342520453) (lf 3473779) (lf 11342520453) (lf 11342520453)) (node (lf 100616656707747) (lf 8634031075386093895708) (lf 100616656707747) (lf 100616656707747)) (node (lf 118760544960648) (lf 8634112154473037873206) (lf 118760544960648) (lf 118760544960648)) (node (lf 7181459499) (lf 7305766419586253045782) (lf 7181459499) (lf 7181459499))) (node (node (lf 5570224147) (lf 1080962875676033076) (lf 5570224147) (lf 5570224147)) (node (lf 97318390292621) (lf 8265105207707556298792) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 8412697198885266473044) (lf 5839167571) (lf 5839167571)) (node (lf 17181843694) (lf 882809987549134910) (lf 17181843694) (lf 17181843694))) (node (node (lf 1677893641) (lf 8633778871607937433624) (lf 1677893641) (lf 1677893641)) (node (lf 1482805) (lf 8634058105779951190060) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 9150639026026098540640) (lf 14564368537) (lf 14564368537)) (lf 3293449)) (node (node (lf 4228112407) (lf 9371900836136794882072) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 8855419039062914973748) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 7453151215494289850380) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 8855464059666025971736) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 9371999930721760002100) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 5903633724897170210836) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293049477) (lf 126452897726475) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112241161) (lf 7527046293573482151976) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576194228418) (lf 8412724206189379584058) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1957999) (lf 855768598575562778) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 1026937272333533268) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 9150666016837537234984) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 8412697199984778100822) (lf 1761367) (lf 1761367)) (node (lf 8121032793) (lf 1071964470836527172) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269787) (lf 8486276976612030644248) (lf 1269787) (lf 1269787)) (node (lf 3691421721) (lf 8486322028001467220020) (lf 3691421721) (lf 3691421721)) (node (lf 999920078253801626) (lf 9372063010803357253738) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3211615) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063587) (lf 8412490002516081475612) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369543813) (lf 8633995060882726027318) (lf 15369543813) (lf 15369543813)) (node (lf 15369535652) (lf 855765298430066708) (lf 15369535652) (lf 15369535652))) (node (node (lf 81605370723245044590002182) (lf 819740903148535836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792726454291169416) (lf 9150395800859894513704) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 121509793800333) (lf 9150539935839179931724) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058063) (lf 999887084515360800) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7822230220957885309060) (lf 1026943869403299936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 26941055115281) (lf 7527091331768779194412) (lf 26941055115281) (lf 26941055115281)) (node (lf 999917878962077846) (lf 9150666042126304673878) (lf 999917878962077846) (lf 999917878962077846)) (lf 1720444884563509310)) (node (node (lf 18143888236557) (lf 6863008534118911098904) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 8043699249423435006004) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 6493947543058389352456) (lf 53332690034767) (lf 53332690034767)) (lf 3326247))) (node (node (node (lf 1122439) (lf 3441003) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855906) (lf 8412535038512355262492) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430101703) (lf 8634058111277509328950) (lf 14430101703) (lf 14430101703)) (node (lf 62129454243881) (lf 6493947550754970746902) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5436219409) (lf 1116987274648551468) (lf 5436219409) (lf 5436219409)) (node (lf 129205167022243) (lf 9150422822457658785832) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 9150621000632472748108) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 855775195645329446) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 963870385950048390) (lf 1144040757645852683) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1080961229026328720) (lf 8633995055385167888428) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136903762043093) (lf 9371999951612480929882) (lf 136903762043093) (lf 136903762043093)) (lf 1157564758855909600)) (node (node (lf 8117288054694580748428) (lf 7822338305145354944536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685058221) (lf 9371900851529957670964) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862863) (lf 8191327221019652587528) (lf 140202833862863) (lf 140202833862863)) (lf 3424567))) (node (node (node (lf 11342651529) (lf 3375481) (lf 11342651529) (lf 11342651529)) (node (lf 127005875314855) (lf 8412724189696705167388) (lf 127005875314855) (lf 127005875314855)) (node (lf 14497120392) (lf 9150639002936354357302) (lf 14497120392) (lf 14497120392)) (node (lf 13355938164155175485482) (lf 8781505945485701529622) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10403111059) (lf 954863185621057590) (lf 10403111059) (lf 10403111059)) (node (lf 97318390243469) (lf 8412697174696010661928) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 8486511196778003169364) (lf 1744981) (lf 1744981)) (node (lf 17181843632) (lf 891817186803892286) (lf 17181843632) (lf 17181843632))) (node (node (lf 5972893705) (lf 6641584554839210524696) (lf 5972893705) (lf 5972893705)) (node (lf 12148056213) (lf 9150593961442522431532) (lf 12148056213) (lf 12148056213)) (node (lf 136904298930329) (lf 9372063005305799114848) (lf 136904298930329) (lf 136904298930329)) (lf 3244301)) (node (node (lf 2214830105) (lf 8486466127796380549144) (lf 2214830105) (lf 2214830105)) (node (lf 139650796044462) (lf 8486511179185817124916) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401457250336) (lf 666609717644263436) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p35088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1e03182868517018c145415780c2055a0aec06102b9057e030815e82b701840ad415980c2056279ac0631e6940ae3af873283bf01840c2815683bb077c39881dc8b9b15a439145c98b921f840a685cd0f2e1fcc1f945c98b96172481583f2a0f3182410b446b80ca11aa3f9c8450fe53f0e1c487bc8f730c7c0f983bf1f860fcc3dc887d0fdd3db60218f6c82c703c40b18144a0ef009c224507580521122839c4630a7941c619383608f0f0cc436f40bf8f0e02fa669c4ad19a541be2be861a900f201c049506d87de296a835c4e9019941a607480cca0cf1bb4278506590061dba7f5cfeb03713f867f080bea0c70c647e14811911e2042830c32501991e0602b80bf0f0222343b7806d000a099a82fc3570199417602580a88ba71ce42e94fe3817e3f8c0a3505b872e100a82cc0e520ad12ae25584f0a0af018c19380cca09f07cc042904ea0ab0124057505387161ef2828c0eb0199413e07a838b0fc141360178092a06f035c26a90369fdf133402b8feea097015c2285049817e1e04446881509e1411e01180cca08b0cc4174478b8f1602fa821c73907e5410681e84c4a07f012c053503d8832129281dc67b091140e620c84789e9f17dc7a75037855e1d9e02b87668ed314ac26d876908a940d63c080be80e3015c0385033817e1e04446876f00d9099e133826ea05740ac05f4873912221cc3824ac387da2b0a818c057052200cc0344fbd9f7a01c2817c16701aa0a5c18987bc80d7015c035502d80ae00d40354fcb8bee13ca3dec0571fce21143de826d001e00147e54fe780ae1ddc3cb8fe69fc33f84139502b8f0e1fc643487f08f8f21143e3502986561b7a813c0610a660562400c87d100140961138308901b1fd44064807900e02fa811c22704b91e0e3c180be9e9f02fc2798f4f0f011e3619586f6822b00c402b80d5037a01ac3c68114a043015c068808f00d6407e3b9877e85970efc165501d89f616f42c54fb980c63ee280dc08705954066186830b202f0c941745015912e1f8e44887e29fff039417f8ffea02708ac19682e893e327c4084810d14ed27c64f8811112ed404619382848edb1db44124fb9864e3ee2807c897106b224441a500d9fca1f12441c88511051e263c480be905f20bc427889a90432244410500b875e32ca804c7110b8a1cfa803c0fb037140161f883c2912722544498fa08f1b1e3444787708103039c0c28080a00713ac2f5476b81c21daa3e0c88d0f81400643e87b88f5f1ebc3b9c87d0ee51f8602c80bf1fc605323e6c8950fc11f0e3e187cd06951df6447877c9f7f3efc1a54fff8092029a7fec23d05793fc6043805b04463fc416687b71ff7223c3e14ff99aba0ebc5fa4fe19fc21ee27eec05b1fe1201e3c0888d0ef51ed602580aa8ed700fc0534769901a02fc3b5878a8ec71ed43de87630ed21dbc4058fdc8f0b1e1405f4767817e1e043c287630ece1dbc4038fdd9fba01b27fbc87d100d3fd63de884510153fce27185ee9fe3088c1374fef882a11427f6c4150a56115a7f5c02505d13fa60b68fd88f27016406b82ab02da02fc3c087850ec61d9c3b787931fcf01a400181448f9b223c3e64fdf9fbe02fa7f2c87d0f253f8e3c98fe190fa1e127efc7870f2a05123e8c7690fa13f76003845096671aa4599478f911a1e3a7edc059006603540b38fd980d23ef605f8fbd0edd1e7e434879e9faf0cbc1ff4fc79f8e1ed27eac1f102893f4e44687b49fa3017c040479b911e1e6a7e7c30d044e0ba2401c88d10053f3619483fe9f9705140348fc98f1e3f1e446876e9f8b1da43de42678f7a02fc3b4878884bf097c00d82669f87088c1364fc181fe06e27dfc0bf0f963ef644687809f77018c1998fb9844a0a127dbc0c307fd3ed6383873d1e773cec3904fb3803a00a412e4fb18eaa1af43a54faf886a3eb62d985149f57157c393476d8eda22227d4c07f05853e9e10085fc9f4b06840e24fa380f6066a7d0c7070e7d1f5e44887d69f3f15a43944f9d8eb21c8a7cdc3af16613e66114802a9f2f17f427b884b1046141a7cac7130e7d3e4e2b08f918b6a049428b4f8f89f2141a43ac8750e093e363d38823910a208a419c833112a1e8a7c5c839109e1fa27c4c81f1f0f22544194f859066225443f4f8381d60d6a7c0c58b1eff1c1441b888510e93df62968f7b903e20a644a88288fb322143ec4f798e3215340a1852e9eef0cbc1704f758b5212542604f738bf63dc6441888510953dbe3a9872485f3089c17c82e09edb017c07482b901013d2e20d8f4a9ed7138420d84a499bb060407c813499a7334c66e86570cc6337a66ecce70cb23372669ccd919ae19746694f698eb61caa7b3c34b0f6a22343e547ed911a1fb27b2c8090f2b21a43ca4f63819200aa7b0c4e309493d7e073818504253d7637b86ff06563d6e27580cc9c9f16bc2624e259cb238942928e4e907b223441e4f598b5e13227abc0c104313d562bd872a9ea703ac1af4f5190063d3e44688149e9b0cac36e4f4b89c212727a4c2510c7d091e12d824700553d1e2db8f4587c61cca7a1c5b70e653d0611582e090a722444294f3f8b5e1cca79ec64d1e693cee43f8f39912a224a679ccf31a06151c6954cf38a9615446794f3787d20f0279ac22b065a0a32799c5bd1e6313ec2c44f2f874e0edc566854b15913cb61d383b715a9) (ReplayFast.packedGroup 6 0xf2c41d87eb0792250c2d7869711ba1ccc895c085010e0f6c886510f8792250c37b86b72256255c48b85af221d417e1a7905ea2571adc3478956a21f0f2c41d87eb010a021c34888dd078e447448843cb8796231c89583c9128644c4887889f0e921b1436191330c2d445e36280cc87970f244a1910f2262185c0fe874d07ce0f244a1910f2262445c49c859d010a020c0438733038e0f2c3d189110f9a0f12899c20f019944c604280890b7617642ee8939126213ec2c8512f866e1b62895c9590792250c8879117127244ac891512d82220722895c9590792250c2ec86970d1623744ab84950e66167c1f183db21a944a634a8917092a1a2c4ab512788761452892c56f0c21448e34a8916a22f0f244a1910f010a0224882858d0b1e248c2dd84fb1262444e2ad8610a21f021404485a50b5a445a1e4c3c9221e1fa441c9115010a02242da85ab222d443e1e48085010e443c46385b7122e1a54347869d12b2255c46e86b70e961a141f382d92225443e1e48085011244243d18f87221e256434a89170b5216cc88bc939220a248a887d1090f463e1c0428087221e0f9c1e2891107ea24241d3872512b9443e1e4808501121d343a585bb0d6e16344ab89390d1e443a1e4c3c91222445c4638085010e4424890c3c7223f1f343d143c98e660f6c46e86910d2e255c4ac86b70d0a0f243a5511d87b61cca88bd1171222446e1ee8732a2330b643425117a22e248c0428089010e1ccc1f188dd0d3a1a4434b83c7122e255c4ac87e90d6e20e43419105092a24e288bc73307c60f7446e869d0d361a4434b8917129a255c4ac84410d6e18f43a58685065e0be288ac7a92212231a889c3c51221444635b86f6a21f16a448b510d878e2442885c131070144260428083220f080c0e3510589f2163a881c32f07a6100a880c05b10163fdc7e28785001609ba87fc0e3019943f600c825ca1f716a42d048718c96215443850f9877e0fca87bc4a1094a10647ac477d8efa201287ac41521e71144832d06500d9045602c852b022a3d940a650f1806a035c157806ca1df16c40f350ed806a1144832806aa1d700fc05441df81fe077a874c5e10b35439e07f81b0a1cb1ba432186aca1c70e1c0a246198afa184e30c872d0c25438608183650361437e7b48218a1bb16942ea859aa1b7055c0af85330339436607d81cd0361024e0698039096a024a86bc71f0ce143562cd81b48f870bb411087c2a1a70cac0664fed8632088c1df838b1fd943462da8732a19f03ac10950cd901a113a865cfc704dd43267e5826ea18f0a6c83150c58eaa1bda861c5dd0c21403680682ce9fdb3fb416750c18d861d2285fc21f20623f1c1364ff59fea09c285ec7570bba1d3285dc779103a13ca85cc6f50e6542de3d983fea16b0cac1ad50b380c20332858c5b30e6542be1df81f303451ece1b584008473088416687b3047141f62d9907ca15b03f409b50ab8d121b6a854c55d1f5d429e208844ea14b1ae406650a381f2057a850c26f213f004c228509b89d6426a84ec3130c8a1bac3564f5b866e3d6a7facff508a9424e27c90928f5f1ebc104509b8e8e424284cc3891fa9024625a809086070c0c3995097845209827b3c3130c8a1bac7b3826ea12b14ac0a650938fd61c12848c3370db9423e1c183faa11b105c235508b8a3e19042355089845209927f6cfed0f89421e1fe908587f60cdc3a4508388221142840c0f902ad41fe19b906aa0fb10d4260507b886e18e23e1c3110f860b320ebc1d7014d413e3a38337080141363238454a0970cdc066503b8f1e3f5281bc3bd07f540d60bb8068a05f01a47e48fd48e8b0cdc3a284008e4f1d4c39350218eae3cfa7f8c7570bba1d223d9c7b30f89062e073818b00823f427f6d00120c53f861368fc50eee01b27edc16100e13f2e7fa8450912b1dcc03645c983f61722403c083100d099e02d82669123016c7f0488f811240da3b1c05d0ec522360f58fda8f73016c3dc42cb810e0b2a442c4d11f9521f6044903a8ba7137c2e9487b863e413a08ac4d71fd903ce079811490f3020c810487581d608620b1c1eb02c521be0f5902e90db133c825486b81064132434c3191fe101b602b806c80d3015c034406f80ae01ba0d1c085034509b602d826c8127020c04942cd810e0b320d2c0850349069e04281a688a70174229445180ba1142047c083011d121e0448486889f0174227445780ba115a22ac05d08a909c602d827084eb016c13a426f80b609ba139c05b04e5053602c814c828f01640a3414980b205220a5c0590295051602c81448123020c04842cf810e0b3a244c0890911218e4428874905b221441647df910a1f7a3d2c8910f49005643e801490b321f442c47b390fa1eca427c88d20691d864468760901f223443147fb911a203a3fcc7fb0ff11fae3fd87ea8fbb1fec3ee47ab8ff61eaa426c84f109920e64278838904b213c41247a9909e1ea2430c86f10c1215643788548ecb22543b247f58fea21b242ec7f510b920763fa881c908b2114435485b908a216a420c869108120c643488308fff223c3ff47b1911e1ec2382c87b0e0921de43c870490e321dc382476590e21c1200ac76500291d863b08014a0c7016c8314fd581ea01647ea501180c64042040c05f01013cf60318f3c850b018c142428d80c60a32144c0630511)) (q (ReplayFast.packedGroup 6 0x1ab28f5c3b5075a2afa8f4c5630c21479e1dc89d0a00f0f8c0f1900721dd444e2ee8757222547960cf83c2a3c7478c8f28975021a29d28f2c109022227b28f1c9b314a2042c5ea48a3914622bc08888a89183478c45e810d1181478e085810911d527364e6865913953e060d08f80838f162c41981c6a3c31af43a451df8e121c828eec5751f5d476e2d88616a3b31c1c39051d7892a131a8eac2d30d09474e396848f098947462e08588a39f0f8c0528308a39b10b421f802aa0ef006483b51cb8ae645ba057c04b015d432e865806ca39301fc1624e83903e381e414852e9c073a0c70384a91c053a0e25684b11d05471e73d83891db947160a18e6b02f636e22b2c5650e4521de43b88250a09470e4128876a38316dc26251bf8aee145a8dec69f0e7946ee03f856b08c611ea8dcc6b50df146de03f819aa36b16b42ad8516a36721143c442f19c320bc476951b189ee152428351af8fba209a8d6c775005e01a287ac56d0e45384e26a90f49c17384c70551a59c82070470b4e13a34a38b40e08e129d1f1c7c74f4e0b9c163a3a8d5c5c10b1546a674e8eb1037e385a80fc02f00d6407c435476d8eda141a8d3c8631131389e35b86fc9c17389c0e18e0aa34b06f40df8df0a3470cb41158286a3433f240a2519f864e08941598286a33b3ccc2a585bd233720d48ccc8490bf9465e04383110f11465630485ec89af022426b884ea3270c7c0fd8784a3230a4410f8236a31f049c1c04f1b8be6174275dcf1b0be617e475d4f1b9e3617dc75c518d87a606c28c5c70f0e79462619282f3230f089c170518581ce010c7e84893912621fa8c1c45b005545ee030917aa30312b42548df2a2ff18743118c6e82df37ec0b78de2a2fb403c2c5517b80ca14fa8bcc4e90e9145d60718df8a0cb133c83284548f8719ec3e1514f809a04ea89ec64d0519023e80f808ea25719ec3575129865e0332891c6851ed5445607880f51bc9442608181b89fc701647f14f698bba0ff270ac09d06113836188822105da0b324afc4dd0c8611424aec0ff02bd25661e9832f07f5255e1e98f76929b0394055494385921a8c77549398b6e02940f34931926224e455f8665181d24e63348663156d24c66108abd0cce3032491c4eb1e99245e2bf8f6892230e1c739490989ee1514283489f89ee227a479c5c511bb4024463c5fd116f213444d489f8a8a40242838823113115c61f78f94879316b439942f98b5a14520ecc7590e4904fe07d81b0827304fc00c8138839f15c449188f312ba073c44f875912b21a4c34a894d20f6245a0e7c1cf118e23cc4ae80850106150c0ec89430afe159445b8931021613dc0e48f8d0a0d07660e788c72212073c46388f312ba076410082f883b31eac428854311e625741e481d912bd15c60e788c711e625741e4895f010a020c89e85430ae2157c2bc8943126222dc2e282011f4e071c46ac7a510910f2e21a851c839f0f2c4a188f312ba1d6c0e787228797073c479895d0796253444f875912b218e421b9122913f23cc391895c87970f2c2db917487971a6c34988dd12b244548bc41cf839e24e42a188f312ba0f244af808501120f2c4a1857f0aca15c445b893112461c4427b85cb220a20dc41c882d113614bc39f814307da24241b5891087970f244af854311e6257404280890b8244d441a88490bfa081417cc581116d073e1e58959039e1a4c4a641d98bfa15a42e28930839f16ac17c873303b2041444f81cf1221227e479895d0eb6250c1e4895f010a021c1f683c50fca1fac411889d201224c444f85430abe18e4491841f0a19227e479872912b9073e0d682f9079625640ec80850112020c0e791291c190f2e17c85ab22f10be61f183dd11ba1a4434d869d12ae253448b84950c761a248a7833105f107662d588f312ba07648bb895883b316ac1e4895f113e02140448083010e1a5c0ec88dd03ca079c0d681ab03fa24441f683c50fc61fdc345840d12ae0cec1a3830d06122354125822905a600ac1ff849b1c29076634b88dd014a448a0e7c5ab039e07648958957079645e6479917712b944ae479895d22ee44ac24a85a0a257448c4ac5115a2560f8c88a87e8a2ef1d6439951758d32245a8b9c5ad0ade145a8b8c5c10bf945be2d38516a2db125486e516b8b8a40248b4c4070bf9459e21a851a8b23172c2c85165814a13228b1c41f0c7145862d480a5035a0792479c3a7075e23ca8afc43b0a31457621d851ca2b71d7439951598eba186a8abc07f033945562b78514a2a7110431e515190461f928a7c6910d06255a8a6c3ed0789452e2d484950b3545262d5913ea28f15ac8a2c07f08fd23ce484836311e5450e0a991418ad614ea89fc1ad0b3944f67d789170d32253489dc43b0c7144e62ae8514a26f1cbc37b51358b821632898c437099144363ff881687930f243aa8959224644c44a683c90eae250c88687e90f524424463875512b21cb444f80850112020c34b868b11ba255c05291351272125434484c71c1a0b5c2188445035600aa89ac3c90eae250c88687e90f52442446388390ea625740428089220a407449189311f260ee445b513187921d543498958825f04bc28d510d87921d4c4ae83a712120214043836b2219443e2a88505083e132204dc09b09890f2e345895887930f2448b910f0d2a25621e4d10f12b2) (ReplayFast.packedGroup 6 0x4a04345868d0df62a2a940ca890d261bec548527f822244b43d387a30fb2208c3e6850d06f20f1c31a8399073630c293eca890d262a4293dc3af15250726088912103913aee75d81b0a4d70ebc78ccd9b0d26362275dc2d1019a3ade02f806508f1395e19886da8beb0bdc9358025035e0ba419886fb24d9140e2a185f50be617e475d85031c6517d672b8f190bea3ada8a6cbb3229a307a93ccc0f0d1a307293bc5510a8a2fb293ac8f9074e238a939c3a7174d49c61db8abaa4d749a49354e578a06395c2fa8e2ea4df15442a989baa4db49b4605868b181949b6349868d183549ae117802aa4d323c434688f4a00f16c4803526781b248c27e1c29b1f85464e02d91929e37134478d506581b2419208ac1f9022943e618d90f8a1cb13748724f6785323d9a903c327240d46ce0fa91b2a3d70ee48f551d78b52475a8c8c033232102460698090a4cb0ca482850e383ee438a2c8c4fb0b2145861ee9160910b1d7437f42cb86360b2a2e9c0dd110905ce0fd85d281e705cc0794879805e21e28aac5ad22a9498e2d3913ea42b039490a52618b6e459289ec3352279058e02c816290d703444354f558eb63d522b2c75b0ac947863aa91e09e830cb47a0525f8092099292ec49f24b7106428d52598c92480a92bc4eb24ab0cc4066525389da17ea928c56b0a7d493e193828aa49b009400c826283af038c0eb5035844a0a226e0cdc104e1241e1c4890680630e240b6829b01e200c481a8145017202c41398fc700d140d6018829b0f2e1e547e2877504e602cc81a4fb985663ee2851c15d21460672901cdc124050d161118344a497178c29c52498bc61672923c7570e994916026813ca4870ee41d789a6a483490492186950d263352921d2411b0e1a6467052418d161a3c3468cd6a34b469474e523f8b5a145a91ec7150e161c446cc4dab82f236aa91dc0eb0c2548e615c80e906c148de1db8ae4a46b044444f52339a22108c66f408f805e023a918c5f909e548be10f831f04d943ae07090ea8307010407c8183026d09861138260a45b034c26988069e771c1c79d873a811f03440478068a45700f43198426a4531d241ff522789c616642f5522589261a0a911c0eb0426086c1ad8361244316c41f1915a8daf089414646d58daa032c36b521f85b20c1290ac2f7207d471e6d8816d1c4524762a4854d0a9e341248dd1c7123a152c48d51c78aa2151c49648958c922252879c5b703cd42fe2d9851aa06313e42824fdd8d6a19527bcc59903653ca61c189589e431d543994e838ae6084a737c1f90a56051a735c5a9098921be1c5886e9ccf088c1334e6386323f726eec291217d36a66ee84b11b511ebe3d790309b93080c4654dc5863e414a6dcc1eb1bc524863c78144915f1c1c39d4763892a1a0a284c0c102c2086c497438da43615a48e3838d02da1422300cf6f242d14261c680c1238e058410d921b0a861804032805f12421d8c0b9857508f222bc20f92150e3213dc74185088ec70364064806500c601847358e6d1cce398c2f6829f099e191c3b18dc11b7209ba6e0c013000a43ca490c601071a036406091c702c2086c90d80c900ca018c03089211cd639b47338e630bda0a7c26786470ec609cc6dcc321063e39bc3a38e64924303040b0821b1ef10e36064806100be0e3490f8db8871b03048e381610436486c2a1806500c6017c6e48383028624b490a857508f23c846e58dc11b8a107c323838b071a24847948dc29b9303048e381610436032402f9221243e3722910c0c1238e058410d921b1ef3007c00b8f790aea0d8c09d892ea43f3dbc2f651c79ede485c06384012436032403180610ad216042f688bb115a0fbc8e34f7b820a387e0fe8192925f018402f8e1e9243241c490892f09ee050c7bd521d89ee141290dc06500be11f2876c41121d94716064806500c214f42f64f29a09e19526efc06500c214f26edc06500c2017c6ef8db90a4a376a790c0c100be0584102821b1b91180630087289b6705c46d94e1f9282387c0ba8ee582d236aa70fc0611282017c6d6cdb302ca36b24a0c17b02ee05b470f4601a43615d47b780c90ad217b42a1921724163b9406485ed00c2017c4838941124224bc8e284f703fa1802772c06500c63ca479086471dc9486e2c08f6f242e22b44598f6f1176150c1f78f952433226c42685faa42f031c031920980c20e641b583fe92730f8c49c4f79840a240a300c60124123de290ac2051259484e03280630d7a1952908c3d90e653d0e1f08f4291830bcc1ad48a39182228a907c5ab0e6522be457820512393dee2978f7b0a09483612b863ca41701940318652a41320a44234805821a242211dc21f100a202c3d88fc510b608ec13883a10cdd481e15b8fd100360a12902c31304cd3f0e0b68fc2a4071d8c1375201820603f40f051ff86d60ba28fec5ab03cd47ee10f8895864209ba409c895103120064008812a1831d5486051f992f60ebc4b551f78d92193a82dc33320b547d625d91f3883212728f8c22d050947be05380ab23db0f747a151b38b0e069a821c1fb0646410a434c1f101ea05323e4c0c10832013c01543498b323d2a1a2c31904e90d060fb814c867f16a424690e8859b022433d8223059a099c13788690f7e0d143fa86ac859b0cfc16687c91ff61fd43c183490d590cfe1a0833f2366))) (q (q (ReplayFast.packedGroup 6 0x30741b592988beb17d495988329523139436d4833a4da4ae493545f5a56607247b59047018a139439285f5086e4bba2fac75b04321cb496884811a26132404585f524da4a5494292910d161a345458d4f022220ca2fad26d2506251c54892bf262e4c0441d87ab0bea04446bac20303952a465488d751ab64c24419c203260220cc0e54d138eb6120420f8d1324da4a5494292910d161a345458d4f02224c42689d26d2626344c6808d1719f229dc2e082031d8e3afc3748ec4a6274ad420f894726264c5498bc6931a994c5698084f9106e208c28581110be94c4e6ad930926234c0427c8f890a154bbe977930f849a18fa977c4790c7e010c977530d8e1e1a9439d50478392411c392530b8ad214e2823c72d094a1064264809d094a0b44823530995220444689530787560e6c56a52efa5de11d2982c0270a820dac0ab52d18ea64bca959d2d109ca4acc39686f6a6070eac58a530189f247427c2c4f923a215447c291d8a557170435492aaa5ff0dcc01552b389ca122c06492b2a5fb1d7437b52b38df60dcc95952fb97ea300460e8c1f09f215448e88f890a094ace17b84c905aa4aca694c5cb1a512ad655a83b718094be60aa8540a5ef0ebc6ae52d183921294011905f25a14bd61cd8c48a5df11e42c08fd0a5a3072497782fb25a14bce1e7874ca5e30e6c62552ef87b60724252802305a20c3404e80cca5db1aa476352eb87363162824c0df20914ba61d583af16394b9e60792e5876e2ada96ec3b714654b667c38846a5a3129420c84c90e5a1bfa961c3b715694aee1d78d5099631d7430b41c983924b6424885a9014a4b442ce81ab25760f8c96e830d044e4b0c12c824b19621a3434583ab162532c6658869325c70eac5884cb187562c6a653ccb10d26329a96ed2d125b94b862a8850ca5b34aec2d492d8a5bf49c460e52dd864a4b6e11782e8a147428c0cd52d9814a132421b926ca5af49d41d792d38736243295dd2bb0922123496880a507c606ac96982e925860c94186805124c14b563aa874ea5a70084113905f06194b462d4913e839316a40e4859c90bf217c33fc6230d5219fa948c68d25214b3e1f68caaa59b089c31e52cba3b21c843858bee91bb17142a283ed04062372964c3af19554b1e412888923b14b161f683c0a5870ba4063802aa58315ec30852bf8d26359a95ec2270c754aee2d4859ca5730ebc7e7c68d1f9d34c6346868b1a614ade02884c8a53f0ebc946c39b18e54a1e1cd8c7e9cb32a4c91a8d3c9caf0ebc6cf4e37a0122fa2717cc0f1a070e9c5ce4a83888a096431e46e7886e11e20e4c1c90dce38ba47bc3af19711b9e47b82d5035e1234373875d0eb616a42488d03150538ce1d78d8c9af30ebc6c84d039a061a2c1d789649a070ebc4b04ca3875e259a47bc6e70eba0b540d785a9091a124447b8a83a4fe00ac04e8c9e91ef23d434588f68dcf1b9c71749479b161a4c6ce485f90c6217a4a2c3b715792316352918a8dcf16a488e41c9833e12340e488c515062514873929f2542404c943929d128e328c37383af07360e6463546e78ea61d6472c86e69947251c6008e330d16300a4a3d28d128e1a3494a8759256d251e6b386931aea1d6465049458922328c681894511de35e434589469af31d641d789489a070b540d785a9005611142644ca385aa06bc39785a9091a1244890927f0056328c94a92b519470d5c2648051061932861d78d76950723140cf85a9091a0f5494f92a1250e4a7439982f525721d3437f86e7858e395c3738ca1078e1fa43d4868b1506340c6be811107da07142058e3699431a2c65146e79a022a046bc8ca11aea04441f68e370dce391295ccc010d161bfc60152b7875e35aa95acd670d2635d2959c439005523160e488c4a563191c79d52af8a861ca2956c3af1a194a961d78d14a5231a2c6c74fcf8d163632462c8c51c5f12447174e339c661bec72cd1890c7538ce39786f506623f3a717d2a12549249619886fa9193065c2398192918b16a42648491035e0b5449285a9099210dc16a81af0b52132420f819f092210e494e802b0182086493488c502224a441018e330be638ba462c8c50d1a2322492c437087200ac492891f8d1a247a451c06100be06544518e58a523044494852ab84063b1a954ca59254f0e9c52252a5845e0ba40638103005538ae71584051c594a8e08882031c6117d62fa869315114a8600c81b0a53f030c174802503614a7607d813ca537307494cc3a717414a5e5d183a71841279e2a589e6a527064c2c152918a1a209c3d5928f8406071264fc439099117d6345868d151507260cf848d09220b1c04582fb0976028c04e85f5252649fc31e928d25220724947912d0f461a343e683c7193d4a563458d698d1a35a2949c9450d1a18fc49f529199fa1a34680528f8d1a29fa0e4ca8103923282946cbfd0d1a300293fc2d10199448649f868d128917d617d808b0bea49fc31f9120a5170fc48029289a02a1cf2890c19f058e4a243468a752242323a944cc9114ee44868909106a50f0cbc8c6801f01994a16345868d1a154a0e68986931a114a065ea868d17b149fe0d782d500562494346863f123d17d617d863f0be939667188e550bee396275dc9bb074e26922fac2f70116067c16385f51d76009400f81af01fe03ec174912906620cb410c850324fe) (ReplayFast.packedGroup 6 0x16cc22180a3099133c65498d5d1b3e35dc10193130b8217f44248847106a3ce48e88cb38e021cfa654c4e50df525de1018976994f17f47b887209937171468f4c91875e36224b1c019036504be2d98443025d23162d988c4928f17d4499c43524c117d62d9859d0bea4a84462c23501f6459a2fac48d092206b40d781c9002e08d62d984350469164649985c512c508d67d7851b0aee04d20e4c1af05aa16cc93f802b013a110c264418d82223e220c0c1c91ed608d42db83e3014a17d42c88947037207940f181fd193608340c681810a7e2314648914d2509324616384811922340467c8cf11e66467441d8d150fd64c7c1e083ed1a2d23167b580a50b6e0f8c4a381b903ca078c64d8181031a14fc1068ca71fd6231405285b707c6251c0dc81e5020a4534948868b0d1a4a546988ca907da227a64dd14f02760c3400d9016928f009401382e901961292462c3af118a45346598f18918b0b1c7b592b9118a45347b58481128e4ad2462cc9b1ab6357c1f683c10fd62274462864f1aa93fae1d7931f1fd645347e7510f87562c7a7f5d31f229a3c62659c5b70eb64b02653d14d24d916460e485f50b22329c1d7914d264a49f468a4ca7a29a4a0242fc3b7155d16460e482350bea16441d7914d10bd2a3e1d58b2290bf12041f180a5151e217c9148ca70d1a3dac9928d6b24d23642653d14d264a44d22c8c3e3014a2a3c42f92290902329c2c88cb314fa1a348a68bfc99671a348a68c108b2345342c84ca787c60294547885f0d1a45349928c0e951f16dc87b8cb101960834174801b004a06e409d81e490bf217c1d79229151e0b1c2408ca7264a32ca6a7c01d04c532ce6598d7707da4c047c583c0994f4c946cf4a8fa64a357242fd229014a0f8c2db8481264a218460e90f71a9e032c7f545f5846a072442f92b3075e17d23a8c3a718e119fe0cf81e28beb1d442fa9285151e4c6c68c45f58ea2217c16a8b010cfe329c54785f50d160eb45164d69875a28c233fc75107c616dc7b5848125a219fc27c92910d164a1c69d8d690d1a17049808837107220d4411889b1092443c2b885430aa615146388a1f262e34c298ec68d1b1d4b469688fcea50f1a346c65283874e31ba3a8c751075e217a3a8c75110be0b545808a8f194e45942fac20d1272048408b85f50055329e1f182d5014a329a547c5b707c60b540528b011a762a3a580c02316011d4642f8751250e4a0c1f185b71ed612044a392b51a763c6295dc20d22cb0eb45154d3b8eb61cca4a3c4f9128e17049808837107220d4411889b1092443c2a985450ae234ec3498a1d1a5e45946374d3b945234ec8b28c7ca50f35343498d5a8ea34b443f38751250d49f63468d0ca4d313e42e09301106e20e441a8823113621242b88c73221e154c2a28a211a6645960a99250a26b1a346a8500b875e13e41f185b722ee12046bb8d9f0b82474441b8839106a208c44d88490ae231fc805910f8bfa141c0fe81051271402e2a185530a8a28ac98b8d3c951f2a3c9304f7f8e260fbc39e4d4f94ea078a687c3a71729342e1d38b989a0f16dc1f18733014a1d74653d26108622a3c580c0c9094921864308bd890bf2a2c42f475187ea1d4253bc5b714ed2a3e2db8431088a129401580c5035207940f1811704352a2e21b926094ef2204410910e90bf02941f185b709024a042c88a770d1a217c9368c1122ee303c53e8bfd19620834543c3b9136529f627c85b7260220dc411910e94ef217c93683e30b6e12048bb8c1d10c232c453ac20d077226da430c5b725f6107c8b2485fa4d21f9c93687552182417c37e47e789ca12942fac41924c116465fa868d17e508d60e485f5058e12047bf82350b221f9c8a6868d0d16342c545932919511f9e8a6867f8d1a1a2c6a74591839217d47bf82350b2219fc8a6927c8cff08d41638481229a329c0d083c70fd220e488292828b2307242fa8f7f046a356c349914d1a9908d695c90131ed60b1c240914d245208d4346859110be323c6878a7503420f1c3f388610cfe1954683485fa29a48a411a8481058e1a342c892b920263dac27c8a77151e217c32a8a8694ef1204163868d26524c949644591a64a4aea11ad229229a0b1c240823514fa324468b8a7703420f1c3f487a91072164489a8cf11a0216bc3ae8cb10c2207f42b389f1038929f68a69229046a0b1c992927b09024ca48054235a0260b1c64d8a7d19f235346af8111046a1f543e692c4846b0de4118823516024af61aa82bca4534ae43aa92d5065e48a295cc4e506624c727bfc1c90bea3dfc8a6d2bd05d2032c95c4f7f858e1204940932b24da3dfc8a6868d175e2fcc52893298342441441d87eb078d45365d98bf514aa4ca40d0883b0fd64532994cbb317ea4ca452a4f7fa3c24cb43468baf181e2fcc5288c09034213e43118f7ea65b2ecc6058c1d17ea295460981a109f218747bfc7091efe4412995d32524d94ca60d09104a64b1d649929327864a1bfa992c75905d200a4991c4a52643139437b531f8ea61d343a4832f09ca4c76174802909494c6e3458d14a633159c29c45f5a0f617d298bc1530a7d4c5632e91dea6270fbc8ff8c7ea62313e442fc6230e1e217a984c4370c7d4bbe126863aa57f0fbc5d04f899e663e2448452b9894a411e20c86389d8b0e9c5cd4ebf9066344e1b592869067)) (q (ReplayFast.packedGroup 6 0x4c8e34c8c0a9b17362c672c69919c94c46823932283af16bc0eb8cb0a55715446334b3383764c4445180231ed64d8c5999047094a031427293132642193c3ae821916da1a445c38b7f25562de25b6c691171d2cce9b181bb2622228c599802316da16bc658936503af16bc9899177094a075c87b4b6d82224d9c346848126a21a445ba8b7b1f1217345b653678eb24d963469350a6c70ebc59953118046128c0138029094213945998b01075e1bdc3ac8cdb2581075e00e81d69d8f16bc30847b383661eca599c1bb00464c4445181bb1ed61a4499f8b3b165a411c25280c509ca4c84327875d16662cbc10c82030b823b1a988c1bb1ed6120425084a30196139401381b30d1e4cac5e68bbf0c9e0f6c5e29311058e1ece3d983d6a6c31a7c37d520781d2481a9afc85b10153b2e2e2873a84d70ebc531423398262e8459a8c0b0dfe0d6412f8abb249e08cc32d826b1d954cbe1ac86fe80474cbc83d80228f1b1e3437f5029a0521bfa9aec76b08fd4d6e34d8b8aa6af362454483dd22ed4d3e3488a3e8047008c9a5934f075e4d5a9acc69b07362d229abd3550d3607645c5535583b236229a9c1530a754d3e011934f26a54cde3489336a6a71a349a986910e4a2e129a9c75926a31a445c2534f80464d361d7934ba67e4d2659a869b18154d1e5f49345a28626da9a1c35906a203329a0c4630a712cce5998b3aa67f1a3499f4097812e327a99fc69116614cf63468bd4a6770e6c61f5339873631ba99bc39b168d405e80b8cd4a667411c990849ea65f008c9978e592666411c24f84e526520ebc992533380463354997c023265e4ccc823849f09ca4ca41d793358d1e1a445b153338046405a998c5470aa2349a997c02326554cb61d38b24a6571a443478b26a6531d6437b51bda37a1bda66accd50d361a645af4cd597021a7466a5327a64e0b8a992cb8b0d3a338a989c7592641405e347868d0d222d7272ccb350d3a2f1a474c0490151008e1ed9017229223a472c875922ee165c1eb836b2626430424f8023263f417c37f5313a62610028b3c63904c5343e687916717b9343e1d78d0ea5534aa41d7914ca6370e6c63552b58cb2477a942c3af25e5453e89f8ebf875e4b0255acab5075e453a72cd017250a396495a8ebea62f0dac63f52b5875e452495a53138186032c1a7849f061200740544e59a02e396297cc355049a0c1272cd2f91cb21a3c1cd836b18854be61d7868f074e0dac5c952f3a50e3622968c3af24d14b06347868d19b14afe3478bcca5731a7c37b4cc3874e1a345ce48e9998623a2952c3af253149d61cd8c429cb31a3c5e54a6f8d1e0e9c5c94961804e336a474ca6f202e25844748e59254a2f6272cc96117760ebc3478cbe97771a3c5dd49618eb21bfc179863a91d329bc93a82d505a2405c8a488e925724afc6bb8d9f12c248a49898e59073631fc97c8cdaa57f405c53788e9075e4ae68a48c1d256b0f6c1db8abb25670934950c355252b0b148e8d0eb061923a6537901711d24a5434791d106aa0ebc94ec3ab15d54a5616a872d199a4a4631d863904b210647b1849e91d31a3c80b8bcb11d20d54940c3b7155949d63ae85a5223923a6537901711d247468ce9047093d467627286fc91d30b543968ccd0d1e23a466dd1cd0c7133360d7859c94df29bc661c75525e532f61fa874c99772f0c3478c0a94df29bc93a9017245232ec9859290997729bc93a901724524c2c9404a6fa02e29bc65d868d0d3232f265dccbb0d1e3422537d275202e45241ed928522ee169453785431f3929be666868d19861a645374cc38d1a1a646614ccf86aa1bfa661ccc3199e336c6724ccd999a34bc6c58d671512336e27b82030b8a47448cc4ccda33a04443478ccd1982336c1018f978b8a3e5a942d275202e4a14948c68d075e4a1e34c8ce2a50b49d480b928199220ebc3478cd8a4eb405c93a527f8846487293ed2bf183d49d689f92699816496e34c8bc6a453106c270849ea3a32084283850502224674544842314dd4676346868f14d944fe347868d1785405e2d4913f1147228c80b84b90c71459e1cd8c4ca29f0eac586514d8736298a89ac39b18c5448655f83a3174935767ff863e914706044518b0107b6405c39684bd06120c2c1a783551aba258e3d983d706e2258c1314d5d87b61d348608d5ca02f0f6c0c0901707ae0dac88e87450eaa10041a786faa02f228c1b981b29ee30eac51d48a38302228c2d483db092212342ce81af123e017c03286e6923f417c70a82450609228e0c083db0b5216740d79177091a12447b888a3254a247c1ed9016914706042d483db0b3a44d48a680171eae4a748a784bb2242140c451514f802e0084184830b06aa098a451c3db0b52167400b929d00ca01848bb85411eae018402f9293114545360c0848d0b520f6c2ce81af0922405a89ac75d2239357682f8d5d066e1bf280bd05f1c2a08a41824f7183020f6c248848d0b5245dc2ce81af1ee13fae19b86fa9ee30f6c1b8836b24ea385682f802b1abf028c1844d5da0be38540664d55840607fc5074947928e347c95c85b3086a35526adc2031d81355626482f70df5347e4a38d1f0b662c0467c83db05aa029408e8d3124c1047628a8517083204740154d318832144401581a903c9347e67c83730469345e015813524b534061d68a2099f3) (q (ReplayFast.packedGroup 6 0x1454264808b19f22c0424089611aba0c1411882450c62129401381350ac244d41bc87d50fb63ce47c387a9136a12ec683858909f634da4daca991aea35fa25dc5cb0b8234b20ebc44109750726011811d031a07249a8411d831a0ebc08e81d70eaa32f4251868d208e340a0ebc18d023a128401181d70d1a0ebc0c6811d0946106401189b50b6a146c0928639150d26d60c68f6b075e047425084e5018a086495f868f177e29245e0864f040617049768bc4846b0ee44da411d875e063401185b3023a1d5488e9311267d04761b88023031a16cc5808b2919f208d4052811d099108d6011818d16022ca467c8631094a009c11a4b33888218e2558c3b715612ca601183af031a2ca499f8b2d8b662c0422090470992129405086309653008c1d7818d03924cfa53ac0cb0801075e2d6875d2236075a4b1c07f08f108ce2d9875d23da08ca3d9c44124c104761ee8d31023908ce88e823283af16b40eb45f58b96349a25dc3db083212ec25283090616032c1aa8962846716cc3ae8cb103ae3e220e4c5b326221104823872f0992129406580c50466029c00c87b2831b008c2d38ccd031a29d40e48b292669072653a818d0046169c2ce8ccd092212342fa88f90392247e3488b388beb008c2d392630b3a12342488a75031a333448f83db039217d497c83ab11ad247e1cd869106d62d32120c2410c7507261ed81c9123d140e281802294eb008c53a85038b4e498c281859c94eb0ebc011926314ea0632594c63b048a4a42549d28f020a146c92e844708323d8c544c2450c7529d6347932b07b629d253ec543224d29d61db92b315590636346818c918b0e6c5a6418d831a23149a84947996218442b9821301d61bfa462c3af031a4cfa281c435118a146c02384c883af1d740628cb11d0618420c6c18d229e123424880230b4e33344a392790d1a0f6c4a8905f1c2a0c1411e9302831b0ebc1b58cc28303169c028804d0a35008e0c6802317b20dac9784023804606048f781d7031a0dac34692f484674b3417141818046063411985030fce0ebc0c0869116d525867b5864f0c72139421884a48fcf411c25145038d1a140a373cf7323b118c624592fe8a0706349568233831a075c5dd81810d222ca20ebd33d031b008c2818755262218c42818755197a47840118b011ed612044b0874d2182075c1fb84a50942033437387e723da08cc9ac8d4d1ace34bc0c68a8892c3140c3aa8cbd0c6225843f3929b19224d6c28186310eaa32f495249618a061d5465e863100463354250919d06aa4ba494d41d78046430425087e703ad228e27c886189ee3492318c6310a061d5401193108c63140c3aa8cbd0c621f9c99f868d266d1f9e3aa88a3223918c601185030eaa2cb2281c631004647bc01187e70c621d64281886112c22906520869b151125868f68b2c90c3008c318875916dd1b9e982856d0a7118c628187e70c621d743738c1d15264aec8ed46e78eba0ebc52a8a7523b518c63f38503004618c47b58961208e128c25284e509022ccc89f8ff90dce21846bb93010b8220e444d8571262d2186650848114fa12ec31c46e78c9e307497d88611826107c33086e70c7e1bec55d807f1ed92586240896116662ddc7248ed71ace1a6c5be4ed78e0e4c042e08839113633c695c873a96ef2ddc34d8d4c92c32584678869b075e2e2a430cc1d1f0a3002318c63100462184596463180461f9c31881810946106431e824d19cb4ba496f463180461f9c28189610c62218601184810fce140c89f88611ed6402c97b46318902128425184e50052007420c925b25ee328467285c124f61bec1aa82630c5e18c476b527b9f0a4a1a89fd27b14a925863969357075e302a3f3c7e70a06008c89f896123df411c98984a492c31d644b091ed22d31a349a7513f8fce1d640118b6fa23a2584451c5b7114525863ac8b2c8fcf1f9c4b0875d00462dbc2d78cb11f12139497e4f89894a43dc00e80e323dd3afe1dc89bc96df25843ae802316592db61aa88848fcf25843ae802316da228c3f386f696db1d74596d321094125860118b6f12c23dac82384a509ca193c5b68481165a3afc7c4869116fd3e2698085c11072226c6838691170d3afe3488b78965b12041d78b2d1f124c042e08ebf1072305c44d8d069f131a445974ebf8aa24c042e08839106a226c42491691f412cb63488b2c96db3afc1d78b6c9d7f1a4459d496192c22dba683c6a90e1e1cea4b0c023160225840c0c18111452586251802912c106061ed80231a0e0604052824506152dbe5b7933f075e4d925b7cb6f1d7e0ebc4518181239e0d5434693029caf0eac5824e4b80fe11f25b7cb6f227e392c3468c0e9c97008c24088a3030202948e783551c9629f49614e4b876e2aca5b7cb6f1d7e228c0c083af239e0d545474b6f8d1a3042560c3b71581140e0118503208e41ec2514b339cae307a281cb330046140c9a48e4b0e363dac24081d726aa1a6c0888b7716fa3e249858b6e83af4c4c0eb84a09c970ebc724cb8b1b171a6c6c44cf18d362cd2281c1bb00462c0445184a30052009c66d802303760f6c45184a3004e128406584e50f662ccc00e813d083200a406284811b1649a408892d10a061d748ce835506d60f3c971933b0846392c72487391c75140e2dc821922ee33c42818d76a5a32ccc0dd88a325a1) (ReplayFast.packedGroup 6 0xac0d5859d0c0e1754305846b03c2045c7e8847ca6db01841ff8398a00f16c41f19133005603340d5809903c5083e05291cf092a0cac1b0820f200d2a4e68b8a92a2430f8c16c8685224206b42d5859d07ae4dae19b8747216d448616c86850d1213949b5904709392a4e5499120868f30841a38abea6d70b64344868507c602942db91ed1506473c249830b06561bd4126824506c20304075802b0352078a68bc3af1a2d4da6273847ca1ef131487b848b1ec14d9e22d847ca6cb055c29e53638cb2198c60a4cf98e360ee467c535b835a16829acc70f1a6d4d5e8f589baa6ab030c2004d699ad230929a8c20d0c35120e2418cc494df0ebc537534f875e2c9a9a4c32908014d1e34692a4a67f0ebc5d0533d874e2cfa99dc57d22b1430e3ab90c2a66f0eb45ee52d3a5a623e299ac57b22b14cce03f857d08fd4cb6388882f0e754cae388871318b127de1d289f6a64b03142f7457f8afe1c8a1fbc3f70d8a1d2a98dc57b0e4d4ae634d8b38a3df13e427d8cf4906716d428b459186d616448f788332572362463783650742302a95cd2b91066164498d5323875e3042990d33119df152c677531b86d60d9497152b9906647bc2c89350906720cc1d792b8a37f04948df48338d1a0d948f78832a62f1bcc7df5313875a285a988c42f0a3520be417852ea6173e4c5ec53058772264a703c07f0581326e703887e965b2cb464d41c983922fe2981c55d0a2d4bee11f824f00554be613f845d0ca54bde1d38acaa5eb0e9c5635273875e49ca978cc250736321a807c5c11a4e403c7ca52ed875e2ff2974c3a7168d4b8e1d383af17394b7e1d78bd4a5a32e143488d88a59b4c6c60252c3875e4cb2685c3af1a154afe3aa92aca4eb49d45e552bba26a2fe25a5c3a716954ae68f78b8b8d361a345c552b381be1bb418b8fbea55b1af437b529b86b21bea948c5550a8e27ea946c591251a1d548f69016a51b164408e5285a386142a8bec71109f6172c8be873ea4f716047ce5279814243ca934c3a51361231e463873ea4c716dc8bb51ef8b2247bc80b525d873631d2511ca23075a30428f7c5b70b220f748bb811d823a1a2c348868d1705348e2e085c51a4527e62e085c513f1476e1d68a0ca3570eb41cd83ab1301335666a85a0a33b0eb450f514f875a271e1cd89c6a27f10d44da51278bca117c29f506b80ca41aa5bec1ad16f9446e37f8f6d08f117ae29d853d09ce17aa805c33523e13e9e31c805104b9361e2c087268b2316441b28f6f1b0d3aee1db8ac49c93116c20e45919d763e9c2c883651801164683d8fa7201612843ac85cd0b223922678c89719e13e9e83d8fa6a0170d946c34ff98d1e339a7d3cebb06ca4caa7cbcf870b153aee1bb8eba9f1320dc411903099e31c442e28cf09ee71714986466f90b619ba793c39b18c13b5e1cd8c649d77361c0ec907b094116462c8838c9d071d642e64e5989c6127a6c3d07b1b0e3532724c63906e20dcc8e64e158d861bda6c3d07b075e29f23fec46308f91d863b087fd084d359e231864e9abb118c3294d4da6563962698c4f90b1534be0f081e501c602aa693c4f92355347e218863c9a2f0e9c1db8aa89a27352c27c8d049a070eac4c74cf9965a3aea670c48d0981335627185ec99873c9c76185f71e5532f60f0895d032d32c6030805f03313286383870d0e1231ea64dc9bb074a2e925f7c6530c9e09f436d4bbb97762fec2de8bee977717142e08be097130ee44d84b81970226c42a78be29703155c2a589ac96fb0f745944b7786ca008a5b7c37125fd2d7e10d81e2965b0ebc1cd83ad13a52ca60f081e501c6086a580c3af15270e6c1d58ad6950f094c31e44a189421a3c348868b16c108ce11986910d162e3253ed335264922be2e2854b243222ba4dac5b5024a15dc28e49618aea1ca24a3c3af263524ce2e2854b1e75247e0cf858e91ab0e6c1d689c890a33dbc63f456d8ada1ca23f3c5810e511ece2a28f968e5713243b584788c6317147d344a189421a5434b8b5e8943338434e8b888467366c34b8b8a831b1d4c3a4411d823a1a5c3498b80823b361c34d8b88804704740118233178e063499142338466008c25084e5023a06341d7932925e5140e0ab8540831b08cc3f3802384660474011818d106604740118233031a0ebc68942338046169c119875d24c6251a119c0230b4e08cc3ac911d0a0604749998cd48a0708cc8ee80228467140c08e8233183a3004934811d0046498c52a85a70b3a067c66693330eaa307c72c8a930f56214453e8203074e17f41dc8ba10b8a4d1a119c11d0046140c942843b0b4e14549149047093e13942bb84790c7e3db437d41d78b82326a0c6cb010eb216cc8f69313094a00a4013801d0832345c2bc8514823b008c08e87590aea1caa08ec023031a2c0408e85ad0eba18442b98233094600a4013801d2236345a0e4c3ad141504760c681c9023a128c82392c0839304740c681c903ae1d54988927883af04740c681c9180a008c3188d1f03ae1ecc93c41d78b662fe461285c114b2075c10185150a3613242a18105011617f446a81ca8c63047448f81c9831a04740e4875526221d5465e868d2519072601181c912660724011811d031a18c23edcc6307de3592318d36506e22cb20e4c68d031a047401181c91a3e0dac94683db0b66075c28d836b020a))))) (q (q (q (ReplayFast.packedGroup 6 0x19403093fd116618047b7890312964ffc2c09251125a100429083ef1cf14ffe30089031ede031c0328061070a100473b53fd8c020e94481476d8eda1c829fdc7550e954fce410921ca7e3160445953e987560e8c47783631205246e28f891b124e15144a453e58e5e1bd418651ff866208bc8ff53d18c9a4e3a9e7c36304c543e60f990f8823716ac08d43f78eaa0fda803c0a5200d4dee1f0937aa6b716ac9ad521f87b6487a9e0c5a527a14cfe2d593c0a637169c28a51138b5a444a2e4c0590b9108ee153823a9fbf01647ef47af85e61a2206ac0d50f5d4c561c2922e9f9719247e58894a48f010c7cc523fa79e164287bc5fb116e1cfa7d1c56b08f93af61aa8249058930d63ab85a527d1273e0ff8f8c8b13162498d93f292171b4c3a548518c7209048e6457f8eae15fa415c12b247d1d3e1ef87328b13273c3a7875720de273c3ab858917420ebc41545898b123fc462b85a518be13ec2d88a610b5a312c428874f0c3215f42dd890b032e0414283881f1f0e30d42c5490b86d2057a428c5891fe21d3c3ab85430c3616b49f293ee8b131d5c2c4882b8afe31fa2c4c851217a315c3a787570afa186c30985a50b5a16c42d785bb0bbe317c62593e514c230fc27d882b104220d481885070b1616240de84a91d7920ae385890b10562204296852f089605047d18c7d262a1c8463b86690da611f4569807901993e8e4858fa3222d21463a787470c311d3e428874f248e1d5c3a4833707f60d9499f474fa7e231f49fd8c7f0bba315c2ec8c5f09f61d3c0fe83b9075e273c5d0820d14c243dc61ac1a106ca30d287bcc5f0b76071c045869521ee30fa9fdc6090eae1c8a9f8c75712164ff430493fb0e96445c10893f1139d4fee9fe85df12161d1c9fd53fd8eae242c3a4924721820cdc0668211139e0ee442853fba4ca1bea9fcc3b9139d48fe2b9923ea7ef1a4c63753f58eae1cca9f6c3430819445e36191168e9f16bc61f86050e9e43049f6474f8c0a16bc61f874f0eae242c0668211139e18349f853f3877231fa9f8c3b927df1c8c63f474f8eae1d3c19483370dfa4fb23a7c7570e9e1b149f6c69518f93e3627c810b0a0e3e347d253eb865641429f4c5d90c2d4f9e10185fca05340a437b53e59896151c62b53e380fe054c7fcc56b0331338e7fc8d9b0d2a338a7fcc68b1ff1224e44991d8a7c317047ca53df8186031436d53dd88d21afc32753db86a21b0437d4a87888a2a1a96bc3510d761bea070c0e101553bb69b692d6941b2834776840b1d613b164a38ec4a1d316ac8744b2d99f22cb29acc70726b14f662dd8614937f0fb44df50e9a1d203329ebc6b50d820ba29eac04f02754dde185830d069e0ba2681cd03075e4dda9e9c25b27114a7694e8bca9f133e2498053d18baa16729e7c3dd27094f3635a8684a7970e8c5a653c98e5e079a9e3c72f0df12cf61f783ed16794f161f683c2a787048c10d411b87c2046c0d581e4a78306ac2ce4091819602429dfc32506561a129dec63b0d6a462434253bb864a0b82811c63b20464ee60288638812303141ad4039807202429dbc22705cd3e9e1148fa6a38f471c0bb81651b6d43f607f81569a4b009487e44839a4a120c69e53b5883200aa9d9c1470012213a9d8c0f1028d47ae39f8f9523d54d6691e9358a75f048c0cc539ba7362e3a9d6ccb907d2321a9cbc6830d12089c9cb53ab892213028f7c3b7074e2b62430d1ef10c233ea9d4cca50b8a325a9d3c41727114e9656c83e915c12b0e1f78ac2a7470b9c9d0d3970d054e7e1d58afa90bf0ebc42f539d87da324a9cdcd9f059232e29ccc3af15354e5e34486bb05c14e5608d802aa0471a24811863aa7230db49c8536d80c6031c9b653938186031436f420f841e1a129c8c36f00554e3e19a8286859b0c84166538d866a0a32558c3af15612aae1d783b715554e2e0c3912907314e261b48367005524f64a5893d0b7a24da560c9290a8a24da547cac1075e2a3a9c3cacb0b822b329c2c5b122b54e0e0dc81e49aaf1d048c58d570b8235c29c0c0a523814dfe1cd8c38a6fb054c1cc537b82460e026b4cd691d7f0ebc75f528987da4a241e24c2b87da0fbc61553798aa230a29abc20d0c2547ae3878c789d5b32843904a0d880a101c7564a0787d227724fcc9f9140e172c4fd4a05941a16f45024d03a6ae47ac6815377a3d60edc4bf5375a6ea0e8c1d2898ea6eb274c1da8ad693030ee41d383b713014dce57a83ab17b94dc61f783ed187140561f683c1202a1d023efc7df11312aa68d58aa9074a25fa995c70726554dbe062821aa403082c0664ac195823092803c5b7098d21e66f088791c392ca62d5859a841f44841f1868909ca18e431d8419049a095c122820f0d6a1aec1438b29200e12742d587330dea0c249008099019948069b68a92a00f0f8c2db90b9239d2ca693191770b561272107c63b048a093431c80510d12106427283e3200e083c2d586cb241600ac07e9201020643fc0f2420f841e0f8c34486390c7601441268245200e16ac399875f0832139436e80c7005606ac2ce85ed01fa15b45945007883213941f1849d23ea16dc8e7832b06c20304075802b127203ec0f1420f8d12139489083e30b621ccc3ae863b049a091412c820f0c72106424e936f0d96482c803536f8eba18e420c84e5093a16c436e80c70186) (ReplayFast.packedGroup 6 0x1994589865d161d199632c8663162d197e33086670cd2360232dc65b1b1a197c6c1465b8cb619946ca4eed80663bb27f6c2af00e136de0b4817b02fa36da7c8c22f05c13e2e27191f29e4716140d94ef1845e3dda776c2a100d13b960ba81fd12823b92773cdf11bc637946f58fed1bd93b3602191669d933b243238ecd0c663bc2764cec90c663b6275bc9b1135a17144de4ea584560cb41424e7381d241c2712c0ff02b1386e270841b08d5376e32291fb0f7e2174336423b8c8e08ec2284d87a20211446adc00d0026099a651c6970d221ab25b3c4df09a617ea5b2c49521f52d6e2d285d90b392d6607c815a96af0cd41454ae7874e0ebc5c94ac182a6066a4cdc12b070126662de85fc9293014483a82648eb71d6c5b18949269d252e26684f091970144132475b8e4a1d6c5ad87591ede2d947cf8b59119625845ab48cb8b8a1c445b085451196208490e8693083e18e45ae494986c62cfc4a48b631ede2d944a5875b16b60fbc39485810ad2150c4cb8b59040a23ca4a5c9490e4a2d8a4a4c363267924de2d6875d224924be128863a925713dc2a392c70a0d24a609585770a31246e8d3873e907f20fc4cd8551133124565b58b7f0aa6268a41fc5570aaa2d9a0d2c5cf034a1e6c41f49038936166a478cf35057923b688388eb87d2239e3d187cd0785233602893b49197212444b85fb0dd21cea461c5e3165122ee7c5858a91631a5457342dd98f20e6c60b42d185ba0b442c848a181be419a402c05720651f7612e83651eed1bc615a8225050919de254922a8c570e248634509865a033226ac4d5082a113a1cfc0ff1ef108560fc909480ab142401893e900aa0e7c10a45c38d6e1a12177c5a70b3901560188509042a22cc48d806300c20ebc1cd83ab124e243446b836b0732244c1f386771142018402f8055020a064c0fe862b103e209c41087cd0ff221241e183c1081a180c2fe81f506220bbc06f86f10b863efa33bc06300be242441387dd06f208c41604031842a361c01845098a12238c10a8031074e19da284c2150062142446683b70cef361c47c4509842a1424475839f8aee0e7a284c8ed116600c430088f90e16152c1b588e700c601841cc83e709ee1424315d21d083e3ada284c0c70182018c02f881f104a1f343b2888907821c8433b82c70c5623d416082c311e21a1412686b706bd0e7e030805f03363e447ab421580620854454839f11c60ee430088f8873f00c410a88a907523dbc47c4215842a39cc284839f1ede22e2284cf6f121908561d683af0c0222e209dc0d700d903263ba806a806300c41d780c700c60e9c90488e2806300c40648935042a007c00b85750b0204ea10ac0c9126a00c428485811161032645980c911f223ec2e2838c819322ec1cf8903117600c446580c90bda22cc1c6892b11de22cc1c685c502c2030449782150b56230c3f28823100a15d449449039176058401888b3003e005c09d89150aea240a48ac8bb071a232e47c9217073e2432461c06300c20e641f3836b0b3a479448a48bb9176230c969836b1dd9230e2c08030917724dc4594031819217b4459806100be230c0cc80311176232c49bc8b9127e0e32465c54d238d22ee030805f03321424458403180c2017c0cc80311162155c8e3403180c2017c0cc806500c6152c8e388bb127e376c7918ee71d0e38944a480309187232c46188fb126e0e34651493791664a34060806100be356a465c8c3126e041406485ed1166018402f801f002e2b04494813d027624244108849033607f40e681d50bfa167449548c3819217b4459801f002e230c09e813b119617146ed838d1236018474380631dce058402f819b05360e240e681d31d4a386c068802f205d232e00f8017118604ec09e80c90bda23b446585ab00c2017c0cd81cd0b39232e495838d27d1230e461892b071a46fc461892b071a03242f688b30182018402f8ddb1196252c45c8d5b824a4ff24a5c54d02da3a1a465c3af1bb60e34459806111f2152c74388cb117a04944a548cb916606ec6ad48c3916603242f685a70b3a230c1c693f11bb6232c47c854b22f622f46adcf571ab545ee0308e871f2207349ff88a89197376c1c685a70b3a01841d792b1119645ec7c881cd1d0e22e49ffc1671d814ac600f801725614ff610c819aa7e30e348dfd1bf1269230e459801f002e171447688c3256306ec9588134a7d30ebc49a52b180c2017c7ab819a918717144618f91251b0eb449f52518f524a3a8dfc3af11d945ee2a188b3123615347c888b88a5f0fa41e144fd81e213f42974b7d8b562df27e5c4dd043e3f2a80ec1a120393b8e2da91be81ef03dc07885069ce70e841d988ac9ce315dc8b7496789ee14b24a5c16d1151252632492b0927b107c23b492b916624f42e285c1125524fe45d85c51161240e4b385c5126923be48085c5121d236e09e819891a31adc94648b3916625249f488d1018e0304031805f05860b0446d835f049223ba46dc06327d2234402f82c105860d5446d89030d3624fa481c8b327d223441288902925b169c2cd4903929223be1d788ee9167240c031806112960e342dd917b125a019473885211ce616049fe88b292071804481838d0b7645ec496894b00ca018c295852302864fc4771494b92961804481494b8712252a8bdc56922f5252e1c685bb018e)) (q (ReplayFast.packedGroup 6 0x16c1338fbf043a088c1758ded079e3dda07fc2990dd6191405d83131bf21f2c6fa806509c2106c0c6886f1be203fc8948ded1cc61efc40e87f511421ab42538675093d21be0fd81f31bfa16646f2418d883613843758f4b094a129c33a84f1213a211440d40ff9bf21f2c6fa841b09c2019434f833b0df61bac189826901fe37940f481f103ea379c6f18dfd0a6e06340ac815d00324e420c6c0e7030e084416187291bf645bc6798b1e81ff191434f80bb04d216646fe81f903de378c6f380ff031a46346f68e630f7e20743fa84f30b8e1ac20c6c0e70186452490090fd1f6e0b0c1b1818d1a051e066fc8641062613d4033833b0f02133c26984d11bea38046fe8065077e379c0768f5b1be221bca3b8de289eb000400590ca877f190427380650c9a37ac6ff8313053213d40668df901ce368c36983bf1bed1b4e04484cd0f010efe6ff80e71b4619346f582990c821b4c6f894771bc60efc1c58df31b023f1c878547788ba118c14c864100ca51d41c18d811fa61dbc036802d27211b4e23180e709ce1d1c8ca85ed08fe08441df839302b913d66ff864d1bd60a64189864106621b4c3658ded010e088c73182670f7e207427384630bda17c46fc86f3099a13d46fb84a724514dae0388da2877f105c3268deb1bfe01948bd8def0532378c1df8e59069219d4340936b1dcd0efe3268deb00ca37fc8bd8def0626129c6fc80df0de64dac6f881f700ca45ec6f78dff0c9a37ac14c846d0832138c6f883bf1bca16641a484a528ee1b2c82980cd01ce368a1dfcdf100ca45ec6f78dff0c9a37ac14c846d083251e429b947728ea396435a86811bda0dac1df8c8aa8f3414c2378da2a8ef019420c843908c64e44a3ac10102bd414e6f1816f20a551ce6ff87cb855a1f2a876c4091be11f2e376831701be1f2c1a58643099e43b44328ca2a1db1bb418b80df0f960d2c321885921cb1a6c33647cb8c860c5c37680df099e1f3c3e587d31fee203c40e895f08aa439435888a109e6103c20a85c50cea129c6fb8e591bf9232e6f783170dda133c14780df1bfe51cc87687d106960bac20288cb1be143b6405877712be001c03648cb961e37ac19982250c86216c422866d0ce21ac431483b90e6a43b41ff8df306ca232aa39c067058951c62058de6a8df0a746ff48678d623c6c4208866a8db1ba46fc546b89a6036415586ed217601c2a34c3e30132079a4b9c755222e1bf24b8c97112e615444bd546180ee11fa50dcc09075a286a8dbd461075a0ee45e54d578e7a1c1c6ab4e69933a1a744f04d799af230426e3c5550aae33f2657c355283531ee2b591b6986732bc1f48c7a96ab31d41f48cac969f0fbc1f68c30967b0fbc1f68c32940f2cf45a783e916a9245650389be8517245414549bf937e27526d9cdb31b8e05b47344db382fe36ca9d6d3712759519e1d38c74a6f34dc41f6944707de4de248ac6d7058920fe41f8914a8cb27344e954638b6e1302a30c9e5075e26a2728d4611ca212c46fc5461896a12a46fb545f862a2012409c0d91026252aa2ec1670295516e27493d10c9a00a42355459a466360a918c4cf246143062ef90c0a8af006c05454558d021bda80fc3af156d0346068901ea8a7011c09e54518952252c33d8817902e2044243544f809e04f24a5c4a912952ae61d78ab8a89b13a437b544b8d7e0332a24d1a3233e0c2a895c31d22553e9e35a86509f173e9c12f4a37946e3e2aa23c3ed07de30ba51bc20503fe28da7c5c989040625a2772c1030361325662783e91929326664c83e918b536b635d86f8928325047728dac897312e42c98f8aa88b080c7d254438b62083499d544184fe4df2a1fc4f70a8e141aa1ec4f90216141aa1dc56f22b150e62d893f4a86f10ec89c54358e36340a956c75d2559384613f82c2838338440e08e8ca86719c442e87bea86337a43198df2a85f3fdc228542d84fe194a1e5c575079550ae3978ccea8531cc43978437099218fc7ff86fea84f09249bd5425823205442b08198a1f7009c0d890faa8470ca40665421886a1322a0fc2d907b6487ca0ec30b01ca02a2a0dc3df04920c128abc56b22ad506650b84ed13c95046a088bdca817502c51054178baa1842a0ac3b9075e26caa09c65914494e7e1d7939ea823108c5e5540f8b32179a078c0f10291503610f829104e1502e3498a2ca8131a4c61054078d2626e2a02c28d0575500e2f290c099ff13ac32749ef99fe155c4f74a118aa21554508540194f2043452c53ff82ae009414653fd8d32310a9f8c69917954fae36286f8a7d3118423e534f86a209ec161533da2f61bda969c69915d54ac619a80cc94330eac6074a058422186a4fcc9f9140a2862946c4690a7d49663638684a4570d4c18650d187c6434290bc0fd0055482609f90faa37f1b1c32751a784ae18ea220c5b3088214528bdc4eb27d5459e3638650a24b15bc22440218052008400d8b6ea20f054c29e50c78b4e1cca417c711105e1cfa400c4f70e2240242e28545105d038620984871002109a01fc03f01c1156e8da85ad0ab6013c28a4f7da43a13dc7be509587e20f0283ac5b50a3541c635a8682a0cf0e146c0496d92f60e9c4b650339a6e289c2a48d109b030c7c1394b0f89ba4962332c0d100d9197e0f680dd0f1514762d9851c8cb7197c32d8b15163e195c58c465f8cbe) (q (ReplayFast.packedGroup 6 0x21c3268df500ba37fc06780c501860a446d180e720d237e46f38def099e1bcc18882ed05463efc1a581ef0fa637f440e8189246237ea148cdff019e00cc154806d0ede1ddc14887d11bde0c44176834b24cf1bcc6fc42919bf20a4426784d31bea1934700429181d6379c6fc80cf0f1e200c0198641010e0a446fa906510da147c008926701720c6c18e8df11c02517c6f181670a5605146fe8383209d517e1cb9474a4cf015c446884f1bc607a40f68de51be20e5c4ae429181d6379c6fc80330ab21904118876f0eee1de47e9885b103a0a446f5864d1c0237fc15486e90cda499ca1893b388da37ea148c22106320a441374fe181d2368c0198df9019e02f426684cf09a2134c6fb8df51bfa380429b8e1b28ea19341c182a51fc237aa9afc0e91b4600cc0758de71bf2033c06181eb02ce4d7c6f593b3099a133c1168df71bea0a1c1468e1b051e0e0c28f80691f9251729d9c0cf01d2368c0758de726be37ac04380c327660a1c146828f111a0c6c9ffc3911be14ece06780e91b4603ac6f3935f045a37aa9afc1eb06323f0a81bc16102ce055c6f1501b86220bb481b901a9947190c6ff44d78a3e14ac65141df83f207d40f78de31bca379c0ef84d71b454c56401878f262a0e0c1cb8de302da052a98acf3d1e6a37d4958c64108a9432e6ff86f3067607f4076807b00fa11c46fd85f902fa0ab4865510d8a6e37f27a7c4d11e9d434e7e18deaa19726344428988a19319d41744815903220547f293b2a0d3017c83443f587ea40ce2038df0873f0e7c2cc90ef07ba3f02816c08706361e12813c06102a6409c816819d1bf202d405d84cf099a13442698df51bee37f47008e1b22f60efc6f7502da04e368c05a80bd02a605841c18df9099e13342698df51bee38042368e1b1be61904326902d1bd61dbc14d8fd304e5409e6fc8061099e13346fa8df708363fd603a93909c4b017c07384731be611c46fa8df90822133c6ff823b029237bc27580cd061e0cc419a8ded1bd6088c3238299219106260f581e91bc637940c485331c493f1e6fd8189204d232e3238dfe89af01746f780df054200cc036876f10063f4c4658deb0626087c10e826d1c020e0c27584e51bfa37dc26b84d503f207d428f8de312ba3792465cdef01be0a84019806d0eee1f443b7880309963f1c32088cb1c0213ac2728dfd1bee022426a851f0a5614846f18dfb030e4ffc71283971bca37c40f9945e919737bc15080df062e232c37691a306960bb46f64fc79fde37dc27294731c01197e1158225060e37e4267805d1bfe08ec32f8de69947057c6f1465f8456089418380e920ae37e41938ded010e018c73986e106161cbc1ed8f5d1c2a37f41ff85d31be2207418d865e961f134c7004831844a37a44af822b1bfe11bc31e943120ae37b46f48def060e0bb4418495f845637b411880e91bde0c1c176846f1bfe18f4a18883185462a8a33bc0e701d2102e6f3840b1bdd19be11282b5050d19ae2028df0897310442678149047618cc6f780df0de612e43238deb066a19ac2728df71296443433b466b81ce017c066455981b201b225ccb0f08a108ee0a4800d1bf611cc6f984110322039c2678f6d1bd250c401e82a7047637ac15b92071fa20d8c00d938f0c8218f42288ab71316202c1d9866e829300346fd84731be610440c88e010f961ba46f78f6d097237a2006c00d029112e61538ca28293112c2a18474801b039c02f80450cd6003400984151bee05242ac84e50972191c9588dea8973039c02f84cf08aa147c29285211bc637f40c280811c4a42cc8bd8f5b051e379419a8def1be207cc6f580df24090526022866b082a37dc2a184cf089638043e586431bde1c7c0a484550a3e14942908de31bfa061404084b90e520adc28b8655206505263e58def0dd2190c335801101ce2024405879510b6435c147829d054e3f440408deb1bd205846f18fb90a4a0e0c0a4466b906238043e5864312be1ba46f7880b10b6435c38f828f053a0a9c3358deb1bd218a47dc8225279d20c607384cf0ab2114422786470a4a14846f58de31bfa0cd427590b28ab3039c02f880b1f8a15644188fc71bdd20c6073805f21a515667fb881910163f1440488411062039c26780cb09d637f429085f3213a37bc38f855902c23db47e88de9051e0adc6f58647262a087c7fa826f1be20e0c05c84010e6a3c6a84ec0df0de613ca7e3c0cd061e0cc419a8ded1bd6088c323829904dd399e6fd84731be5328e321943112be2c3e9af866c90cb10542098df508de37ca3e7c4e10ca916560438e66852b0a646ff4267852a1bb406f83210c92137413387cf10ca328c1a542678c9213747fb900108a2004c44a421d81be0c8414b8b0e81b7036c0f78266831b133c6fc40ff81fe37b473187bf0fea1ab433a867b1bee16647b540ff89ce017c197912907a6039c6f381eb1bc63f04873859528d23e42058c0b10c8a0a6473187bf0fea3d9c33d80ff1bed002e375864505320c4c02d821d0016004c00282231bda0cbc17182e905d60f4c1a58de50f9e3fdc3b9895f00da37d46d18fc71bfa137c0fa818c9f8f019427391291bf2039c26992b303d2379a7b3d09d1143134c6fc486f87061002133c6eb0c8a0a64189818d010e02140058ded1bca3d9c13783d3065e0bac3df82e50fea19d4356418d8626) (ReplayFast.packedGroup 6 0x20f46f3817b28ba378ca2d801110da4d7c36e8ded1e820fd479a545d9bce5174819545f863637b2a2ec397209e4d546fe873509a207bc2fb85d10a3e517aa2dcde7028207ac8718145032637c41c183fb26aa0d947b78b2c854f07dc3b9805901b240b46f6876f100605040048011109e0c7c18a8deb1bde0a9c6d1886d2346467c1478de91bfe512482b840701d6379aa24c4e9059237d2436c6410c9a21b46fa42a784560adc1538ea4a86707dc02c80d902ce50bca18876f0ee6200c3c7945d028a147c0048011251a3804a2d8df5099e21b48168641234637b2a18c0d900d550be0fb805901b200040038003006605146f487991fca467c406864110da37d43268e01251b134c191878482770a5c09d52239bea328c6fa8411099e11447fb881901be174a739cdf31bea1044267805d01b2138c9118e011ce6379c23c805f01d241a482b9061065237ac6f68df10c9207b4a17902c9ce737d426780d9001603ac6d190571bd619241908e72a447138c195906908f148164068df301b2435c6fa84cf2462104485386e10dda11442908e010c8237f484d90eca1af17e486b8dfd09a244ae84e8dfea1af17e46ff909d09a6435c70044ef81b237dc72884cd09dd435e03284091be2432c7ad509989d2419e1959068912b03646f58df5043e22543df881d0016379c06f92309f7f021c1768fbe9fa305040cb481589a620527b6c30f062e3db240ac1eb00b203642fc86e9102a13ca7b6d0691bdd05ae0b58dfa9ecf01c43b7878f2131036606c80dd1c493c6e14f8dfe9ce70a6c9014e678d021942712cde70016368a205c00b081537060b68da299ff05a46f342ad855a37ba433c8671bfd0d761ae8dee90cf0ac46d1485d82da378a42cc52b08a9215e3b7878f21c5210e1c38df081af10246f740b180ca03348948333065237b46f58def010e088c83f80d701624812358c321053e132c27384e10d6237f46fc8df701b21b4c2e384f2906313a4235480f863a38041888def05224d7a357c29f0c8e3702339c4e31bf90a9e6f1800b1bce51d407482b7064e0e0c1438641054e3f440b08197119211c46f98df91bea1044267845110121e540a5852b1bfa33fc8344671903a1e62153cdff0086011431e8045008650c46f48de30016379c15b8169054e01d44c5466d9bce12e61cb903289570a946f4448381d642ca164c4cf006615643bc881d0eee216c06c82c91c021ba432184f10d3219b2164c4cf006615643bc881d01b213946fb86ef095508ee6f18191872e19aa06fc6e91bfd003e15b94731bdd0036a38800b9bfe002c0068df5001e037c15a88591bd106161c38de282933e7c56440df9bfe003c25c8dfb001a435a007c00d1bea37fc1568def047637e2006c00d001637fc02f82a7055a37a46f78043233e3ee422e9390801b002c0068185001e37bc15b83272445003e007800a801b002c2418df101ce00346fe84e720ae51f2007c4830cd5003606f8de30292003c320800b090637c4700873903ee12e46fd85230322210c00641918016468c6f681491c02137c2418df10e7237fc422819109c237e46fb86e92255064642287f30016468c6f680870292380426f84831be21ce419181f700b237fc073883120ae0a246f783830dd6410c35782c9256637e20a4c00b09d2037c41893d081bf002c24180df1be1003e00584831be2003c06fc2b728f9003e70084df0016120c6f887390646378c0fb8dff097237ec2918df90dd2219a006cf1b1bf1002e0068dfb001611c46fa400b801a37ec7128dfd08e637cc0058191051e37ac6ff80e70c8e104426d845110163fdc7e288191cc637b4198800f1bc642cc2728df91bee08ec6f780df0de6252a007cdeb03220a3c6ff8647001a37ec2398df3082238946fe84db08a2202c7e288090f2a0e24138800f042900366fc800b1bfe039c02f800d1bea13a4066800b066e0caca3e8df08017002c2398dfb1bfe11bc86b400b9bfe37ac7008645064206441478673029237ec73982b91bde1c7c33888571fa6203c833826f28f237c400586751ecd05266ff84711bf205246fa4673a8da37fa0c8cdeb1bfe039c3398e011cce37bc0c88f6d1fa237a40228293286251b46ed41919bfe19141908191030a37ec6f1829d0e3e0e2413987bf10ba1914a3686709ccf37fc322832105321bac25c8dfb1cce06146f1871f071250cc1394e679cce37d46ff86eb053246142378e739bd250c46ed46739bd619cc6f78e671bea13a4073805f019a0cdc3354e679bfe0a6425c8e731bf512e66ff8191230a37e42388de9097237d2339cdff065637e411d8df509d241a2241cdff0ce6039c7338fd1032237ec24190d79bea39ce0068df89ccf0a3c15a8de91bfe120c6fa88599bf212e625c800d1ccd19ce6ff80451be6010c6f48483054e37d425c8df88907017c0738333019a37e42748e010dd2139c6fe84cb090637bc15680df28f61c7c2f984f31032216433990d70c8219bc23794308907017c0738333019a13846fb84e71bfa13a415b8e7324463e0c37b913703220614396875d0eaa1d64a248dfb1bc6131410c83ff251a1a0c38f85232292120aa3fc0eb20ad51f62028deea8f711c46fd507f8c8e19146fa907f1c0151e606f8df8a8ef10246f350498dda4122166c4d9059951d60f581ed0fa7378c1cb8df08523)))) (q (q (ReplayFast.packedGroup 6 0x1e6c20481a31bce06ec83c40c9816a37d40808de3010a07c407780b30fc214946fd852b1bfa3f7c0b080590f061e6c85781bb081241e46f340bf9be202d46fa818d020202d432784010c82378c0f880851bea016405980ef0f121e2c05f87f3101a1e540c282151bfa13ac22884151bee032439a8410819343e41f98ded077a1a0480940b5816a03240c28df0819303240b58deb028e09f405a8383004e006400f8b6f07f5051e05a81011bc6053405a8383004a404475282851bde37b41999479028e37c20b5c1011bc60e2405a414787d2069a064cdf9004e0b3423581011bc602cc00f867b1bfa14c40b58da302de032405d81eb03ee379c6f89265028e37ba1a2c03501b2204c2788df7094e0d220a3cda301b237fc7f686f3055e1ddc3bc87d1103a0d2c34e84f08193009c166846b0cf637f4298810102d6368c0b780d90a3e378c077814701921e543ba834500e23c6c6f5416b804e0b34235867b1bfa14c46fd851f0202378c05980ef001605ac6f38dff03d620540a38e010f32426440e90d71bdd19ee06c8027059a11ac0808de30b7607e426880c91b4611c429d40c9804e0b34235851f0202378c05980ef0cf6051c0648fe28cf7040442e45c987a637b2166c0b5070604046f1802501960a340a6c3891bd502d60808de300b202cc07780b50996139c27084e91bfa37dc6fc8e0103f2022406c878b0fc220742918dfb08da37cc6ff86e9129502d608082cd0f2a1dd42e48da3016a37ac0a68def090a05bc236905b1be51216a3c8fed1bfd0d1601284d3102e38020a6c345029902d62e48da3059a1e543ba87971f8a02cc09d84851bde02d40a645c9859a1e6440e800b08de11c46f38df91bf648146f7814d21322c3a242c0b31e360efe1df806c82770a5c09d83bf800a09b2166c1011bc60b340f88294816302c470042cd8202378c077814502d63702165c29f09ea22420b5c00b08e205ac6f3414d8202378c02c80b301de009c165832706520c946f58df11bda07dc043814d08021e12165c1011bc602cc077801f019a41a406780eb1b46379c0b381eb028a3f7c064c795000203220d3c0870202378c05980ef03ee069c6f782cb1bd60c9c166905720d203ac6d18de702ce06147ef8345914221b4700418582020612166c1a71bde0b2c6f583270202378c0fb808700b202cc01284cb09ce138427480bf0f1237f46fb8e010fe2211433d90430e720e0c359864105190b2e0808de303ee021c02c80b307160b2c26584e709d202fc6fe8e010fe2410a165c1011bc60e2c11181a71bde07dc0438059016603bc013801f029a1f143f78785059e0fcc3558e01065642640668da301d6379c6ff816719fe1ef20d3c1a7052b040c6f2414d9fca40040a6908b0689069e0808de303ee0f9c16380ef033e0b2c0d385850f3a1ab46f582cd1bee3dac33a82951dcd0b3607781011bc607dc16581a70166021c2c2879d0d5a37ac1c585c91bfa088c02c8027059a11ac28f87e110d2121480642cd8c820b3470083bf28ed1e7627384e11bfa161c6fb46ad810e02cc0808de303ee0164163879d017e1e548cb8845004e009419e8e010f3e19048918dff1bee1bac33d86ac8f3f04046f181f7016603bc013846b0a3e0e1c3f0433d866a193419e479d804a205c70084d9224637da165c1011bc607dc043805901661e743cf8fe5017e0b2c6f58e6f066a1e8282dd0f11bfd39be26581011bc6009c012833d0c9a1e864508e00867b0a3423583830a3e21a2165c7a10f8e1e74800822307160b2c19e826c8cd70ccc33540b1816237fa148c4cb01de009427484eb09ca37d46fe8df70b0e46cc20a829099ff0a6414f8def20d2368a651c18d1be91fd629b88308ecf13446fc46b18c8a37fa13ad09f04e9003e26e828f001e368c6518766880303646fc429189120ef486440b3816604046f140b3861e007c14884011c020094358836f051a1b2406686c7050a1fd46fa80b901de02cc03e8da302da39bc0a38dfd0a3e14942f68dfb0c12516a208c215028a05346fe851f0a4a17b46fd860919fd02ce18782910802380401286b106de0a343648285051e1b1c32087f51bea02f4059802700321e643ca880d0eea114442c8455000e10542088dfd0a3e14940368df71be617bc2f68dfb1b4616645b291250de218ea7b2c00d1b4510061918df10fea0a44358830f004a0dbc14691bf08011fd6358886d0fea3802436c025102f0dbc89e47f5861e007c3fa8df709c2033435880270032009418e83171bda37bc1b7828506a64bfc17047f586de120414886b1004a44f434142918d620a44700831d1bda1fd480946d990da0532148c6b1061e03bc012829109d213ac2728df51bfa37dc36c828d0706205c6f1852b042a21b67b284d4902f0094358830f0db20a341cb8df123fe517a36cc0270032007c5b782910da219042728df709d637f42748df50d620c3c077802505d237b418d8df10806416c1c18115822a378a148c6b1061e009c00c801f004a03343fa82e91bda0c446f786d9052237a49c88fb88db31b641ac82868feb007c013801916dd1ac60138019003e2dbc6f5830f063e37c41b783fa89df134c6fb8e5109de19ec209881687eb1914190829f04de1efc40e87f50d61004619a8033051e03640338dff289201b482b876f01d60d641a988030f1e) (ReplayFast.packedGroup 6 0x62606d8df51bfe1f2c6f780e90dd2036426e869f0016379c32a9057031237cc2398dfb246220647fb845108aa105429086731bed062606d8df50d3e19546ff87cb1bde03a482b86e901b2002c6f3826724463fdc6fe881909c603fe4a58df681b7036c23080db1bfe37e4374800b1bce139c6fe85f701fe35bc238861281ff1a7c06d8dff1bf21ba407f800b1bce139c6fe85f725fa1a7c37b8759076e35c207fc00b1bce139c6fe8df90bee016c2308b1725fa2c2206dcdff01b60ab406d80e920ae51bc6f540db81b637ac0068def01d2415a06dc00b1bce03fc6fe80db1be2035c07f8dfd0016379c0f784df1eda017c074906104e237b206dc4df1bfe002c6f380db1bde0ca483440ff9bfe3db40058de7031202ec0f681e91be23794a3680fe8313102c7b6805f01d241848348ded065237c41c28e630f761fc43db8811001e0b3c3dc818907e50b3e73187b71ff6088c1f682cf0d5609c62008594831337941de81b90b0a16646fb84d910ca21f202dc401001a37bc15c8de9056e37ac10f80e9051e37fc0058de700be003c18790690996016c05c8321063e0c646fc8e011be237b484c83bf09d641fc6fa8df71bfa10542fb84511012202c4208fc504e20e0c26b85d10b9e1cd42c391031bc9016e6ff800d1bde0c3c83484cb056e37ac147800b1bce016c700909909d637d46fe864703de361a02dcdff001a37bc187906909960adc6f5805b057237a4147800b1bce19148fd9001090a1e140f78dfd0312139c6fc88951bf512166ff8deb0c8a1a7c04481cf0f9e37da187c00d1bde0adc6f5828f1bfe002c6f3830f06560ca41928e011be237b432281ed11421652235c33721d9113e18984cf0c8e427440c8ff7200242821dfc4e520cd0e7e6f381ef03d237f46f284e3073e503a14ac00b1bce003c2fb85f91f8e37f2133c4cf210506166fa8deb0626036426582671c0213942758df71bfa06144658d86830b003c0f781f91bce378c00581851b461354405880d1f8a1de403883bf02c20a520efc33b1c0213946fb84eb1bfa1054044805d01b2132c1348225045637a46f6831103be3efc3c487850de61f1c7fb8e0d089e114433e85290a4e21c20efc0cb08ae077a208cdef0de651e427484e11c0237dc2088225045637a46f682a30f8510462708df709ce37f42748e0128f2003c1468287051e115c2088f6488af07e40fd87d28823015c0448317099641244029181005a105c7b1440381be37f426880d9233e37a4019806709d213847008df71bfe0aa4374806d10261de46f9881d09e617cc9d940df89ce019c06f84e700c6015c6f7841108d614dc6f1816f090a1dcc22b84030199115e06c8333065a0cd46f88ded1c0207dc043928c88230364014840f082e106c6f98df7099a104414791a3271e37b470086ed28a1104620b8df3006a106c6fb881308131bcc6ff40df89ce11b42988df31c3600d46fb8dff00ce37bc15786f31025019e82b801181d6379c0bd919f1bd200cc0758de71bf2019c067800f0812493c79a828f002237b40348e0126be1de406f8de3103a174c86d8dfc881337fc0758de7081212e46f14409819e467c6f482a900e21dbc3c780eb1bce0e0c9af8fd51bda379420391a3045637c41a98956880737bc03380c3051610149ff4349801e147c2928de3072e057a166c297062651e40078773200201c409d816102de0a561c1815685230a5ca3c87811bfd09d66f181f720a5069e0bf8070830b003c28f852102b2061c6fd4173801e05640ab851f0a6e0e0c6fe8739208605cc3dc83bd0b0a06120d1c2b11bfd06160dc8de482d743941a5414d82c205340b7414782da01c2064c4eb0e8e465205fc4e3281d003e0078294816b1a0482240b3a202356c22b400f816a37d40808de300b202cc04281f102d637bc0a394790c82003c3b48dfc801f02d46fa818d017e38040078df10e8e05ac6f781a3003e009c00c80c907062dbc20140c982d637bca3c8184801f05ac6f7800f1bd604046f1838b019105ae05f8e01001e37ac0808de303e202cc195840102d641a47e18da282d702fc70081011bc607c404280b51bea016405984cb09ca13ac3c58df71bfa203420a852b089d051e0808de3001e37ac1c480b51bea06346f780c91be251e405f8e010202378c0f88085016a37d405980ef0fc2147c29585251bfa37ec275909b0e8e17b430386fe8193068ca3c80bf1c02003c6f581011bc607c404280b51bea0164059802502d61e0c43d80c9028e1e6c408851f0a5614946f683bd1bfa37ec14882e90cea1a046fb8415091216142f3860928ed068ea3c80bf1c02003c6f581011bc602d46fa8337066237c46f6838b031a032205fc4010202378c0078deb071202d46fa84dd0202378c0f880b3010a01643c5880d0f123f140078deb0c9209d2007c40102d604046f1800f065a0ccc1938ded1be237bc1c380c8801f068c70080850202378c0f880b3017e02d46fa8025050e003c6fc41a3817e009419a836f051905ae05a8ca2817f009405f833302d60dbc14241858202378c0f88085016603bc7ef879302d238920b5cdf904fe02fc20086410202378c0f88085016a37d402c80b3099e003c3c58e01101a21648278dfc829b182410d4147816a37d40808de3010a07c407780b30fc214946fd852b1bfa3f7c0b080590f06)) (q (ReplayFast.packedGroup 6 0x1dbc7768de9044a0a1406dc28f00e1035e401800d02a6147c06b8dfd0016001406180db0c820a2a06dc4db1006115206bc00d0a3e0014061800b001e436c1169175051a133c958400d801e00340c38de72066003c1c9815e816345d40ce400d816200346f740b18016003c0ac800501d60672006c00f02be10141c98df0800b002c6d1800f001a06246fa8df9039e001427384e91bfa38040f781f91bce378c05880d7030e37ec2f9946a81af073c0c48df5000a139c6fe81f903f6378a058c1cf031237d400284e71bfa07e46f1800b1b46003c0b0817f02b214d46fd4005839e002c6d180051bc607e40f58dfd1bce05340c48df50016368c06d8deb039e00146f181f71be201948948ded034e1dbc7e9862a800b02c46fc81a3031237d4032800d01b637ac189800b1b460a5c007815f02b20e0c0b081a70ede3f4c831826d04e637b400286411c3642340668df71be60cc406b8e00834f002c6d1800d01b637ac14b947900e103fe0d38dfa816303fc6f881cf034606246fa80650016368c00680db1bd60a5c0fd8de303f237f47ad80b083f737e40d181891bea036c6f5800d0016368c29a85371bf637f42f982cd103244aa07fc1cf031237d40fb81fb01fd073e11d8ded034606246fa8065001a036c6f583130016368c14b947900ae088c3c280891bee138406683311c02073c32084f4839f036c6f586b1039d08ee0d1800d01b637ac189800b1b4651e402b80870f0a088e0058da3001a036c6f582971bf21dcc0f48df3031237d423682cc83d300d42ac41df83d6379a0d1cdf90ece37f400680db1bd60c4ca3c800b1b460a5c0ef81a304ea37c40c48df500ca134c7ad8e008347068c0c48df50a6237e40058da3017606246fa800d01b637ac2668df70522386a0efc1891bea003c0f481df02b107a60c48df5001e409c0af81df8a6e068e3b38dfc830f061c0ac40b3919602ca0c4cdf9001a036c6f583130016368c14b9479099e232c90140db81b619ac00640db9bf2018c006833b0016368c6ff82af019a06242088df50f9638040ef84eb09ca0a346fe8df70706115c11d852b0db2135400180da831337fc0c484611be9062632084cb0016368c00686f328f21f2c70084eb09ca37f46fb8fef1fee203440c8779213a174c7f685f11bce058410d400d9bde00346ff4185864a23020b9cea51f720c2a06bce511026104c2ac86a10ede1fec2434067a06e379a02dc5f321761562006c00b1b460034320805b00ce003432286471c0237d4195906a801b003403080631bc637ac06b8907001a002c6d180d700c637ac14f88d300c2378c300895b02da1c7c45a8dfb27c603662be836300a9035e905800d8016368c158800d1c02002c6d180d9030a37ac32a832101ae41840668ded08020ca47318df10f763f4c3f888410ede01c40b081731bc607dc1c588a10595061606c800d20ae0456230864e81b720343bc855881b3002c6d180d900cf37ac033919f1bd2036c6fa84031bf1036e0058da3059237e206cc00d1c02002c6d1832101ae41840668ded08020ca47318df10f763f4c3f888410ede03646fa84dd240503660058da300e201b40b0803502e637cc236816e81af0c840058da3099610049018df509ce13846fc8dfd1bee1ba436983f503ea07ec1118de51be237b41e99189043e37a2006c00b1b460cac6fc80cd01b2132c27484e509d637d46fb8dfd1fde02244058ff71f8a003402d8e13006637a48cf8deb2326398c6f88ded079e462202dc00b1b460a7c1548deb233e37a2006cdf90016368c2728df709d237d47f7880d0ef2202c7e28ff7011213ac6fe84cb01b20cac368800d1bd6016c0d1806c80b7002c6d18003006637a47dc8383072a0452006c00b1b46464c357886f1be1002e02f80db1c02002c33b800d1bde0caca25805a8017035c6fa8dff0016379c0c48deb0c8e061406180c5019e03a467f8def1bf2113c18984cf052a36e46c3418581ae37d46ff81891bd6191c06d8e010016379c02f81e9030a37bc19583bf1bf203346fb84cf09d610546fe84511ea2174a0c2cdeb01ae37fc02f829904ce03340c28df884cf036c700800b08d6379a0f4cdff0dc2016c9338dee80b7036c700805b06560d820c4c0d71bea036c700805b1bfe002c6f3805f066a2d5c8d1938f0cde51d46f68de9031203346fc865f03d21b84379835c83d3002c6f380db1c0237e42758dfd01b2021c06b8df500ba016c7a78311012237ba0c4c08701ae37d402e8dff019e03a46f78df906220bb415184cf262d035e06d8e01213237bc06b8df90016432c6f340ffa21a378a06bc0db1c0213a402f80cd0016379c06d8e01066e37c484c80d681b7016c6ff805f001e036c32086450c8637ac6fa91a31bda37e406c84d30dd203fc6f48043044a00ac2078417083637cca288df681ff37fc06d86431bea19146f5864100b603fc061895f050d03fe6ff805b01b619043218df51bf21ba426980d90c8a37ac8d18ded063a002c6f3846f08e237cc6fd85f909e613bc40d84e10fa2415c6f782a305da0d2a06dcdf9031237ec06d8df51bfe1f2c6f786e901b2002c6f384731be6099c9118ff71bfa206473980fe831306240e780db1bea37fc37480d909ba01740058de72462206440e8ff708a2115420a851f0a4214946fb8dfd1bc60e7c2718f6d0f15) (q (ReplayFast.packedGroup 6 0xffc35b909a8023001c6f18005001a002c6d180031bce059c0678f66801b002c4334003800200140758def06260c546f58df10006000400280eb1bde0c546f883111bda0c5c70083131bd602f405c80071bc6002c6d1800d1bea00443b793150a3e0d242958dfb019237f2008c0050016368c0038de3019e051a006c001062a37c41888ded062e38041898deb07223cf2004c0ed0009000600080bb000e378c00280cf0016368c6fc90d3031a37d40058da309a2134c6fe8e010c9a037a000c00d002237ac000800387220a3c0058da31f7612aa000c0071bc6002c6d1816d000e378c00181df001a00446f58391000a45d400180710eee216c3e8876f0f82001c6f181f11bca00340088deb0002004c6f780cf018625646f680091bd21b5c3208dff0de605aa004c2212035000e00680111bd600040098def000e378c00280cf0016368c02b8fd9005a000c01a80331fbe37cc6f4838300d500060038de3000a033c061800b1b46021c04280b7000200246f68de500d20f4c3b7878f211e0512008c0071bc651bc0088de9043e016c3b78fd3071209b202dc0111bd2002c6d1803328de01b2008c00b1b46001c6f1816d00b637bca37800d000e378c00280c30016368c033801103e207e40f58de51bfa379c8ba80710ede1de47e9881d011237d410e8e01209e1d1c1c183ff20c61722044c005000e378c0f58de722ea07e46fe81f11bca51bc060800b1b46003c0448df308120d12044c051082e3e62038c005019e002c9b54011a8de00440024067800e378c00280cf0016368c0438085016e37b46f28f290f79016e0038de3000a033c0058da301d6379c0f58fc28027001c6f1800501d6379c0f58011819e002c6d180571f7900360038de3000a033c0058da31be207dc0088def01d6379c0b3800d1bd63c6c6e2400d800e378c0058da3000a00446f780eb1bce059c0068df1019e3ee46f4803300262234034800910ad004e0058da31f7237a40198005000e378c0758de702ce37e40fb80cf00ae0a3c7528ded205a1dcca184011801a002c6d1801105420a5c02d8de9044a37aa008c005019e002c6d18057000e378c6f881f700221e14800884f0ede004c6f5838b0275004e00680071bc637c40fb800b1b46015c00280cf0022213c3b780131be6019c01680331bd201ae1128005018603040058da3001e0a34320802b276a105c6fb8df5111e37fa033c0071bc637c40fb800b1b46015c00280cf00223fa2009c00b1b4600d40094011801a37c40038de3000a03040058da3001e021c0448001001237b46fb80111bd2089c4668df300b6004c3b7878f02da438a02dc0050186002c6d1828f052e0a146f54013800a033c0058da3001e07a4034917500cd00466f8800b1b46001c6f1816d0016368c00480071bc607dc00280cf070e01aa006cdf1001a37ac009805b1be6003c0438ded045602246fb8005018223346f480851bca00240008383000e378c0fb80cf0016368c0088def01da01ac0b780710ede1e3c1a0851f08da37d410a8dfd0c1202fa038c00b1b460a84036c005019e01b2035c1451f923bb2008c0071bc600140058da301d600446f3827f02ce064c15288a480b7004c00480010706001c6f181f7000a033c0058da300b637bc0758de702ce4684035405b802600240038de303ee001402d917528ed016e1c180071bc6002c6d1805b0f1e05b40a2405b8016368c3b782ab03d1004e6fc80071bc607dc0058da30706004c3c98dee802700140058da3000e378c1c180eb0022379c13f9432801b001c1348398800f00140058da3000e03ac6f3817b00e20034147836b016500360588deb0016368c14d80b11bd6003403881530706016c7e987ed000a001c0758de71bf2033c0058da300ae004c45290630ee637b405983bd01ae37c40f68d81063e4a341f98641109e380439a9393099a1a046fb40d7801a054c002800701d6379c1e9836503ba340c2b28a36816702c46f5805b1fa601c41c190631bda20f4002800701d6379c6fc800d0a3e033c0058da3231237a410f8ddd245e3f8405c83211be238047db87470e6a37f42fb85d0816301c4002800701d619b2038c071016237aa038c00f02ae001400380eb001a002c038805b100637e4006851f099e232c22a40b1801e055c00280070186002c6d18fb91bd200cc8f880050016368c00380110c8237e4075800d0a3e0a3c8328071833a14d46fa405b800a001c0758de7019e002c6d1800f0ede016c6f5822d00e2404481b80da80e3001400380eb1bce016c25c8dea80b71dbc0058da30536004e002800701d6379c067800b1b4605ec0384007801a001c6fa85371bfa14d46fd800b1b4637bc02d8deb059a20646fc84d10be644aa003cdef00b637ac189800b1b460a5c006851f000e1dbc4018fd3119609bc0098452800f002c6d18def00b637ac14b8005019e003c0038fdb02ad001e0058da31bde016c6f58297001a147c00280cf0706001c6fe853301fd001e189800b1b460a5c00284db016207bc6f391750ab204ec00390cd0f7d02c600280cf0165016e6f7800f00b606440ab405b9bde003400280cf018603040058da3001e054c06b8df50a6a14dc6fd822d23e237f4146913d051e119c700802b1bfe137c01686eb00b602c206bc00d02a605846f78005019e030c0058da301ae) (ReplayFast.packedGroup 6 0xfd6392875907e911562e290f688a722dc9f3444f8c3a189c3b04433a3ca2eca1fac3f5183510561ea8d5f16dd10062dd8ca687eb49b434a907b178d081e5ec8be909ee1c2c1ca8c010aa21c6c1dc8ce5136e081c2fe884910962084416921d0a5a107c2258962840f1c6c672840b072a300420383a717d22f6447a86e107ea03141038c1f0eaa445c37b43f58dc22fa45ec83951802081c1fa8c1e840f1c2c2a88fa1040e43dc44b84b327e50fd63aa871b070f23d467293430dfd02162dd8c1f0e0e0212165c47f211a11f2042c3951802021428f85e905960e1c2a1854b1f3a30721c3c085072a147c2f482cb070e2e841d383a5183a49ec4db4387810a0e546008c1f0a3e17a41c3873f113621341b58bb327ce29542d588970fc64f140cf8cd4870f114460f42cb8a3e307c1ca8c0118360e1c20a8c1d07ea0e9c5e38ba1080221fc79c836b0595105660f87290b0215d420a8bd8870f0e5460085430a8a0e1c5ec440188021c8220ac395180226dc10282cf0f660fb4082810b17662df452a4387a63610ec9364085886626dc5f48085082a307494c8433136e2fa40428415183a0e1c2a18395180215445ec844711ea441c22d9390888f04a421e8518870f10cc4db8be9070e111c59a869b1a9a113c6054451888649f2227c437228d111e5f48433136e0e1c60f83a71742054c2218fa11132220c9778c0b256a07ec609444387da0dac5d94433810a0ee40ec8c1c882b1d6487a408597d210546058f9f183a306c60f8395180210cc60980850d4a3cec2a8913b17b110ce23186530c9e0cd420444158d26306a1cac3951eaa30721cac71b072a3392209c42b0a290e561ca840b98361a5c34a926d08162cd2208cc9b0e41102e2018bc6881313ac36d4403849a4c22200c66320f6302a1fac69518350fce2b3853e872b0e542be89b71eaa0f4e1dc8c1c872b3d543ae83950c26221437b878d01d6307447a83b9136e0334274847d00fe33921cac3950eba23d41cfc6ff073e3d721e4c6610dfe0d6455d439f86b233921cac57b1f390e4e088850c872304440e24387875e49c21aed29706970e6c1d78c8286930d246ca86a91b350d2635186a51b250d1693992f0868336646d086a11b3d07b60f781ed11250cce874849901990c8e3638682864304041ba431f8d121a0c19886dc863b4cf437f4319834207fc1f488e71f490c5e0d083c28627048c0ce431187562a9a187c1531f66036c9c840ed87ce03b2176c5e32295081e27b85450e2217148048801059e227c87b889902c6081c41687990a5a207426784f085cb2dcc0ec8b70859f151447942cd8a8a49fa165cbe917660b261f69008855f1d543a488d104d90ab612f902504c50aae1b7836d19b50aa630e87150e090a9e24a92090a350a962ef86d10e91055629d853902aa460a151cfa10543225c14fc7e307850a66271903c852b01949d342919bb212b46eb42759c063a02139c01b004a04da138c0c3042509be15b828684db42143a642679e9611da11dc33307f508ae026804903c9088e10c80c307f5087e22d843d2721087609f85a080d301a431e407384fe4df40a9836b0a7614f47db84e708ce03349c8832900e6036c15d421584fe0dac9be86510d820ffa0fdc56b20e507de35b93fa83e33b1496641e9a6e2321a0efc5c12336162a0e7c689061613948fa41a780520b8417383312449068e3aa86b70e91064675386331d71063616c83db061506263ae8f3e830f1d741e4416fa77218ea0b5c75506a24faa0a6c6b52231051e35d90a48277110c85f40ff8d6a1bdc39684c881db0b1c1e040df87c6078206dc04d0086066206bd041099103561088618819303142ee87570ac647a430991270b62054c10940bf804e007409a40bd8216043452740bb817629cc0848bd08177042c0868a4c816f247405b85550aae33b205cca1113dd02de48e8d2d123a154c67a40b38b7a3502058cd210b8a351a044cd491a46358a043c087142e27d42a28a02810f021c94889ea810f15444f340859826197460d40718ede1992036cdb71b6501ae2b0851680d310cc223938880cf16a43a7405b886a147202bc2df19b500d63338af6805b07844ae807f0325004e16c868880231254344400f805610bc83a400d8b6a028422184c68017471c0b8817f1b5500264df83ef1229001e39693c8800b1b5436e84e50d11000e24786828003001c6f1802d108600b41c180111bd600340038de30016368c0018de702ce000400280cf0186003c0048fb91bd200cc40780691bda1dbc115878f00264454a2d40098016000c004402d802237ac0038de30016368c0018de702ce000400280cf001e00b46f78311062a37b46f88dff04563fb4009876f20763792016c0111bd600040038de3000a00d46f8802d1bda203c6f483911f7100b601a8df1002237ac00680071bc6002c6d180031bce059c00280cf001e08ac0098de5205e00b40198de905660bcc3ee4035800a37e40088deb001a001c6f1800b1b46000c6f38167000202f405c80cf064650bc70080690ede0a9c490401387a646344ab81b90b5651a2008c00d000e378c0058da30006379c0b380010172001406780c3001e0c4c190831f063237bc6fc8e011be237b41c48fe71f8a00446f283d3231a06e48c481bb0b5637a406a9469281a17dc17286411bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fba33ec67d17391aa62ea839e8cfb1cbc1d7872318e519de2bd872f0e620f6c1ef83e30a5219b40e2867d0d521a3433b85bb0baa15c444d884d07362ff45288bd527ce15443918c0e8cef1cc41ed83df0b3a19dc741851c8d530f7c1cd80848cfb15ec29f83e30e620f6c1ef85290cda07145b286771d0619ee1cd83a7176d19de389819f0e5e0fc480287eb113a46f22bdc3e30e620f6c1ef85290cda07142bd8e83068915ee2f18531249114fe39783df0a520bb63918664838b0714349868b05da14fc61e839b178514fe29f8495267249b229fc59b0b4243742dd819f0a7e2e746248a5f186215ec633453f8ae2225c3f1900507362eba176c5f724ba30420e2c53f0cee07146388c850d1a0bb463e46778bee33a20e2c1c50bee4c746ce41c585da45b45b28d1b1afa2a5c65b8c23033e080c088852f223e071229fc6770b7614fa33bc677112e1f8c33d867d092a49b41cd86a198e21a3463e467d98820e6c5e4467b8b42067c9e28bb5073630da33bc571188231c461b868d07da31f43a084950d3e1a0a337c66f143e1a34514466da15219b2339ca7f0d1a2a02337c6930d162872336c52907be1cc43978fab227210ac8db865f06da1992335c9e10d26278a332cae724e9197e2b0806b1bbe04a22fcd36d272114a63988529286e17e2324ca15040625e2313cf35051a0cd434245f98e5e173429486950c4e19241ef87310e5e17e42a18c2117b61544a0b8c028c9314a434a83af0bf24bbc8874647a0be191639786fe8bf31cbc2fc462b87562b7a313c62b075e189a315c52925de0f8c29486270c562bd451d863b0c720444118841f0a1a190e8d783788c570eac313c5290d2a0f7c39786270bf23082313c5290d2a1cbc1ef92ef128a17e631d82fd0dfd17de77292488ab30ee44dc45298ab20f7c2f3856b0a5117ce7198c0c8bcf1cbc2e645e5a33a30322e9c5d3156e0eb44c545d3876a0eac4d945338a66439c2ce45598ab20f7c39786990e46174c0a985268ba70f7c94f8e2e8ba32d3c5aa45598e5e0f7c34c86950ab2173e60683af075a363487a8a1e8ab315642f083df0baa178c8e2905f0d321a3c74185c91d061cbc29e86f907be0f6c0a38fb728564b9c94f839906da4f422e4cc91010916569478587a23e4f122bdd3c5022249443f445598e620f8c1ed853f8b3a14c6873853a8a531a64293d41514420eb4607451da5922eba284c5e522f113d61179013208a1942279c1b10b4106de08181b689df0fc47ca44df8e1a1c1c62d44dba6561c646434129823204a401544d98e223b2a26bc49121f5111e2bb844689ab133c853426f864e09ba269c5b326210f2e2d983ca89a3158488344cb80c6142225cc73526b10a963ab82a48967017c92344ab9f4247aa243c4d3256512162d493aa88d726049ba44518b5e41ba221c5a919c110ce3aa8e1488171a0c34484e924a90fd668592ba87a701347cc43c9864e41421cfc75d1d8d0e5686f90a2870f08144bb4215825601aa103caf10cce3422042c40b1836021410383d3136e1d541c383f5183a23d495f8c130cb219846058abb10a205441cf9140840f0fd460e82150b76081c67283d3136e02141c3840b18360fd460e88f5257e304c32c85771816457c08c8850842b0fd460e840b183602143aa838711ea478460987490792445a042c3f5183a0e546008c1f010a08542e2845117d108561fa8c1d070e1c7c60f8215072a30042fe83f5183a1c1c4238f39074e1cfc2218ba0870f0fd460e839518020e1c5f4854b08d6307c2e2843288d7102c60d875507ea30741c38be90e160e54600854b042a329c2dd874d07ea30741ca8c01070e2fa42a5870b0e42222c3fc840b18361d541f382150816306c37f833b08190e1e1fa840b183611ac60f94030eaa0e1a235c3f5183a1cd40428451874e2e841dc934488670fd460e8215072a30048ec8889109a17f210ac3f5183a12142358c1f0866085424384511125121e2358c1f07ea30742428433042a476444087e3010a0e54600820314aa17045fa85ab229216745d9819f278910ce2358c1f08660fd460e839518022fa42e28206842b0e546008205136e085460583f5183a1964609848708d7102c60d8755042a302c1ca8c010406295434c869b178e3d1c59a4433872a300410289b70406295410a8c0b227e496a10ac3951802080c52a8205136e08545ec82af8b6a04942bb915c842b08545f4840b18360e54600820314aa0fd460e84ff040e17142de8c1f17ea16ac79083e320f6353210ac40b183610cca018755090a0e546008205136e080c52a8f9317b2085441088f50ad60abc2f18bf520621bfc3c6841f20d211fa157c56b28061d549a9931f055d10ce24284ab182611ac43f8f39072a300410289b70406295410a87e307ea307460f80850ad64d4c5d0927d27c22fd42d5914908661672255c395180208144db840b18360fd460e92bf090f0214231856b0a7108562428395180208144db840b18360fd460e8881112e0e9c2358ba118264afc60f8ce5080e085471b4485872a30041018a55040a26dc1fa8c1d0a9615449858be888d711ac1fa8c1d074e2e841ca8c010406295410289b703fa23d43308abb00fe214408b814f032511ae2058c1b07ea30748ec91df183e4afc609440b87ea1b842058ce488af48a42cd43d387a6) (ReplayFast.packedGroup 6 0x3e6017854301f20c1c14b4441820a4f8a19ec1a119f604445fc429781f200bc2a183e307be0a5c18dc36f0b190a5e07c802f0a8611042ee85db04220a5c0a9853d03320cf418d444181f2054c01785430a750be65fc8fa514b10a8e345808481f300bc2a183df0e621cbc2b280f90c2217746b440f987be0f8c0e2802f05f2159407c83ed088217e433985bb0d520a8c038c1a100e1110617c83df07c60714017856501f2150c398872f0882156e2dd861088830fb4220855b0dd615543578a4a8ab72fe452c89bb03fe161a220c3af075a27d44bd8a0b034213e409ac8bb278903e62a1872f0ab646d4082813501f214ec2dd86db0d660ebc1d68a2d0d2a502c22089e48d670fb435989bb0dd725ac01b89ae8d67150c35986af83fe1abc2c3c1a10b0e3e9236dd1131ad11b6616986868b93009c00e813c85f300bc2a183e307be0f6c3978723095a054c17c85c90da7005c00f805f11b51726017854307b60f7c3978723095a132c1f182f902a60dbc29d853d0bba176c2c68297063606622c6c153032e2b04020813c89971cc43978a0485f3156c8da82f91bbe0bd2256d2430b910bd61b782f502690f26365868287172a2466d4315834213e445d83c2806f0684151402f805e159c01b8315067b054c032853c862b00bc39787310ace184430d90c30bb6084401b8315052e054c0cc853d0637116c7fa43158ace0c1e2ad82f91bbe0bd6268841727210a5e1ed936d07c60f7c14b8fcd1fae0dbca299245060d0a5e1f183df26fa0dbc2659453248a09c61e4830684d70444649422d9722296c0888c28806f00bc2b3872f038a0f8c1ef83db0e460fd401b822d03424aa211cc26b148908b633d81f397220ebc61c41bf8a5241b201bc72f005e159c1ed81bf038a0f8c0da8e9d006e0bf42c64037805e159c39783db037e07141f181b51d3a00dc74c82f50b1900de017856707b607141f181b50e5e06fc74e80371c1e0c042c64037805e159c39783db037e07141f181b51d3a0c6c1638e9707be1c8c549828f05d6022c01b830706aa0d74349868b047106fe7b4908681df0f6c1f181b507f63a6c2028e9c811f08f4125802a80b306fc047402f87c60f7c01791b50ab603f409a402f81de1cd43698563038a0f8c1ef87310e5e04e433985db00b2018429b822d1c9a186c02e83db07c606d4714806105d609c41098f5f21fe0ffc72a80cf01d636c48d28001099e38e401781f3062a12b440386db1ca508b61ed83e3036a0f7c09c8735052e09c487f822d07fe469214bc73101771cbc30d4071817627a408889ae80b30f6c1f180ef0e6a158c398872f00b23edc109861a80b30f6c0e283e30ce606d42ed83df027203bc36985630a3e1cc439782eb0c36084c06780e701c603ac8d2822d1c52388c71c8db1000201640178e3507160a5c434878f00e108b61f6810d8db204344d340599c52388c71c8e551b6200040f98059062a00bc2568e530db648b4403886b1cb6133c3bf8e4d1fca08b420d833c8db7129c25a91f31c8d12b625686da8db304240858ba881df158c398872f0c22158c398872f0c3607141ed85dd07c603bc3698563042603ac36c83ad13b91b6e26688068db3177413883ff036a1b6474e81a123b51b668ed81a10b1b101474d40ef8da6158c0e2851f07c60f7c1ed86730b7617742ed81b517f626f45dc88fd11f607fc7c681a117be3a4c2ad91b504e2084c09a810519ba41441ff8ea3019e03bc18c8fa51cc23a6c74e87a3062a0fac7c387e1099a1632339c5630ce51b4e2b183e307be1cbc359c7230d511ac60fe93d88d5f0ee45fc46ad877226aa33bc1a10786162c6b483e70b761d32339c7310e5e18422fcc5f92802042c0848bdc8bf327d44bd8111137517265db83ad13b514fe9898c048a530fb41f48a64838b1cbc2e681c486071a4c5e441c586060f6c1f181c5095614a41ef853f236e15ac0a9853d08b617222e7c36f19b517260a985f901b618ea29fc5c90a7e17842ea83db07c612ac39785cf0ad6471498f45cf860614a41ef91b68b930c0c29483df0b910c0e39783db07be0f8c33985cf0e621cbc21b9309060613222e7c6770b9d19ce29f85e10e5e19cc29f85e107b60f8c255872f0dfe40a418084951cd51aae1d792e48ce71bfc905905e8b9f15a493685cf0d1a49aa1c3c217027219cc1c3868d0d5626cc9518974870f04e4042838713e238c2355c13923c608147184673842e1aac05e8e3103fe19ca355ca0f0d1a284a354d1f90d520ee452c46a9875a47e233eca19162919de7728b648cdb19b434985d28cdb19b44c683ad157919b61d583b51371191e1d792808bef2ff41018a508b9317243498bc9075e339a2e4ccd90af70ebc5e145698d261a2c2e4453f87c60f6c3988ee50b3912ae39885f688a7114c2b842eda5de19ba0e2c3df05da07142b48b2c85db15ac0e2410d85da299c086896e85db044408489d6838b1cbc1ef8529038a0bb4391840315250716336852907c60f7c1ed8731038a14fc2bd86770d5219f4346864718d2511c6178495229612ac5b2464787b60f7c1f1866d0af619dc3988529038a14fc33e868d067e1aac47186468d571aac5308a5b092a452c5b283ed095741c42dd819f278a3a0c3f5889d09551aae3558e831a1d1aae1d786ab1d0630e2355c3af02221cbc2ca819f16ca)) (q (ReplayFast.packedGroup 6 0xf7c01785bb0e5e007c0e28bf9180a170461283e30e9200dc35b80850d1a1a3c6079429179500de1ef802f0b761cbc00f81c517f230142e08c250e9a0f9c1f18a59040600dc3fb840d18420d1c34992ef181d00de1ef83db176e0f8c52c81a1053d005e00f802f038a0f7c39785e7002e30145fc806b0b76170461291e1006e1d22035c3df003e179c1ed8017176e03e40e2802f07c604240358d0325de50aca048c0e80d72fe40d08c05040601ac18a8bdc80d723e4398806b01e204145d288eb05f104265db872f07ce0fb46128fb10e9600de61086c70545005e00f85e707b6005c9bf83db0bce007c00b891302120f7c07884ac802f042400f81c50bce005c49d83ad226a03c4505401781f200bc00f85e7006e042408683df034251142ca839b0f461f341e183ad07ce005c549834525de3ec463980ed8d260d7200bc5e7005e0f8c1ef873106da03b400b807081db0f7c6b48d0301da3ec4176410d91660e6c63580f12625042601b802f003e07142f380f907be0f6c084810d0396251a086c10d07b60f7c0e2802f003e03e42f38037021207cc0e5913483e70684a2287a70f461f644118f870f9a0de41e183c707ce0384687944126e5038627c8d31220a142c2df8679095e18d401e80e0821b0f6c1ef81c5005e007c07c85e7006e04241cd81cb18710426256872f075a282c50b89f50342511427c85950f463e1c3e68676806f00bc00f83e3038a179c07c83df07b61cc408281110212087c101810d03e617e419e801f0bce0f7c398872f006e4dcc0a992ef04fe0e6468683e707861f8c3fb86930d1a103468c8d15067646e210fcd0500d6285a07cc72f0e4a0f7c1f180f90d52072e0a981fa81e31cc407840f987be03e4596813d8e5e1c9207cc3df07c6007c07c856d14b103e61f1801f229a1cbc87a401f875e007a077c55d1bbe03e205fc56b063501c6035856109a204a420b8514803f0ee4077802f038a0f7c1f1871b00e20f6c398801f134e2cb44d789b11152068494787a71046077c4d5813d017e013c89c413d8e624c0a05fc0bf2721007e01783df07c6072c00bc017003e017c0308f570326066c2b0813c839703bc01781c507be0f8c03883db0e62072c5d68bab074e2e4407c8ba90aa23e3c41088490459072e077802f038a0f7c38d80710e620e9c0e58b9b1732080c7d287a71046077c68790a9286e2e4c34c8b9c83bf15447c741cb876e03bc01781c507be0f8c38d80710e6203e410f82f503be1e944108fa503962fc45e8808b25c2107c25b84c9177d077e1ef83e30e6203e42e481df044610fc9c84223838a0f7c9878aaf04d62aca0efc73107be0f8c07c80ef005e0714397822304d62abc66781de844721245f88223045b08b49f342f58ad607f41018ac100fe2ad2135c4f901de06840388fa50f463e1c116858a843f054c2b58615032d077e5ea810f8d262f6a07cc06b2272111c17a40ef805e0f7c1f1871b0e62293c45e80ef0aae15444b58a4b22720e9c11c821f09a103be1ef83e325ba0f8c1ef92a707be0f8c38d86a901de07141f183df149a00bc52780710e6203e45258f8f1042212411685fc81f322f4078c4d1043e44e2077c3df07c600bc52781fd040a25ac05ec15318f501c638d802f07c60f7c08283af021a03bc05e80710d520edc9f18a32817b041438d8179017a154413589aa80e303bc01783df075e1c6c082807102ea080c05ec0f1136101c6077810d038a0f7c1f183af01f204141db80bd00e2068408740bd876e0ee407781c507be0ebc08280bd135e043e9f18ab2817b0edc1dc80ef021a0ebc08283df017a26ac9f18aae81e34f8c55a40bd81de0c1c08784f90ce60edc1dc80ef021a0f7c017871b075e0e9c0e283e307b61cbc10b80bd1a0619ec0ef85bb0b7e3afc3a681b51d2603c43b7806f1b7a11cca1586391372198c8f140f18a3e200c3c780f11cba14d41cb8e91209a3a2a339c02f038a0f8c1ed8673042e06d474a467b9a624b649f3467381de0c1e01781c507c604141ed8153036a0c1c30ac21901ce3fe2183c56b1d2502f65e980bd1361088e5f8855117a103be086802f038a0f7c1f183af0e3603e41d3810517362e545cc8a4511c61544101810b09f206844d281df174e15ac01781c507c60f7c1ed872f1526455c111874b0e9a08648bd80c301dd09ae9f1885e845b16ec8a1410d8e62041498140ed8e5e1b1c3a580ed0d0903e6398810501f201ac1ed83df248503e61ef83db075e0f8c523810d074e08b408293e3155500de596806b1a1d00be0e283e307be00bc2b2803704d603e41d383068ab7139424e4307820a46d41f4872f0e62150c1cd8bf914b22f742ad831481f300dc135872f0e620f6c017854301f219cc2b281c507c60f7c183839b184a2fe452c81a1200a1fa43f587a9113a0be43588570860f0e9c01b426b806e0f6c2b283df0cf507ce5db826b14d100de1ef80f907b60f8c0e2802f0aca07cc3978673068a0fb430a85bb006e0ebc5318c6303420c1c9e240379732291401b8ba48c2b0fb439787310a8619cc1fe861503fa1abc08291b50d6608e40888d0e8d672e645228ba5034206d474746af87ea161c11c46738bba09b22c6c83b0fd64f12183c7e90fd620e444e8cb30b150a5e1f4831481f300bc2a180f907b61cc439786110c36430c397936d0639) (q (ReplayFast.packedGroup 6 0xd8c47c46b191be094434d89508d5f00c41c688b9075e0d8c454450b80ca017c3fb8821127a142a33cc06300c20f9c1cc890d07d20d94489439580c2017c1ca819a8cef1d743a74601826241d21cac20d0da50e361c683a7077222b21c6c90d074a22e2018c6011ede3d547cf88b3071a23bc01883a5127d00c67cf80310182018402f8581275e0e52018cf551f3e00c2312c5ad0c210a7e14f8ede889f18942274673896e39e2315c3d9031118562d6943a8bff0b641eb836b0e661d1488c45f58e161c3448045e78b7e405a2e7c6532016193a2dfc6830d120cc47c84595865e4b6a21dc43b0aea1c8c39685148b17089431d42ed8b6e1322046cbbb05da2fc2000c08d000107760ee859103710e4e1c981110c85149634985248adb06848be45258d32339a291c45d08e9137e1d38a9c884f1e443ff8426816f1c2c26f4087816e021a25bc4b70a56148c77d44b79dfa149478644b18d163622257c4af074e0e8c57d44af95920edc62c42b5856a12bc2589034895f12bc15a82250086017c76684b70c9e11749c444b7896e12bc3268474896f089415a84af1d9a11c41b184b68aaf1d5c48540df841a16c406f45558aaa31cc1db8ace8aab0e9c2a7c3a3162914a664183e9196909d670182751c0a12d474245218a8e154457b44b7896e0a1228ecc8309ab0e8c58f438f8fbe0e3a25bc3350c9d12be2578335096e1bc2257c2b50086089402f84af08de0ad43279034897f106421b8685093d12de15a8043044a017c257c4af279d12c6021822500be173c9e744af885a4e421e4c3c9063d11063ab861087d712fc82e43c78026139488c4397875e15621c8ca2d075a30821a4ccf31af634fc2a28d18868f3cd415d434184ee0aea19ec2d70d090c6e79a8684860f05b40b28dae82ef38840bb8db485f30f6c16c830885eb0f7c12483808383101c1f38405038238aa049c4d50efa024a0dfc1bf0a5229aa176cc070b962f8a153c5f51ad90a7e1c48e7c84e3017c0209216808b0114224426b970a1a4c5c6422d845a09ac4e98547138909ae2a4855518b108b64e18c450a9e3132111cd991b42195c6c8421f83ba47f47e04201959a2b5c2a88ac683e70d241a041c78eba16bc37f84c501ca052a0e2c7551c4d06d629085231ced052e262903f098103c60788cd90d3a2e12078c69b0d322d8a070cb8b25a1033e34d86990eb5016e1f183df0e5e296406783e3152a0f8c02d83df07c629640708a7108063dc2070c3e301e20f8c1ef80e114b10436398872f0afa4cec18e861081e31a5454a40ef89ca47ca035c435054d016e3498a8c805f15dc02d401f8aee3eba00bc5e707c6007c01780ef152a1a4c34a8a8d14e2005c21b806a802f179c017801f07c603bc54a8693151a005c1268f7081df179c1f1801f005e005c070c72f019f333c7b8406b8d2618f4546402f805e007c1f181c50bce005c1ef83db0e621cbc0358ca51a9606841d68947142e03bc6828d130222033c3f287e910461ea441c850b225a441420f84b1011612042638cd0819f06841e193c507ce101c6bf874d1f4a16ec7cb87a280d7007c0e285e7002e01ac72b81c50bce007c03580cf25de3542067c01f038a179c035872f199e1a4c6b0406b80d6068406785e7003e0f7c1ed80e1191a1a64977851c81c3179c00f83db0e5e333c2018cb50d2632aa067c06b0342005c00f85e707b618aa035c01700d60444101801f038a179c1ed87310e5e0e443d387a30fb2208c7c387cd019e0f9c1d680f11cae34c469385bb01c21d3447b40e186f203841e340f18e620f6c0e2801f002e179c101806b02220e443d388230f463e1c3e6839b019e03c40f4810d1f1e34c469385430b764d4c518410d993a16546b240f18e5e1cc41ed83df07c6071400f80170bce080c035811107221e9c41187a31f0e1f343ec839b019e0f9c27f874b0e9a16ec2758d31127632745058c6306f20f1c9be8231058e09ec05f80cd01c609c2067c3c3193a13e4882850b0902107c25784c1191901ae101801f038a179c00b83df07b601ac0788cfb192606841d689f51a1e033c1e187e90f521104a2241098e1e170439f40cf87b60f8c0e2801f0bce27d40da81530706324c493828f0a3e1cbc1f3840507d64e749be8d1d04f61d2c3a684eb019a033c1a980791d1a397c6df80e3029638243ca91ac81e301ac00f85e7002e1cc4078943721520e6c07cd3fd18e503c639883df07c603bc00b801f0bce50dca1583ad281501ae1f185e707be1cc40358d0301de2a4a035c01f0bce0f7c9b94037840200da00bc5e7002d00de2a98f8c802f00bc0e283df07c6007c1ed873114b230145fc8bb70406068401b806b002e007c1ef8c170e5e071401783e307b62edc52c8c0504062fe40d080370e6203c461080f9010a23e444b8d07184a500c08483e70e96445c3478bcb013a035a084c01f07be1cc41ed83e3038a00bc01b80f11842005c60b872f176e2964602820317f2068407c8085112e341c61294030fee23e4206833b0d1e2f2c06b809d12e5035e39880d681f303e414f87f7112e103419d86fd0d3e1adc6ab8c2481f30f9c1f681f7184903c65db8a5917f20684602820301e221242ff84ed179642a45ee84f9038e1a4c0459131181d03c65db8a5917f20684602820300d71e9441a82f91a6204149818bdc806f) (ReplayFast.packedGroup 6 0x3e9c1dc8363010a1a344d94559a5f20ebc039827f1f4e0dbc03f8e1105820d543c8934a801f049400743bb8ac6054c37590bd0bba3fc489380d50f6d04be2ae807f09a23e4ca1284471582117c22d802b05221e0c13b82c280e701cc09783af06c64d8a152ce1b08f104be0398663025e0ebc1b18558825f1fdc13f92f900fe0dbc1608791011e01cc33183af01931a6c59b40738e3601cc09782a50776196c064871d0dd7158c0a9807f15820844375827b07320dac7e682c28dd7158c066851388be392a064c563217a17747f883b90c26032450f82110f6d0f4e2b1807f041a2b021ddc2a5025e072c50f86ef07750a9632e87f3025e072c33486ef0dd504be09787f0823f047c015412f901e1ffc1e98073025e0a943ab86691012144c30d85af0d2a2b9230dc57d0eae1f02289c57d04fe4be403f836f1c220b040478f530f2206748a2861b0a26491240ac5a50c350f4e1e987f6902710ac09443d380e60f4c3ff92f904fe01fc1b78e110582023c409835f264a03521e9c80900e61ffc97c827f0afa01fc70882c107a60dbc3c8808f248a06747a98813865619421e9d1cb02320f4a404c8090fe2203e32e87f290131fdc1b1941500e6083497c857d00fe0674403c1210f2501ce3f7836300e51c761dc8a1e87770eec589407380e6200a375c3b9131501ce1b1871b10120dac32e871d0fc2505413f92f900fe0b0403986eb06de023c08e4073a82a01fc708827f100e4c8c0398fcd0732050477183af07da2f944008bd4901b0ebc5f2480b875e294238ec36b0e3920261d7893080e715ac039471d86c61c744024807875e2eba402c3af24d9200e1d78c0c8e3b1c743fbc71b075e0d8c498471d8fde1fc43fb871c8fff0d8ca0a471d86c6197438e871f0fc21bbc1d785f7175e30445f283ed0ff7171446346ef84fe3572273c4e701991b8e37786e3115d1fde32e86eb0fe70ebc1b18c0880d716cc035464389ee044432185068fe30ebc1b18c0c8cf7068433d47ef86c64bb23f6c08f05791fa68b38f4124b11f861d78c0885430fc49f081a105411f7e2ea853a8fbb1d742d7861a8fa7126c34147d187c602942db81e28f9f06f48024531a782175429841e58b6e07923e6c5b1041a07847e081968f971b2436580cc89c31b248fb84e10d051f1e1f0910a8f871f0c0fb47c58b7a13ec7c047c39de2170a3e0ca050199155e1a68353019912a61ef899b04aa134c3ca429181860862109c0c5042509d613a816d052236a425484b51b4d04be1fc8556801f04bc00747bf87c602949c146ed87c61bb23dec5b50ae64d42018c03124ad01c6018807087a700c41e9408f8062023a094c03102510436018810c881700c4205438b80620e2a187c031061d0cce0188332863b00c418e4415806210523ddc0312685015e0188056855700c4155415580620552034c03100d101ce0188072828f00c40a347b9806223323dbc0312095003e018800e8f5300c44b947a78062508a3d1c031222d1e8601888508f3f00c4900479d806243a23cdc03127691e6601893d28f2f00c49c5479580624e223c9c03127211e4601892fa8f1700c45b74789806247323c2c03120c11e0e01890508f0300c4932477f8062417a3bec03121fd1de601891328eef00c47ae42478062091a066c031019900ae018802a8eeb1adc88c43f78062500c2ee856707ee033410886128ee7187443b47698d6e1d8a3b3c3e10e651d8686a859e8eb7048c49c467b8b7a19ea3a6c36703ee3ddc2e14747890241c23a0c7551e8d1c0e1749045065e1d2a0f2c3e3014a401c0f28481123d1bc60d0943d22a20f0a376c0a506151bae13f91668db71adc86246d380623dd4222843116dd17fe1ed85fe8d670f7490746b18062240c01546af875e021233cc6c7223117d62d487328a17152c65344b7885e3eb21cac031025a4e521c6c031014a0c2c02f834f06ae16dc0f280cd2702123c271848d071a2ddc9bb438d804a0b540dc434381d60c941b0433b82020562148c2911b49068e6dd817b1cd903660b681691b95031e2d693f4818316948ad40658b4e146a031c4b71cf5017e1f1805e80c31c0c31b405f814a0c3202ac3ef059d00c61c68031074e0edc1d7805511c6233c02f88bf26f6509c12888d90d36241202fc05500620e9c1c683af11c6036447f83b7119e031c060806300c2017c0dd8065121e486c2a1857d0ad622cc7ab89010bea064c27b81050a0e2094410888910921c849f385bb05820b0c1288249120a0d7c34686592426068c4aa40d98aee04ac658406580620e9c02a88ff243606ec02a8031074e0e34030805f0afa15ac4598f571202080c0c981050f6501561c686b101b2486a018c38d00621abc4b280650d6201542be83951f5e1a5448c406580620e34032805f06860cec7d18934868700c4369433b80621abc4b2838d0a16150c2bb857d124e22cc27b833b0d660bd434b88de8677018c02f833b06860aec12488de8a1700c43578965071a018c030805f1962066c082812b03fa249c27b86790a164fb420688df0676092415d46af80621b6c35789348db70e34358c56b24351abe1c6851f0d5e00c435886d391ae0e8c1b1890c8d63018c02f8ebd0d620b02359c031071a19e408281230a0e372441387f908191abe032805f00aa15f423e438d80620e3435783b9075a)))) (q (q (ReplayFast.packedGroup 6 0x4bbc46f417380a6204c4328173234e345a0b9c0531026199c43287f301961afc32d86fb226e0a14a2b817290cb204c333835525de219437d807f0d7e3af446f42bf86aa0f7c15f8cae8ccf204c33392ef1026199c1aa86fb10de32bc1b38365208921be459886e90cb219447342bf9e6a092415f4865902623d4432886e91eb0d94437489580a62252479c05325c61a6457348b38cce01fc40980531d7a22569a392e28ccf204c33391a710b5199e33392bf0fe5199e02987c11026199c3bf88848ccf23cc42d820786ca00d644a803500a61c6c2aa8667074e2b3201ac8b3006a014c38d8555095e402444b862f0d1a208490e820691e7216c12d80530fe6118c2e748ef967a30ca145c28b058522461b28d168f83096c68b47b78bba500c7f88563217a1f043db4809a6622022386c7090e191fce0298890816302c42e08d28817302e432c87f291d715ac9b348e780a60e9c1dc89cc91c74e4c94d48df80a6237a395d0a90b6610d4395907c91231c6c44848dfa5c6196446dc3a7075e2e7a448c55500a61964333889091b3270434e89948fe7371c3f948d78c02234e21e842b0f2923461d389d4919f04b41278794919b4cfc281445788ae1952465c42310ed23060298980862701fc18948bf86d24d92096c3e1070204b43ca481d8852117423c4813917e18e421f881d102522fe02988bd874e22ee45d8b470d1a2d2245dc6910d3631ba45cc5d10d36281a45ac12b1ce122ce02985d1116a199c45983e915b122d60298ac30cce174244ac053074e2252459cae10cce32b2457d169148122b61c083670b9e117408f48a9803a029a409d34d20f6204a452c0db04c922861d78b24912b2b643338c748e1b1c2c3868c5491230e9c568428385060c12447c21d22dd22361d391e690fb09449bd487b8ac216cc25b865e90e3354c2de8d3490df014c67c486d874e2172435c1b90bb209b2434c3a71881219e1b2886589ea32ba42ec3b91395216e0298d1688d31afc234865488cf173c2338794857f474415f4431886218e242cc35300f20b1242bc6cd09390a1e8d182868c37027426241e78f3e079a220c61b0bbe1102428c75528061fba1f9c15307e51c7603f871c90971a745e442538482094c01548458e62146a38ec57708fd0a1e143832706091486290871c8c2f084c30b46ad875e1ab2421c5db205121061f093848ffb158c3fe483d828e1a12417c3991047468c9c78684864b031416542e385c60c94492425b8c76096c31c881d885a1e5240ac6b923e5204e1d78d4c8fff20c437b4783856a194a2acc0fd0331014e155805288873964011428391d20c22097c5c527cd033e22185ec80e7031410c405380e6014c141812f0ab2203c06787fe8ab30ee4097807305062db406783bb0ac61e0c73440cf80e604bc1418b6d00a6033c2ac880f8eba15f47259145289a4232067c28300e604bc5b685630f06033a3f8c3af17891cae70d872a825f01cc09782830fbb1d543ee47ef8f761bfa3eed0c50dfe1b0c3dd45598cb21f72097c559025e1fba230c57722de204c98d412f8ab2205409785590ffd04be1b584610fe21c242ac812f103a1c7c09283630506203c2e283af175e15dc03f83ed033a07f4463481d8e3e04bc3f887090ab2203c2e283af06c617dc5d783ed118d203e1d7836317c904be230812f050511862ac87ef0ab21ffc1b5855908c24c844078815875e0d8c608480f8ab211841d7880f06c62f52407c2830fe21c242ac8363175e2f941f6807f0fef171427b882f113e231c08281411c3d1fce507855113d911862ac87ff050601cc03f934f08c11fc62ac80530fe508d61d782348ab3156432c8053075e0d8c11a47dd87721a6c4cf455986d61562330c3af17cd15662ac86608d830ebc60c46618cb2014c1d783631831156638f83af050601cc03f934f08c21964029855906c62ffc5d88be70592225c41086611dc62f5a330c62f2439156632c80530ab20d8c5ff45598e0e1964029836317622f9c52983ed0b8a080c463446180fe054c097856b27c62b041b1836f0a7a117c8a2879f289d0ece2d28732854f1dfc37f428380a60d8c14187e10cc2407a141c6590cce2ae2140c2a71a8908762d3821c811b27e41d9808c822b1ad437b405386c6014a06ac07b0199014e03980d50fba014c35f86c10aee033403d847d08ba111c3c940538fba01cc2ac80d50ca21bec32782810506117423081290efe4164834879304be10f402940d581aa01cc3fb81cb101e0a0c08a86bd10290456039880f050603543fb92bf039604543f848158d7e1fc2407c0d500e61fdc0e5865b102a1af4407481581aa2054039865b0fee072c37d8329257e1fc240ac0730cb603543fb81cb1f621944407c6c10fe317b42f780cd0eba15f4108881481ab0d8c03985590fee072c40791e10fe21c6c06a8ab5151e2ac4355881d10be171435a864f089618bc7be481d8ab21c6c40dc68d19c9205e9f98896901f00d406ac75d01aa1afc37b4035806a1c74333880999de33f238ecaed0a962bba01ad3310a8e154401a40d58eba035438e86f687f30fe406647f786c61f723f8c7070e1634d43338afc823f04cc08f47dd8ab250d23e0c75d24761bfa3c1c75d073e0c743ee46f98e5a1be238ec6c101991bae7d3934a8cb71afc23086548ab315641d7807304fe) (ReplayFast.packedGroup 6 0x16269068257055f240c1c041978ace054c3ef4195a19e45620b9c43522a902ee31f80bb074e05cc0ca40bb82e60e9c31f80bb00c21afc1db8ad31176247435040bb874e05cc05d81970c7e0edc46d8ad2832f0e9c45d83a702e631a435f8061017618fc4a28c4b0aa200d41db8ad305ea219c1b2812718ee1e5438491df22fe135c43f876509f2317a05dc3a702e602ec31f8195876e24bc56940bb82e60e9c4604061874e05cc35f87a5074e02ec03086bf0c7e1d6c45d40bb82e60e9c35f80bb00c218fc1578194817705cc1d380610b12320435f803518ae065c625892b020a02ea030c3a702e61afc03087a5a54a0edc43e8ad280c30e9c0b9806127ee31f2157d427076e2b4a030c173074e1f0461f907b02e60e9c3e08c3f18d21afc1578f931896154401a8c6f0c7e048c48a8c8123b2220442987a5014a49841c68a77083e08c403047c1874e05cc35f869918de18fc43e87c08c7f05cc95242af82e60e9c62b83a702e61afc31f8c4b055e44fc460cc6f0d3230fa31fc70b074e05cc01a8c690a961c844408821243a107c31f92610f4b2d2434d907b18dd18fe1d3817318d2152c38580350e422204410921d083e30fc34c8c6f0c7e1abc1d38173187e1a6463782570d3a2d220b9c7a502e60e9c4a387a5234e05ca1abc35701524dda3d2c71b0f4a1afc0b9893114dd065e7c9819682e71e941d38173118222ec49a86a082e725544a583a7006a1c6c4a6868d18a61554624817310ce1c8463688810c4624624a5c7a50d7e20ac4aa4925876e2b323d2c951124a1e9449d83a7128f0edc348892f15391e961d388bb074e1e943468c668f4b1afc1d38951124a251c38d868d0aaa252c17a942706ca2204082812714be30c43d294450f2a135c62e4947924a251c4a84925874e1c6c4aa8691124a22824aac68d25c525464608a6f074e0edc347892f15892536385871b095e219c38648c1874e23024a5c3a7006a1c6c2aa894b10ce477c636494ba5563122460c68d1181251e35f8945825600ba254c12b095124fe2d293f4927b13dc53b493b84ae347c5418794926b005c0c442158b660852498c65b1525249e1059468924b4bbc54941958ace08342d8812307c243bc0f0803f032a24941b28fc0924b159c2ea935687ef1d742ee83f704d9248612b937a8eb708343ad491f834214ba219c433179e152c5e9491d87be0bd41b2824906aa0624093830d06ae02a248cc4f710e511de70d84768f7b01fc75e45998b323fca0cbc9190e5e1ef205dc5b1041a15f40cb895d0176078248cc5b1041a04942b98cbc80d3095c03446778b4a19da485cb110d262c6a35fc6bf13010d0e02f83430dd922f67b080228f0f49843cd938086af030c1ab92db06091afe1d393f9074e1afc67c890b11b622f435fccf9234e1e1c67c88670d7d06967c781a4922b1d547a149138eaa1d3a487c55d121b22fc22d879492171a443478b3e91b709449844595864e0a321c6c3e30719136e38584da882b0f3c2ca41cf839e1a121e6c3cd082907d62d99420834b07d40d242938526376a16ec8db05b9241e3cc812c8d4709e416046a18d421a4c35149059aaa25d41028a7e9207013c85648f78d262232419c1311065219e47b836310ce4bbc3c3c7870d261a2c941490184fa0d3415d48ff813a48aa47dc24907be0bd41b388fd215a028c18688fb061523f6376805f11f70d3417448f9809e112247bc92f06c622f2334c66922a923d61dc89c091e710a421c879491bf233c21786008f23047c3c8838091670d9c08f813b0f2922b61d3822c8917122c5f746698856047c8b944138812140a01ac035115a19a420988b291831a3c61e48b3874e22b402986630d471a2c63744a18d461362189c57d041a0c4a209d07b0c76104c12684a0915b00d402983a70d4200d4029871b115a0d72289c56b0a2522c639783048cb715f432d48ad80a600d44978f2c912b363c32c8d9690cb4dbc06642ff85fe253242dc3690f11204ea098a1e8b17117423d4285866a162c1424787874e1a8232dc437228910ce2a8854717c5104e34588b0857f42f48978ff082e731242a38c52806b00d421988d700a6104c01a865b102610cc1ef875521620afc0b9465b80a6204c01a8413086605cc1aa8caf057e41f437d8ca90f0d10ce42d88130cb6104e4098035082610cc1ef886504aa23043ca842b1251219602988ac89eb47c4328443390b6104e4098413195e13d41b28413882600d40298faf0aee33e2209c4331025081e2bb85170aee104c0944035806a225410381731025119e32c88ee806b204c103803508ce219444ac81308ce081c437c355049232bc80982bc90cb219412a80530b9f1e5422e85ce90cb204c1f1805306ce173c9bb845d013e1e52233c365040f216c40992ef112900d64098035018a0d5c15386450df61cb41038097013a0c3418484c9044e4114214878a840f00d406280c310260a9c3aa83570df61b7c029864510ca21bc4598467006a204c1ab8885018a0a9c3aa886510de469c10348b384aa0254186486f90b6219601a80c50186204c153875506ae1bec36f843390ce10ca333c47d08fe1174224443390264bbc479403590262194437803502e7469c3f940359026199c432886f234e0f7c0b9843303120d949ee803490df219442d46bf86aa32bc12488f08cb7)) (q (ReplayFast.packedGroup 6 0x158c43682af28c21d6a06cc515017206dc4338251036e02e428a886707fa04040ae80d901764eb446880bb0eba150c5c588af076607fc46040d9836e02e428a8867020205743ae83fd22b6045437f92fd05721ae4165860d08d2119c06c4101836e02e428a8867049e0ff42b1810110da02ec9d688d182fe0ae4442486d8ac6093c11f875d133e1bfc0c48449057211fa433c367055e1d6c03b8479058244f497e46f3a8160e9c4ee45158a2a1bcc12782510d41197605d86d503e63c440b88e7e8447197411148139456276c51689a3128628c2379c1b7055e3d243ad8381008e02e4229cf5905010c9e7a982c4817302e4193824f04a209240ec84530d4326dc140465790ce075c76081691d0d144610b8a0c88a70924128811c8633268c34d8a20856b234451840b986ca02e20dfc8e71f6902e61938249049e02e487083188307060c4e98a3112f6114c50b418391ce144205cc2b5064e09241fe818304a206dc10b850f08d201f415c89e312ca06fc506883f01721a4437d81471b1506fe1fe8217036e0c9c124850f049e11a44f1876b0b0611c423981be88d3278c4df42b583060c9c124823f056a27049e692d705c10ad619383fd049e085c0db82b502021a8403680870572283215ac327030606dc2c1865700fa0ad423493db0199195e231832704920ff40c1824f042e0dfc4a0864f0f2a43f435a881d017641549d681c083070d940c1426b9a3235ec69f889f1b41060e193825103062654135841392ea104c51386571459104e33188128633270410b837f136e0c62135c1b7064e09440c1899500120ff43af821704d61a8404389731d623c3c2fa86490cc627a2135c1b7064e060c2c18463049e092410b836906fe194c327827d082626dc0d8831883070c9c1248251036e253415c83fd042e060c287896504d6241443686f31b1909ae1dc869b04d515061d28c82837f0da41bf87950a8210747bc81c083071dac1fe821721fa060c0df4101820224340ad494d864e085c1bf894106d2055a3c2c94d04d506fe0df81c19c1625da0dfc217038206fa193c1b707020d9c157875b008e01dc19382c505820d341a9828d139a13843c2830a93d7275c2e8488d8cc62232498c6950d263362193c0771e920d941fe8217058a0b04193828d0cd22d64498806d0e5200240438ecf1de63ac47878633120924c603b82c505820c9c7a485830e4a0764396835f012e0a02334c46308f1144644988d08a1f0ee49d641b78a1e08fc334850f036e24c2233c5d108ce4eb20dbc3650a22143c12489eb036e11c4239851b0e5a446a0dbc55d06d2056c2ba82171282234c85f8065036e0c624f5c37f0a1d24c61bf858b91a6146228ac0bb04651446469850f04920dfc12890bf05010c661fe80090631143e1b3850f1f5e1444950866911a6143c288913b070204cc4868b590a2a3ebc1b39295023e0d34834893108b2251c20e4515842e3ebc036866a8a23143c89d83810a22162c03e88d31f5e1454396901713cf051c37b458b86ce0b04162835111a6047c2c5828c8a233ebc140450f86ce0d941c0856f0aea14442878f4913ce27ac1aa8caf057a4a5408f9013092641f24f5c75f0e9d27a65168a17140628c4a0c84db08a9279e1b283810a1e14441b389e70ed627a426489eb1e82481c37d8335051a4f3480b49eb86ce0d9415e93bb21721a1480b49e9870215bc28785752055279e1c0851106ce279c061811f08f20b0422e828c93cf0e04288836706d2279c23c82c1058a0d44146845d0f21279e16082c5064e0d7a4f1c10102ad27764e88693139519ae33586950d32287a4ebc6930d32310467483f11915102e7a5840a86334154705896c84eb09d418c8a7082ff05fc73c816d1ba105fe0b8817f1b6927361b2836704922404174830a938302ec4d1869114550c666468c43063233224dfc9bf02f605a46da49bf9cca05b46e149b786ca26be3ca81a712bd269e8d4896c933f0d949d0841b117d265651083a7139525e647380f092ef0ee41d28a6292eb0ff410b80091d661924349890492e717a44fc8f0c92df0d7ca0246f39d561bcc75749659cfa05a4759421d8936087235fc6bf1a1900de34b8693133a2d445b48b7516f600dc51f495f92061e524adc45d08f9225622e864e8cbb225432e86631b09075e0eb8088800b0b840024959a7d203322e5c97b0b96282c4fa831513b5255e2b1890c90e333542ce428185021a5c34a869316b90a061408b830d3a335a140c6990d362d820ebc2810162195c0eb8870816302c46ac85bd1a710a064aa8657050125560588d7292a32a5468c8d61196a28b401b8d7a929b1a5c34d8d8c92973a247618f2519863cac295816913f5251e70d8935883211d2498c45d056d247634b869b143d2466096891184aa1e52481c4930d110a56059829491832a346a88cab1f1a343245dc68d0d162c4a433cec302d23a223efc0b308321e522e5ca031416172c51845b38bd23caa263c5b3098d0ade15b86528f83124c3ca47a58f9609f43418497019900160028684870b0cc417041a383460e241c28e788347244476d40d981b2068a09bc027003a04da3add0ad070102ce0278051070102260598088828733d40a18c4c8d7f2a3465583151aa102266958d7d0b960222059cd2301660222350c463117d18fe119893b19c5) (q (ReplayFast.packedGroup 6 0x3f2c76f4039925e490401e80390d0501760dc93832786078a01cc03d0126193c7cf8947006600f4049864f09363e7c2f484191e92180401383fd037616040ad828104920bd408286851e6a0af417b805d0072075c7838f151da23b74374818f052501762e882b511de0d5c004861d09ee1c548e191b0807317a478b8eff1e123bdc70c8f131cfa017426e808301a600e4058808903f21dec353884e8127106423a803308323d2401e88950c021d7c24d854303ba0bac17a9427020a160c3a7851f03b6024c110c9310a4a3632049c8e707fa3ab444081d30125077620c8f490501075670c8f09096a3bda0e9c8210ba20ad434c8f8f19120fb4665403d806600f403e81d30b6e233c20b84c083a700cc4678033007a01f4014913d03a607540ec8029208a32bc18541d5a742092495e41d3807a074c22e86d483a700f422e823680fb106c467403d8066233c019803d00fa10a4a3141d1919e069e0d3890280fb00f4019807d24c600cc01e88cf0926018401480b500fa32bc46d81a397160d4203ec033119e124c24882af0da900f601e81d9007a1f9c497807d0066235c0e880b3089241dc01481d30492068c1248653066a3d042df837f21564f7c204936f0f6a2ca40ee41d3807a24bc01988d700fa0744059844900521ca423981ff05820b1419a81d306a61f2c92041d38b7e4f7c1af41a38daa0c7c0658004818b030c06286dc807b00cc01e942700fa21f42f3403d83aa09241b3803d06aa32bc9eb88f0807b00cc01e883303aa0da49b2808705ea2d641b3824907fa01f4977847d03460c340e98a0c83470adc1378f4d1246068c9b78b291296195ca3241d5806601f42df830a83a3107446741379e063c147878cd31c2d0166195835e807b0ff403e869f00660a3c4678029004e0884175824905ea1f1c20e85830f1211cc0ff82c112020b1475e826906a61d7c3ce838f0e9e0bdc0e881d50766016409b83a9007a05044df866a875324c4641403d807a0e945184137911a04dc1d4885c80b301640bdcdd302f63aca1d9c5d111ee4eb2110c03300fa088401493a10617018453e407d806601f4467807f207101f603e82490066233c01480b509ca0c2c1828099069a03321c7c30b03b61d3a1abcc2b19310d1e287800880fb01f40198935119d02e634082e680fb02e49138033119e106423c807d007e400c2d58b5e817300cc46784190c0202e42c181d9044324bc1404101998e1a6469a40b98066233c0138502807b1c4c1c7803c81273c2477f8ef70126386203cc0790422066a058c0b112a900f639e873b0fb617047bf8c6a80670d9408091a701721f9c05c824f007a00cc3ca8429266500ce0808249254200f4080824905d60ff405c816106ee0a3c03f857d044202ec9d6803300fe093c4ad8794844302e403f810104920d9c11081fe846f106c22c831e844302e40808249049e1e5444a88590f95016674f8eb31ba6016470c40b7a83a0c1201ec10101721ef405c824f020202dc3ca836704920bac1fe816106ee0a3c3af874f00fe10a41a380bb046e4eb444a81f31daa3be46ea803d04410d1e21487c1083a116422e831e846f1b54822830506160d3425e90ab08ca1072019c1f30daa3b546ea8033044301bc3b887b1046e46441108ee11e6a3baa05bc0b90202092405b8367049e0d5c92040b78202092495080b684d743ac1a340b78172093c080879505ea0414124899b0ebe1d3c2dc849b0d0602dc18f84eb21c2168a05bc07f0d120b1c341869f08ba1074333841f11d6150c13585d10766225c05b8cd90d2a363205bc5d1016e1cf4a3343b38fc620841e0850d191d09ae4eb86930d3221a413543858d6a4bf20dbc24f0f8206dc11f817e86a302ec968431986ce07fa15acc9507da0fbc614410181721f9c080424f849e463a157cf6b091509d603982ca83ff0b142ca82c0836f0e0409389ae831f17a431981d71de90406080825104ce063c080824f047e1f040bf418f8202094480b8101017201fc1278251047e1e54013828127421e6c20d847882ff1a241c286828203040405c8381024e0d9c0c7807f02fe0b141608351051a06dc40e8794836f0d9c03f82c1058a0d44146863b0702049c333417f836e08cc05c892f0702049c0bf41b7817224bc1c08127036d063e1b380b90702049c0c781ff0c760b14160835127760a349e68267817603820ffc92f03fe0a044d7823283ff24bc0dbc0bb02ff26bc1404101817204ac4cd823f04a20da4080817f0f22134c078417f8af2145c3968722820302e409580bb0aee14643ef85be81730d9405c40d9923a2684349899c817302e47aa81b701b2092417a91a716da0abc3ad80471eb204043354137911a2652080c0b9036e3d5406c8249055e0bd43ad80471eb201dc09b810507fa04049d681ff16b205fc4df82130c12183486c859d093a09d20ffc563210205fa080c0b9036e3d5406c8249055e1d6c03b847f01723d5406c82f516da06dc12482af0eb601dc0238f59017604045ac83fd04ce07fc4df42678c1e18343a741ff81723d5406c82f516da06dc12482af0eb6011c7ac91a713d504062b188bf08c6117c18f853104cd036649780d9063206dc06c8009017214543ae80bb22b6045437f81890b4a4bf434f86b9020207fc15c82cb0a8606fc15a41ff870204dc24e85be8203) (ReplayFast.packedGroup 6 0x10e4a304033944234346a88cab139e2a32016c92f005a00cc01b837b00fe0c6201bc02d07be00dc019807f0fce099c1ef83d901ea08fc3514033806e00b41ef83e10e621cbc49780330dfe44dc1ac814b09ca1eea019c03703b201bc0199077006e00b41ef83d90112011401484192742405a044c02d0066022401b83d907be0c6411f87b92742099a037c8d30067022401b802d07be0f84398872f0072076401940398dfe13241ac876b1ffe056c0534033806e3d240808089005a0f7c1f083d90e621cbc079803300720654442403987fa22e410b89791e1e390c70c8eb302f2050a019c02d07c20f641fe83df0112040401b8f49023a22e439780f3051e150c037888525fa158c0ae80af08f2446c03b920701261e5420e84e52052126c0988039006638ea098d465074e172a01cc3fd007207f447394591d922302049c1d51dbe39f41c48092815f386c41884e900524e84814406f91720ff41bb821700de11c43c6911b1f2225e47218eb303aa02bc0ba899680df160c28f88b90a8625e403740f3a65e02b2037c21707fa3bdc7218eb31ba605ec01d80f300de060c74f876f03de439c3c793b11cf904760808845005902be1788ee8811300dc044802d07be0e143978725125e099a044c02d07c20f641fe8037011204c405d872f0e4a4eb409b821707be270401c90fd11e602bc0e04089805a1cbc3928089006e0f7c1f083d904e624bc08e4137805a1cbc392803707be3d24133813187be0f641b380f4823b099c07ac6b5279a4eec9e34089805a1cbc1ef8037022a44ec392826680b315f42654037805a00dc49783df11e60a0201bc037027a00b201cc03902ea05a471040399c5a05947324037805a3d241ef811d005a0dec02c802d1e920f7c08e802d07be3d2401b83e100721dac2294039805a0f7c1ec837b02620b0201bc02d1e920f7c08e8039005a3d241ec83df07c21cc4080851b006e02243b5807f068e016410b83fd057203d48738511026e05f40b88e6481eb085c70580f512ee269a044c02d0072022209bc413132903d64bb8970806f00b439880390202146c01b858300fe02261bd80f4806f00b47a487310202146c1ef83e1026e00b41ec83e107be15ac1a383fd0e621bcc0448533077200dc4a840f5805a0f7c1ec80f482b7006c0ff41378ed613241404039805a3d241ef811d007204da0a1c1c312d904de23f80770a461e5201cc02d06f600e2098cf410d0a193423c4039805a04047a483df07c21cc428d8369007201dc3504039807219a40af929282030df401640f586ce00149df81d306360aea02cc02d07be0f641b3800501864efc02c831b057902d620c82990c2e1292055cc73074a2882049c8f51885020e1f783ed184d00e614883268067059473a402d806600e49c28365005900fe73283891d5100b601988cf007200cc1898029007e020c17a82e70066018401c8f55275a0ff401686d503e6391401381a31026056c0b28e7e810700cc01f806100723d5446b8029005a048c0d1809300c23d549d683fd03e61b545ac8e7f020a17c40dd82e710263bac32e808302e2050c0b4939b08e23ad4995873d1e163c040e68609112e133c7508f15104203d429581a481130c1c0bb40839cfe05b46ea403f805a00e401988cf003a020ca13812326f608340db803f21dd020e01c8f550066233c01c85b1003a020c098849b06ce0da4358858504a20dfc0c7815b081e19d41fe81bb11ae0d1c05a8089115a05e4a054089805a00cc467801d049226dc1bf8251007200fc8778609026d00fe17f80ab007e022205ace211c7a02d472088ad02e2502a05ac5f10c1238fc71680dd099a07ac0b48209091220443d6408380723d544978033005a233c00e836906ce00e42d880830d62126c2eb831e810700cc01688cf01a61f1c1c08105031e08dc110840f07fa0a3c45681010d3e1a1479a80b511ce020a05acca108ce02d2080c8ad0202119c0df822280b301649c682bc8203328475680b5037e22040808821287e27dc62741d3818a01644b783350575063e01988cf003a00e42d8818f02624dec0ee413186fe09241b489b7037234ba016c3650059034e214849328c502d639081d3110100b601c80d3006616c405a8123041a00b205ac033119e117405a838104a20bd400e8369007200cc2d8864f0ca60cd4098840915222ca420e81b9085234ba098c01d0d4102d622e864f0ca60cd405a8a91083a00cc01c8f5500c210a467140938126338a05ac64f0ca60cd41bf80330262034c01c8f550d9218ec3bc81f9240e02d40ed822d074a0e9ca0541db87fa283205ac0330c9e194c1b3837f03f2481c31d81db08e6107405a941b050107e61bf82c50ca600cc0ed81f906a61e920fcc63b0501034e1b280390066063c06981dd8066233c0d1c1a30071076e00e89b703af124c9c041a3803a255a0c7d0dd0baa233c20d93191199034e09185670f9900e61b28038807b06b42d5849b0b4100e601988cf007a00cc01c805d10de00e40c7803d2652034a0c7c42d1e91034e019803d0072017403081a280bb4a6c00e802700524894341868509360174124835505a6225414682bc80bb02ac9dd86f900b900e601e8039244a00cc014809308620472049c24911f900e601c84171e9200cc01e807d0d064902044c0c30515020e78b8eff1da6))))) (q (q (q (ReplayFast.packedGroup 6 0x47e3498f2c823b074408f80c7005a0474104c17501e9047608e821283a3047c07a83df204205d41d381d10d321a4c62041d198e21a5461e417582f60b4c2e1411f81ea0f7c810825702ea0b5c12b885b0c79031e1b4836701ea0f7c06385a7023e13cc3ef851a818f03d403483df018e00b410481f902fa0744109822318b2318c63c821714c5088e1d1821d83f22c1458c8afb1476085e30e87c482fb05f45864213962a0e8c639420981ea08241ef80c7005a0e9c49283b70e1a2b2c51a8ac915a2080c2a585bd0cb2329a104c0f500d207fe016855483f307e462c871518f107e638b87191a6d03d607a825b04cd03d612d874d01e907ce70d847483df34f46bb85451a2907ae1db855503bb0e9c34c8ac4815702ac552869d15d104ce05d813283b70edc97a41d78f7218e20e9c69b169903d607a878483a32b7c1d18c38838719ec63141c1969a1a7462141a5817629f20d1c54518d503ce34b80f281af035c58f419b8a422c3457d854515e906469698b1482fb0e8c63541698a8a3312096cb05161a2bec2de812c82670e8c63f412d960a2bd451d8ad7052e2b7a079d3cb154d035e34b8aa6815f31341d18af4809f013c5b18695171902ae34b8695153d017605d9374808300b49ba8981005b0d9401640339a0a108c668402d80661c943a9802c806700b41b18033008202bc12483df06ce0da4053805d049e00ac03f91c9112a216416086d120ad017697780ab0d260172057c033015e035c7d8823b07f60ca47d440d78082035a057c033257e010405740d784661fa401940b58e3213dc30f8876814f3ec435e823b0ca100ce0168f6f06ca00ca03ec4850f1500e67e78f18806700b401c803301e601f4053942711f502be02e8697015d029e02080f300662454119807d80660f84079902103a20f841249427025901de2db83e106d226dc2df80a1092a4e0a01cc0f311be00ce016807d0eaa00cc657835506ce0714381403386c601f43aa8039034600cc37f90c500fe15ac1ac847d11d6086413687f5033500ce03e803901e61d540d2807d125e04cc01c81a30082064434d8032807301f4079804100721da446d80e0807300e4020813300fa03cc46d90c502ee1adc5c540398072203c03e4039807204cc2c18077007204cc2c1807d0eaa03cc37f90c506b21adc36182cb006e029c15c80d70eb500e603e875501e600e461a82130fdd00e62d78755007243140b486b7016904ce39580f280fb03cc02081c106c60f7c17a81052042074c099817d1276093c3ca84d700fa1a4c6ca8d19190635840e1861d0e2e424a03eccab151a35446b5807d223e51120bec1c107be03cc81081d302660d9c17a824906c605f20e9c0f307be0d8c02081d312762514127879509ae07560bb811d8d2604720bbcd511a6605dc2de8d6a83a709241b180f3008201740e986930155074e1ef91530b1107362d78100823b365469f8d191b1a070c27b811c83872a5465a8529062e35820bbc1770d7d01f66558c73123e3542019ca2100fa00ca0e0c041125e1e1203bc0f309ae16a41b4879509e601dc21c8476836f1e54222863c834b16a42558732832320fc0c841a39fe242f436283fa83232d345a98a4316d6268c5bc83e90de103ce1b280f30059049e9b482ca81e73dbc0d180f30322049a0d1cf6f008229f40c8c1910059065614081d901e106460c880f30e990646020892f1ede08820c7cf210501016602c80cc805b0d8c0164183a59e3642099c2f507be09241b1899b026505ee1fd81f682f334cc68689091ad505de65583e918e505c62be844082d734dc68885451ae1049e0208ce2823b1fac15440f386aa32bc0e2816b25b501b62ec933f00d9034630e84f7119502be0578b4c80fb34342a98d6a80db1d5c4358b5a80bb1504516404f8d3a1a5c67340418e3603cc175836304920f7c01680bb008219e431d86c7257e0cf417a805d094e40849128763116624643ca82710146013c09382171ace160c0438b5900da034408e86630c92064202ec0f307be09241b180bb005a01041919167237e138403e929506a6415a020c0f306c609241b3818301e609241b382f500ba0d8c05d817102f207fc020827112be42b4249842f05ee131a0b8c0f306c602ec01683df20420924096c8ff014a017c376834d05ae04b40eb839482cf10a4803412d90ca43ca068cec31bc23a2470e816701a1047608e89d880bb03cc1b180bb005a0f7c124836502ee04b4a1c81710d6e01720bcc0f306c6092415e8f35283505c6079817704924dec0b8417781e605e41aa8176826704cc487417781e60d8c05d82f502f200b40b881270f2a05dc2ab417182e205ea0c1c07f03fd05f63ad804103fd05ee1dc866a82f303cc1b183df04920c34135941a82ef125c3668682808f507c023818c82eb02dc3448685003a215a0b8d2ef01e724bc079416d84fe3e9a079c36301e505a6997814a82cb069c015415b8fa600aa079c15b01e602ea0adc36301e9047e10e811e82871c2438583b913fd04f630e864a826f13ac18f41318f961942080c567218503d6080813101e901be0378f3682631a4c080411d874e272c52f8c49139e3172080d2e90d2e1d4207ac69b169503ce36d802c815f0e944d1409b8d6a359a049c5b7092a026c19940898ec63542037c2c7002101169609286806f) (ReplayFast.packedGroup 6 0x33e1d3871b0176077401682e7051a07c414782eb05e2343c05d828d0e6a033a178c71b0aa24764444888b109a1fe41d7823927ce2e4447288e10406171c1f686031f6a121c20642e7874e0afc016869b00f908061db8200857f0e9c15ec69b11410ade35a86fb277e00b427a42b59f5e15bc06742af886a1c72154c9030f150a8616c818d12060a66051878a845b29d4116429785b2240c1ed911907ae42e41e6409d892a16a419f84c5013a03340a386d8851b1d742d784950bea131404e8301028e1bf20efc1df16050a262d484950d06186c3e540c98d260322137c4950025033e24a90a9086a033c49641df85422b720deca3d168a2d045a1855103be349c0de917084b70e9c75d41ff8c760a340ff825b005a48da12dc63b051a15ec0ffc297053207fc0298289051a18ec13783af17ca096c65d8c1117fa17dc38586b70eaa152c200874884df1c1c1d78be517fa17dc13742998d3a0a3431d83af076e096c5988b6d156d07fe31d828d0e3607fc971428985120a5e146802d0c761c6c1b1855485130a3431d83af052e0a2434e8b3085130ebc31d828d076e0a2455b42978d2a30320cbc1530ace01e40cb85670816441a149c01707c9087610e8d02851b0a341b181dc851b1a6438d91b70c8e18ec14691c906aa0ebc34d8b26851b0ebc12d428b868200aa144c017254105c63ab8171018604cc3a4874b0bbe0fe2138c36d08c107761db827103b90a0638d80ec84e70ebc1d38b9684e31c6c01686990cc909be2e2850a84db0cbc41e426b84fe381a12dc22304b5019634d806484b7303434a8bc2808b18a402240c786c6031a128c51f09b5093e2bf8026849313fc1c342438e221fda11fc5b70f7d018603090888477032c1e442378c8e4a72119c71108a908b607287a684471a6418140658d322c9a023d41f0096011c00e806500260f1c24e421d89a2111c22d87928237278453680f5198102d608d80b4842b1264011421387c6483a0fcc3af1711068e20f81a28283050403641eb875e061a0eac689102a1a12097cbc1025e29220e8c7a31fe1073e3ab82bf0bba14241f941c38e161c2433041b9876e14820d2c85f0a8e2ac20d1c71b10be2ac454792c7243906462b081530bd5063e21f842d0f15061e0c3884b166d061e34a8697164d05f61d08bac82ef12543b185a900260c7c275876082eb0f6c16c81ce8097507c025818c818b12543b180c50295059e3e5815a82371a6434d8a9e81eb153431840b595461a74572407d876e2a72013c363004d01de0dc817480db1c2c20840679176242a030c02d212d009e1b2802680bb1e2c214807c8083386c4188686804f019c013891500c200b407a80a50236017409189390686090c12a802b0922059a013c06d00c2019c02088c3004e48a42b5924a80db00b40be8187004e01b405d8177016901b6033806d00c1009e0138076830f019c020892100ed05f60338ee3008102d60cd80b480ef01dc0d2417b994a324c2a28c9682eb08ac697407780ee019c03085ab07c2063a03bc06700ee0182099c6cf0d9a033205acad715d62c5457d8af5163a108c05a402780ce01842d583e1241e24640148027003a1ac43a1815a80ef241c24d85be80d3012417f406180ce00b40348915026601dc030817a80ef01dc0ba80688267469c03bc06900ce24543e1830a80d301dc0ea8067026601dc034863e826700b4099807702f706440bbc55507464ff2099d1a7009e01de0338041017604cc09185b706d21efc03b4133805a096c0f5411d876e0772057d2c125e501a649d81a7120d019e03380690eaa02bc2f1826c815f01a495f806700ba05dc05d802d02f60854057811d026641ec0be411d81762c6456b8b050e2e13e408e417b80d2019c02e83f702ee02ec0bd85b9122629f20bdc06700ba1584095858a80bb00b402e817780d21d540bd81f70d6e0ca437e40f39d4a1a12034c02d01e601a428e40f9874631e2034c06901f203cc016893b0d26084a07cc0f301f224c2079c02d1e5a0edc07940f9a34e01a2079c02d00d2469c1d38693159d01a601680690a3a01a401680f280d300b479683b7005a1a5c26f406780ce01a407c8fb10eaa1af41fd812d869e1bf207cc0f900ce00b409680d1007104b68d3806881f3019c05d802d01a31b1c3428ea522cd031e01685ce814f1a143418ea51ccd01a603380a700d208cc05d80698fd2019e03480c701ea02ec0e88755030e03446268c59187231ac53181a301f2019c0e140f98176096c07c40d181ea031c03481d10eaa061c09680bb01a2019c09981f90d1a05da0fcc0f5018e01a40e881871276034605d802d04b60342096c0bb005a2c7409680670d1e2baa0c3c0bb03f200b433b8861023a04cc12d817d8d1a084a08ec0bb163a2c6456b8adf14762c1431181a10e0a1fac297406981ea088c48985a707be061c3aa90b1023a031c034802d02fa08749608132843b2b7c10e8b148447031c08e80f500d200e210bc02d06ce0a2208ec0bb018f03d41ef802d018e047449f81d10ed2469c10b80f901a307e4068855482d305a466840d187462c6457d8af50336034457541d183a203d48d381d583aa31cc104c69319050756016854f0d2613520e8c02d01ea469c0e8411d818e03d408e8209234e085c0ea41a38346316210bc0f50412469c01681d18aaa)) (q (ReplayFast.packedGroup 6 0x340c31480670b060c2c1aa8ccf1dde1d5437d8d690d3e10140df4067801a08d402982f123be21fc79c81430e36340c033835501f6333c3aa86fb1ad21a7c346873b0d5e0ad404640fb8e3602fe34c91b680cf0c2c006c06703960032033c0bf00ce1c6c07d800d257e2a3c5588053156a152c2e28f3b0d3e0514093885e828b014c385872110fe20a44b3844b0c9d049e13885770b6503ee07d80bf80ce2ac4385800d00a61c6c2be80bf06663ebc0d2885f0e4213dc19f888081f7019c05f801f037102fe1938067801a01061b792f9011e09aa006c629001a010400b856700ce0cbc05f9443031207fa05fc0670c5200340208567065e1c6c07d80bf064503ee2b3815303fe0ccc18b4067801a01041e9800d0082019c199831880cf0034020807f00ce054c2b3807903fe08f41258154808303ec00680410eba15f41938451063a0e7a07dc00d16da01060068041041a16c41f1857d0446029422881e326ae4e043ab859880cf09ec1a682c28083010400680530c5215f411185af02e6069403381a303e61302033c17100cd010600682f50afa4ccc72584291c36393c07d91c9242a010207dc2f5001a15f47258e1b1c9e4ccc21482fb008301040a2406d80fe049c16591791c950036029871b001a01b47c981ed156a0c9c42f8551014a06ec0b082eb0ad621e4883846f24c102fe07d86ed082a02fa0f6c00d00da070e0a9856b27c6048418b41bd822e079a05fc01726fa0db4143406d80da003419390a90c52005c2b580bf065e0a4403988750efa0c320a2c629100904be28980bf060651fc8e4406d801a01b4058c513017e4f8c181947f239203f4922406da15207fc11e824b09a2116c183400d801a1b8438d80b1156a2ac42a5805303861c84444884d10fe20a479c8881104205841c18327094e04bc42f890909ee06f454784d90b8a2d9c3738ca709fa01b406e81ed043e05120dec71b02771b6c40d412f80a602c438d8ab51562152c0e18721064e003443f8f3910361b6c09d400d8e3602c40298629064e04bc05281bd024a24e41a1924d0d1a33941b5800d047d04be02981c301621c6c55a8ab10a960c9c3908889109a22044108341025e0c0209dca8f09b2402434f83e7067a4894094813b0056053c417412f816204bc193430786de00aa097c577086a00bc25b812905ae010423a40b180a60d140978307068e0d5417b81c50636221c43f88551e7202c2183c34700a604bc1aa81c5068a0bdc18d888710aa070c03f82c304d21a643f8861d26c2192a097c12f068a0bdc0e180530e42088c0528693060d04be09783478d1a1aba097c34706aa0d1417b8053038a0c6c443887f10aa3ce409780b186aa07140e1807f05861bec134869f027a1b0439d85bb229602c2097c2f7063622244268699075e2ef40978bcc868f0d1417b81c300a61c844408889104221341808222868b3b8c00f81ff047a081c3968ccf003e088a1a0c62900cd0cfe3c9887308ba10a430f841d09263392199c0a308723d62197c15300fa0ca606d8792843f19c427841bd837a1c6c5588ab510be1c2c04fc93d0e41019e03383b124d901d604f812100ea087c0c941b983721c6c0298ab1156a217c38584f70e4222044448821109a0c040528a76864f1c6c191c699046d0c7e2da8125124d0c6e1d792ca863315ac0a983178f260c4e22d853c86171a4c1cb4307875e300c5f5893d17b50bfe3eb88530c6e0de42808872857701fc17f836b26fa3f3415d4303805a02fc03f82ff26fa1e0415d430185ee1a3434983af17d6300c52b808517b64874101841f13323dd45fb41558ac603342ed815485ff00b49f1836f24890bde1d7843285eb00b411142f1875e2e02111c3af04450b9e9c08493014a0f8c02f8919055b0b7c15641a9a79a1ad483881a905a2123c3cf41a987ba16dc0d442a5854a518a16fc5b701424ada15ec0a507c616dc49c82bd03c50ade2db80a1193d077616991ce826f04dc341415b892600aa07dc0a507c616dc1a186ed00be24e40f182d305ae03ec1b091c10f921322006c49521a20034496875f16ca00443a181ab05ae056a0d4c1dd03520ada13cc27924bd0afe2d5933f0d61078624984291c9106a60d4811703c10af607d93d4856f489434282df005507760909278837b14841d8843281db12549ad407d8052353a01ac62900fa198c01a80ed005a1fcc15b8f2c81db01f438f80350cb2198c0ee871b1a2e33e41ae82dd0db641c435a83450902125497e8d0b03e203b41578d0e81db18bc7c4407d874e1c6c03e811f004e06f4076871b00fa047c0138d1704031d5466741bd80fa047c38d80270579047e38d91ef005a0d12067c495111d01f61d380cf037a0d94016898103ba047c100869b095201f2100c71b04020edc9c38ac31125047e0de802d023e07740de802d130204362d7810d22b506f61d381dd019e1c6c15f81f1037a342c2e082e70a9642a413942e78e0e0a3e6538407112506f60678d0b0e360afc0f88d17051e02ec68785511f0a476424081bd05d6004c17842bf874e345c38d86930d360d745b688a0837b22244268881106a208434d81bc8503068469340cf819e224401681dd0176033c13782be819f033c140802d023d0a0614080cf83ba135c38d80bb05ce033c68b898107be12a404e81db095e24ac08289110701) (q (ReplayFast.packedGroup 6 0x2ad434c8237039a02740c841cd801a00cc07d8f71273e0eac2e2871115be070c10183ed112e231c41a8543203a033c58241c9813a0c8a0dfc0fb001a06fc95c41c385922b7a0dfc03301f6003434d8310834b003407d940901f600cc0068693221d065e07d80331a0505b69309381083e12047c4415992fa0eb454d4131876a26a2087c983075a2ab2080c89f080e1eca07dc7e706c600cc31481d90cd902fe1da83ab1325021e1d5896a80db09fc394839906de50b429a8158806f06845fc403380da076401b802d006618a41d6926c806701b40ec8037006618a4337403780da3dbc0368f9f00da3d5405f806d03b200cc01680370e52150c08780fb0a861a4c30e80870e1e04041d6813117d503ee34980fa821f043c30e8693145e2854500870f026313dc4398172821f1a4c5124101875a300a07dc3ad182902fe03681d9006600b43948575017e0eb408740bf8d2627ca043c3ad184500de1b5803680db0034019806d026200b45b6869b016900de13f833b07323edc01b406d86d600340168033032e0034019806d005a1b6c080406d801a00b40198197001a00cc0b680fb010e00b40df8d690e1e12b4036853f020202fc0d281c90b821a6c05a83550df61a7c39d8897106a349c98081a109024e0435441a583c23dd421c8792810f00b40df8d6900da187429f8629039a021c2c185c50d3246dc0d2841f08ea386c0e194630491070e20f8f750bd218bc79540fb838600b401980fa838704c4006802d0066070c36d8196817f00b401980be838700340168033039a05b429f8d690d1a1a640b591b720fa10d415a84811c36072423a8f330a8620e441a889b038507365f683ad140506fe51383ad182d05b6019802d001a04c40b681978d1a05ae8b28084826300cc016800d02031a4c1c840b593460eb459c406da66e27d2019c033020218a4030813100da1edc05a406d8eae15f403641318c5204040198061122e00340a2880f026214940b4c333266610a43c9414587a60512098c629101e1e12030c02d008209ac99989490872018205ac1cd032e073a019c101005a00cc0a9836d27c602f42b581270b9201cc181947f06524722019c1310fba04c403f81d90202003405a8355008247240a1824b03c605a4696923d02d6107c0f2803282d735c430e8d2d09ee1a3437d81ef10ed05a603f802d02d6107c21181e5282248cc0b48cc519d6187491e81be83cb333c39684c11c36258a0b5c355239208c403f802d0d1a1a640f286fb0d3e07bc0b58bed03e630920b5c69f03da12e40b5861d03f107be2a181ef0d720b2a0fcc1f31a7a21dc1c988a314f607d624a938082d734dc0b581f3902e13620f6cd431b3213dc2a2923d0ee5079666f8169198a18740d241e39a0a347467a85c50d1a1a6468a8cbf0df61a7c35c84d90596226c2a1884d0bfa4f9c0fe8a79037324e408b8786816b04c40ec800d016a1a6c5bf40b5801a040409881d903c61b840f281b900fe107c05a82a512c6386c26084c30e5a1bfc37b8359115220c20dcc1b90c3a1a6c172854503490796006813103b218a4070c16d01c1078e006869b16d5072e90e881f10423ce40e1c84922d506e634d8b8683470dac1b79007014a475c2498807047d04c63f3813082e7212444b916a826306e420f9147026104be452812e826304040b981b9034600b4349841f001a18a46108d191b2a34fc1a4861d09ee1c5409880390c6a1d9432188630faa2a5441b8379014a04148eb81e51ac106fe2e282430c5e18d420382ff233104c6006813083471f9c0d141b98fce1a4c080802d001a068c6ca81b902a60db49f1856b024e1724194812e837318740068d19069234fc0d2c4f70e2a470c90e41a3801a18a4020878482e700343f3852482e301fc8a288eb11f1053e602927717b90406080814f02ab15cc03f89370c2a08449a784e71c9504c631487848233169c4384101820204c408c8577029e0d548e4808f085645120a7c01f001a15dc3948524827b08bc05b413182023b8c2bb807f033206740a7829100e6120c28c842b087a023c1454101855e02d60068629032902366128c0517da0b245db40659d6e26c492989a8806f09fc098400d806e0194016800d07720edc34d897c80cb00dc00683af07721a6c4c9403786c6003405a80650c52003404680c9027a00dc2d78101028b054c2b38079057609ec06685db08be0fca01bc13d0c52003404680c906da019405e856b00e60c0ca3f91c9006e099209ec1c30119049e0a993e30ad6045c09083130055032685485611f26054c0ff80db00c102361b1808d001a02d61d7869b076e2a6a046c00d075e023431480c90db64d2a046c0b5001a02344078126811b0ebc046800d00a60bdc18d887f11123ce4426869b165e2cec8b58b2a816b0ebc006827f0c521bac064408d811a003405a857703ea10d49ae4127875e032205ad13f011b0034032802d0c520edc05a406784ea0672032c00d075e0192006c363001a0234033871b001a340c377800d03f2014c38d8235024e1ab434c8551236e477c443885506161c24033871b001a340c02983550df61a7c346813d0d5e09a40f0836f0fd9050e13b8ffc824f003438d806701f742a405f4067801a019c046c71b1a062db41854067801a019c38d8d0304fe0c2c7d3834680cf003402982f10e36) (ReplayFast.packedGroup 6 0xec0b1844d084d01e61e183c103420b1c8e78a6280eb00b4596407386ca097a036c3d12211019e87e856b12b9018e0da806280c32b0c9d2400d86c60032029cf6f004d01064648638801b0aac006400fa2c607ca006c00f001a1aac020404f9266152c37286e680830104007800d0cf90106007800d0fce174a00dc01f08c2006c114813c801f003c9778041001a014c027852706da15ac9f1817109a2116c094405380820034027852706da049c006804f0082149c1b6887b0161013e7cf8041801e013c5b6800f25de0104006804f03b201b40298061001e019c38580728083013c0078b6d00824bbc0074041801a013c0ec800f0082019e1008d788083013c0ec800d001e149c0208735009e0764006800f1ad634cc293807f00ce022403c824306d6060a033c355028601fc00681d91ad60abc771857708c2081c66c8a8d00ce0c946a887310406041434782830b0e362416c8caa809f003c977800d009e17cc0278075001a088434a857a81134b7c686407990121514686404f8fce013a03ac04f001e05a4007804f00821f9c00680b5014a44fc036807900c21c5403a805305ee027c96f4075809e1f9c01c804f016a44fc00687e71a1a003c253804100f203246bc806100da0f8c1b6836b017a21240448075037102262a281fd04162664099808881930034036871500c217cc7b988971132220c05e805305ee1c8205ec8210e2a303c4a9894f1a1a05e42a284f7020d02d6007804f00821f9c006801f0be601b403c80610e2a02d4029880b05ee4b7c39084f7110222243b68821109a044490e85f7083e26640b98f750ad102d66078a8d1a1a044410185451212209c41087ab109235d44cc808b1aa239ac24a84b0815b13dc06485c5028101e63f08d8280db20346994061a5da35aa027c00f25de013c7aa800d0a4d013e00792ef001a149c03c800f001a1c944b0872901b217943a98543009e01840fe84ed01f60af49304061801a1c6c06c810d00c2179451185c5046604641f3806d143501e6155800d282a0364086890500c2013c7b7852680c3150c2a687291441013e006810d14461c4406c85c50bca505446385fd07ce211c79c8f7314360dac0368182801f003402780b501c2003c05686aa801f02d40708153001e159c1b6807900c202f40e8814481c30384027810f03461a74323410f801a013c070907b0d55038605a800f017a15f403f880f1c224d3c1ac8958817b013c0f580b5001e013c006865b025d02d602780b50e36044c027800d20f6505205ac3af2609023608783ab0261013e02780b480e302442f7404f81c2003c006804f0aca303c1dd8d0080c316b4038404f801e00347aa8c0f170a34040278061101e1a5c6c6404f801a003c7aa8c0f1a0205543c240018002268a007c00d011a013c05e86ab001e068a056c56b061e18ea000c9e5027217e4056800112f502f602780b5811a003409d867d001f41ec007404f809e02d400680e125d902d605a87dd017a013c006812f90061a5c7cd40b5816a03861b787a081931c1c2e2892b1ef6329a05ec0bd20f6061a05ec3af009d02d6027800d282a02d41b68153019215ac093812e816b0034991870700a60ebc5f280738a961714147404f811a003402782ab1ad5013e02780e110a20384027808d00e61bbc0c8824111c602d405e8127043102d60b580b480e70384046800d181e340403f80bd06da054c2b58127114a01cc8e4947f0581038604680e1167200346078639086e1a745e540e1809e1f7415580e082d71a440b541138d3a46da070c04f011a0384006808d1a6636445c28d010e22253c4a98d83032a1a741578d0d0a8a13dc08941a596721a5c610404f834a023431c8437009d0696046878483230dac0c841a3876e4e620cbc241150e10c40154191848218ec1b781d7272d05ce1d78bf282b316a424a84f2817302e49d1414f8e1e231a09dc311167102363f3808c822705cc0808821020f041c089921d089e21ca08cc5fb116e4c32046c2ab001a0764046410d97ca0eb44fe40fb93c20eb45e140bf817e056206ccbfd075a283a046c0d9075a2cc434b8c0c801b0d8c0064033893604dc15f400d81f600cc00681a5032e0434191400f8d3a08da006c0fb0066069409d836b006603ec40d803301f6003408c8191032e003c0df81a503464fc2007c00d01f604640198191037e06940cb8629011a225c4108699179602940a7800f1035053e5f68bdd029e487420f82ec83230dac01980fb1036003407d8033156a04645478191176e29640df81a503862f740e681c917f1073614081a10b19070e00680fb00662ad408c8a8f043a06465db83ed14b2080c5f6808d0e2217141678897118e2f7441a868d0d32150c80e80851796033c5fc4119806603ec0d2813b023200cc07d881a82330dac0c8803301f606fc0d2819702320c8c0d1c09d03463edc13683fe83474df41b6836f0346208c11f907102421e6a08cc03301f62a3c55a81a5001a4e7c38883ab15be070c1f688970fc60f0c962819f058e4f3458c861d10e613dc27d8af502322c12007c125063e0e349268147067a003a0c8c36b006603ec40d800d006603ec7b88a8f037e2ad40d281910d3208dc0e6939f013a0eac56f8af5160a080c0888586839b0eac56f8af507da48d20c8c03301f6065c0d281bf151e)))) (q (q (ReplayFast.packedGroup 6 0xeb41da83ed0d3a1a3c085802d234e2a72085cb91164a4484042410180ee3dbc007800d02860eb40a28b95148a2e9c085810102933e7c5cb4145801e0ed47b7800d005a2b1c51a8ad9021604040a44143887601da0a0c00d075a2e72007c077001e15d4006800f1f3a2744349843b139504fe2af8728801f003405e89c9138604ec4e98f6f1f3e27544e2800f13961a4c0ec89d0801f171427b8545001e17ec424882122c61412007c545001e1a7c372932913a104ee38d807682731dac1618279058902f67aa807680af003402b407780ee02f209bc71b026300341ae411587fe0002049c115092a39ac9c080930142059416d801080af46ac02b412f801a311c1cd83a317a600b457741198b560462031c70900c5049e1bf9244823306b42ff411583562d92076c0ed0b21044e2d08860821f00743c34107a0f6075431c40f9a1724462073c1f7079e170a05ac00d05ba02d40168b1881c3003453a40b5801a03e2003c007279902ce00685548103262c00683a5159d018e38b870f190d010e3ae86ff00860384016875d0c221cc4312839f247611f423f90b5082e02cc8d38448808702d4070802d0eba184c073810700864614040836306ca093c29d83fd24f64eb43c680cd09d2018c25741078c261d74308873101c200b40c58380816b02d44424077805a01da05ad23b073e1d7430885b103fe038401685a5216a061408380ef0d1202d2083c4751e961ebc1b180ba81f70034687406380c619ca070c75d01c21c8c05e40e19eaa221491d832b01b641ac72540d9801a4b8a05fc5c524321362048c00d04e64bac5f6408d8a9215144d8407d800e18ea03cc1370b3501a608281fd1fa1019e03e849c8097448416c863d02ea00440254057934a0e8c4bf4001a08e0004251849d0c7218ec272805103aa038437d4001a08e000437d84e5093e18ec35a8057044a003431340578002411c37f8759001a00fc5968fa9152500fe3cc863a8003411c06c807900d2489c2cb863b000218e402887931f7200fc9de93cd199a015a01fc49f09ca115a000c63b00d2036403c9227208e000499f824704a63e2c12c82450055000631d80690b2e00041aa825705fa45dc06d4001a27618ec034859700ce023431c90e7036204fc8c480d9007e0f94692917721724a6c15c8685043201044a080bb000100fe8c480d9233e411c03c802d0122127c25f93bf077e3e0c02089410012236407d8a37007d0236873919f0731019e89d863b00d2165c06c8079244e411c666824704a6491401182150c724efc83480511f06019c020808d0d3a02fa033c107033a0034033410d801a345a06dc00d152501a631d80690e5e1cc406d859c81f70a7c043c29d05623732034c0fb09ca1eec07d84e50efe03ec37a9047218e483c19580690c7201443c5807906b63e0c07480870f2a3492043c051048e513c0438107001a057c2b5819c820f1e4c0ab4087a89e064c3c989410012382c043896881f7411c37b80fb0e5a138c2ce40fb893e18e4342805101c31e2c8c440db8b2618ec3998639083201443ca863900a20bf427187bb0452097206cc75d0dfe1bdc27286390c7647cc20c805101820bf43dd80cf8f2a3e2a065c2290641032602887b511d2091415f40b98452040c3dc40b195be0fb459140798eaa44448238078813b00340138a9280f3127c72c84e525a901de006846a80e71d741b2807880bf003401a4007800e0b7c83d805e800f02e402f804300a2007411380070eba0b8c23f81150ac61ffc23c40078172017c00383dd00e61cb41ea822a80e7001c05c80b100e6027405c805f000e515483882d100861b5c03b82c281630dac003407786b2279a003c0b900be01240268043044e0b848c48f4100f2030c06587590eba001c10d80770f2e0b0c2aa811d01e101de03c80b900be01348c4822705c21d740618049000e086c9db81c50196010c028847b00ee17b429b80da80ef02e402f804300a201e4396804d00321cbc03b81812312089c17083310eb24edc0e28f771e820b0c12f83630ca203c42aa87f323de096c0ed8423016102e631c8227031e462405c86fa818b3b6414d8dce817b003459640b5801a02ea058cf1d1dee1ce478f409f801a0b7204ec591276d01e611382e1231236b49db405f844e099401682608007000c369809d18e5000e03c805f1906000c24a87630d1202e40128158813b074c03cc05f1906000c3b48c8714c6027c635849520e231e4137809d03d2316410185c5029e0b3c2a180cf1899000e0dd805f190641ec0018078813f017c641828d00f3027c5a6405fa0f6017a03ac5a902ee031202fc69318e5000e53180a500b616dc02f82e7098a42e49108f21090212546358c8718c6000c2e08c591e6220e444d82c9223230e202fca63014a016c1aa82f9239e30e43a082c7190e07a41e080b100061fac6358c59113a0b22001c0a518d616dc04e8c630b8202d40168355174a017c17c91cf046230e49b882c705a601e43f28075202a1f6434f8379000604140f340b595ae02d49c082e709261bd419e80bd0dda0b7c48c8262817b0cf424982d923120e341ca83ab174902d62db8767152502c6531944300e9027e34d907b18e501d603a937481131a2411d9186807713dc38785c50a8a13640f9932d112e226444d8821105a2134484852d0bfa) (ReplayFast.packedGroup 6 0x64028818120ea06ca077ca3b04062c32041c46f08e614f203ac2a3028101ae396872f0455013e99582511a8500ee752924f0609007e34a8693007603bc00f868b11ba342200fc03b01de020c027806b1b12128444d884d01ea007c510406ba3ba020a01dc03b0b8a1c441f68203255e231a01dc0830076013c05a80ef0dc217140358075112e13bc349800d18e501d602788350d2640746a8406b85121e1201dc0ef0106013c37081bb077a19043528f730d26225c44d87e3104220d4426901d01ea00ec08d80751a1a01ac6a8407580ea33dc50483cb02562fcc1cd800d18b901d60dd873500e9046e7b9889710421f8c34986a51136213401d80ef0106013c3458d0923ba3622077d07b010703bc0b581bb077a147c00680832012226c349884d0fce046a077c16b01de10ec1f690091136213407a87e713bd05ae027816b01de44ec65f40ef8b8a1c442a280ef1092225c2fd86e50e7505ae498804f8b8a1b8c027403b8b8a151427b803b0a0e1f3c2fe41698736003a09dc065005a04ce0af80e982d604ec07487591e8605a2074c0e90266262a0b4c16b03b205a20b5c10b01d21a4c4c54169931e03a402f898a827704ec4c740e980ee3d540b48077021626240b580e91d06261a0b5c07702d23e7408541698d2a41ec4c141338d32260a074c00d021603a42c08f6f15b20e944c840e9801a15d438885c50a861d64678882101d2150c56383ef118e08142c0898481db4584076410b80d204cc55e4069801a2b540b4800d15aa045458f810b161616043938b211f3e2be402a8af311ae0d9445a81df147101561f78055113e01a44004169874a26320b2c00d0471058e0068f2e80e301c4221415f801a2aa20acc00d04b5055e00681da82ab00342574153801a2b9a0a6c00d253d049e07e8126823f003408f414b801a2c020a0c137184104e600683f4825b0cdc0964133801a4c1a085c133131a0e940854133922e2c7c08ac00d1e59042e0068ad481ef246c44b862d27e5021e0438dd305363b7a040c081017d03069e682d320e2053495f811481031f9c04040bf801a07c2039c13106ee00b40398b1e817b003461780bf175a030405e40dd801a30bc0be80bf805a003405f40c1805a2eb41cd8c2e817f30bc1d18ada817b0e7456d409780fe01da046c133223101c601188bc80cb005409d8f6f13750056060801500ca01c44dc4015818226f400a8f9f0181019603289bd0182025c00acf55002901960608575017900564d589b10e6a26b475b808d09ee019403b8759021626cc00a8505104233c200ac7590dc213dc38888ab114e10842128423265233c434f882109b202fc9968899113603dc416884d12ce17f426780dd09e2206400a862110e5042e4d68cf101df2084074d1632439030609d89ba80cb26e4032940720f626ca032c9ab135a023439a89b1135201944248821059a48748b189b2817b04ec7ce89ba812f04ec74189ba80e310ec34989b280b316bc88e40278182009c2d2933b0179009e01380c10c3202f2013c0590eba009c97e888509d60cac03886df0c760acc6ae80ee80e3009c95685dd012d009e01380e90eba03bc2ef82a6804f009c074875d1ede03ba013c0e901b6009c038888481df4c943bb40e98eba016407485dd108503a63ae87770dfe03a43fe40c1818203962be80bc81831d7418e875d00861bda051c00d0cc9016683d8059110901ce1d1800280b34efc03992fd0c72000435c80ef0f0216940608059266a01da039c6890d061ae431d82f30f7601cc81140979eaa203c03b405d96a60fb45c7402380ba0dac011405d812e3dd2011c0230eb201741b9836501461d6413340a3832e036a04bc09700220f545b240978b52008c04b80a3005a01743ae80ed06e61d540cb8e6b0296039437d81392725025e21c80968147008c3ac80a2812f12443c54023828200442d49211021612440118777012e1e2a0a7c72501b5050e0c98076828301740858495045e4c9a085ce6b0b520174359814b0b521ccc072864481470dac1b28a9280bb042c73580a300b9042e1ed85a90e6612343bf8373092216a41ed9177021608a4047802b04aa036a085c3db061a22c405182d50055040638884f72509000e0068ba5000631cc1b2800d234e2d34080810b034e1a4463f410b86d2091c0db4101801a469c0e04003801a2e9408089d30d362d3400183651871000e0068209001a4ff400680270216298c1ef8c8709523134001818918d5000e00681cd0006318a085c00d02460d941b4810b047e000e001868d18fd042e00693fc8203058403b4081817a003446a8081001e02f49344081801e02f4016808107462622040c3a5001f02f4006800f010223545cd83b5005a2b32040c00f0202042c0a0802d076a0202085c077001e00340a18077029e003c2a6810b0b8a08142fe88471e72136434f9328829f042c2e28711001e15340068205075a231c1f6869317460d9461b41498006318a0a2c7cb2231042e03b800f1ede0512080c00d0202003c03b8f6f028a042c2188907166608141d683b5172a2aa40cb8019029e0b3c0a4414f87da1e2c5c84145801a0eb41da8ba7005a2b62085c00f021600341d683b5172600b4562410b801e081403b800f001a042c0a1c3ad076a3e7c5cb802d1591042e080800f0a9a1c442e288c7001a)) (q (ReplayFast.packedGroup 6 0x231200ac0b3005a0142008d1dd00ee00bc09584350aee451406d400b936a01da004c5a9001d001638d80a3005a0562000c00f0012000400287a1013d001600a8639000210b4396816f0c760094155878b0206189c2ce87430d0a015c03b91891f51000631c842d002a05bc31d80010d0a089c3c59189000a4754196803f00620972002c6850c7602648c34001800200343a240018c720044396863b000a0004344822700161e22002c639085a00540b7802b04824bbc3c58005277e0cd4018c097058500ae00a8639085a00fc06d40118e5a05bc31d8431092a1d8c008822700562d948a581af0062186c0bf4009801e00540b786390c7610b4006800925de00cc02086550d0a09f43c5918680831b2431d863902de005489d842d001a1e8401991bf005a1cb43c58103019603f43c1859d008207ec03b404188fa181c8ca80410b0500ce236846f00ca01da004c00d0c7210b4007872d02de18ec0308009044e00ac32886810017040c2d040098c72003c0068061006611bc2368d5d01a210b40b7863b279a1a2434286cb00ca00543af816f0c7218ec0ae872d017208a43ca878b06ea16741ff80fd0c16012c0058009010d019611487950f160dd4065855880c30a1407940338caa00cc23e801500ee01ec3e5403381ca00ca025c13300c226fa019c00d01a23f743af80158c7200540198729001a11b405382850ca500ce7b781d90e5a01e424c8015009600cc31d8639085a05bc06740339f3e00cc2c082ca8097005483d81d900962a2402ac0030155012e24c8639085a3e7c83d80151ede1cbc03f816f0c761e2c02580c30bda1e54064812904b9012e24c8f6f03b2001406a8033a34e045200fc16900c900560b7872f00fe3dbc7cf8639085a1e2c0ec92ef0c76022439680b910e1003e00780691f3e0054019801517c200345cc80a1003e2fcc034843b17a2160402580550101012e48b8068803f007c063801f002a031200fc01f002a012c016869317ed012e349813d003f005400f8003074a04ea00fd27b00d100561cd800d00d20054025869301b100561cd8069001a317400f80150d2e2d0c54586951875012e04180b6802b00540078f550271007e0ec8c60802b020c025800f00d2007c056927b0029012e006914f00d249ec00fc00f017e0524025800f001a04e4074839b14ba30b4050801f01b903a600780e9027105260078080809701a4007804b01d3020c3f3806480970e6c006804b18be1a2c63040dd9f3e3142025cc6100062b2c3498c5d00960372034c139001f0524034927b001d01a6034869301d10526016814f029103a60a8802d0299003e0168003001e0e940744151a0f60544034802d0d2a000c5714069805a01a20a8c14f005a07640a440c7805a000c063414f801a00b400192f680d3000c034414d80062bfa0a4c003160904f6001810a826f1a4c098412985a64efc18441258b8213e448d409185b2024208fc34f03b9047609281e68133469c082408d81320be41a9808c81330264046411b8b623d12083c14918fd01f603e8106822b000c0af410d87fa00049cb4105a5de036a07fc3df01b503e61b9838a81ef014c3aa814e807740d401d40f594ea17b2076c3f10e2613dc2e290090a8a03da001c3a3075603b41db800281db1f9c00740dd8d2e2d0a06cd27b18c1031e0068aca818b00345cc40bf97ee003479340b7801a271a050c0a1015b014c7b78138814302b40508bfa815b00340168b0707463192050c00d1dad015e0298083013a1c9c2c08056813f014c3a980da81271c4c945409187ba16dc07c91ce807b009c2c8803d02de1e2a025c24d009501fe2d28d3a8067020c0324029835600a40b3803280d700b40a04007801a02ec00380530db6027a003c0d90e36001c07d80bf0aa2043408f807700fe01ac20f8093015a451c048409f8d2604da049c00d006a001c06c871b01f601ac2118153083e02ec086807700fe02fc2a8811f0d361964331809f026246ec07f81a901220294503824280d7001c38d800d01b203ec05f8551023e02ec03586590cc6027c098809b03960242035c007021a1c6c03b807f001a036407d80bf0aa2047c05d80350d324764056815311020244410850d2062041409c80ed0125001e06c800d023e1c1c38d803500ee1a6c01683e106ca4dec0ab83fd06d2001c2a181630aa24de406e80a100d6225c39f85bb268214e410b845b052a246425980c5154101ae38d8077001a00d49bd802d01761f8c34c83c107860564163819f1e8601ac4af40078e3600b40038155001a00d401680bb023a078415b8794800f0364006802d02ae1c6c03b803526f6047c05d862909ee02842828825111247643f980b7018e095400340a1801a00d41b38369005a02ec20f84230142056206cc00d006a1c6c7718076816f198c08a40a18b6e518c26480a102b5020e1d28161001d014606c814d181d00de01b8bb6803704fc03b801b0e3a006c89c872d1252173406d401b888e42a421580b70036169c07a80510056020ca12405182a200aa00dc42b0cbe02dc2158f932152005c16b801b00a103d616b8050816f3e4c85480b70236111c00b813c816f10ac32f811b0856111c7c990a9002e02dc07a901905d2030c1f5411b8856111c2ae8229005604a40a88083033103d6223878a80a31a142ad86888033) (q (ReplayFast.packedGroup 6 0x3c8c02f81430e66257487e875f0ace0672037c01d05b20dcc88c801309ca0f6c1eb81451e463d3403a8282803b0b641b983db07ae01bc009401985b20f6c1b9868900e20f5c00c801d00df0254791806f0f15006616c8685078e0dc41b2818d05f23d340a283530032098a038c2d90d0a0f1c9aa81452121007600e8493053100e607c803880db0d940134067801201d42604055805a000c06b401ba27604fc008801b01e1013602981310d2a028a000c003000200be03380a28003000c0dd86990d3a0054000802d234e015a000c699002a1a7400080db25de0012011c0210046005434d8021005e011601680468067003403e402f8042000c02b4023806648fa010c091002a1a340108025011a0272010c02101220d940178026804302b40488015008a0084026805507ba0b647a283d700161d7a010c09107ba0084056802305b20f5c0058116804702b404880ae8043008404880ad022d00860cf80850042008c06a806d07de403c8be80708047024401140858122005404280ada3da00843af409380b20332048d12106ca0094545868f014501c606c801b01c900861b291ed0eb2002c2db829700424e040388373021d02061cd8026807b00f428b407f821a02842de80a6801f167c0074075892a003a037c49b001d017e2cb800e80b317840074055835a003a026c5ab001d00f62d3800e803f020c00f403783b2026200cc04d0031009e01381410d26005434a80dd0242100c01e4027804e017c34d869d00ea0052013c02701ba1a640494027809601fc06f8001004e1d741468059006d009e025807f01be000404080c3001a036c06383550ae2225c3f18027019201bc01b402780160be414b84bd0025000602a8091004e000401240278d221a3c346802700bd02460a081210d2a1a4c013c0dd15160052000c055009601fc00080150d361a6402f80dd2442047c048805b1e8e02942db81f5010203248e9800f0186009c062811d00ed009e2db80a502da13e493781350f3e19fa000c04b00fe0154013907b0102037434e805f041e4484060838b058e032405a83ed015a000400740ad8212225c3f1909506de031a03ad07b01b900de0078037019201d441d87eb200a02b203ac07501bf0094348868d00be024e082801480eb06ec06483ed0ada03a41498075058e024c342407581920fb403a8141078a1fac44e80df01c61cfc2e08081004e062400a869901b9038e38087370269037e1f6928923161c0405a87470b1d01d606485850dc21a5434980750242037400a8a8b00aa00dc1f6856d01d2006c062858d220a120434180938d3e024c05640c38b76170400340ad801a031a054c1110f6501b600680de80d30e6c0b24067805a01a2028c2030195012e3ee80f6808f001402f403d80060142011c6990029002e02580230036003405680230eea004453a935501ea00f400e81190026002c24e401d91d2011a005d355003a106400580a8807b008c3ba8a750186004417c818d06ca0d541e8868905de0264033402386ca008c07c803d0029010e34680248047008c02180e300da1f42071c04b0542030c481804306d60dcc09380e70d0a0f1c9aa84b3066e42cc0a140e1800601a2061c2d9009502b644280ad0eba04b485b40ada1821dfa021c043001a4d241aa809c808702b402183db0186086407183cf0611012e01280f90095030e7f5807704161ea4070879e808702b43ae911d0c0a183402186fc815b00341fe83fb0d8a1bea042c6990159012e3468014804b003406180030736012c0168084800b00140124107800a041a091c0052751013e002804e81df00140774037800a00da039c00500e50176002805c816b001405a40b1800a02c2089c0050225035e00280d6824300140d240af800a02ba08dc00502f501160028044822f001411040f1800a03c202dc00500b5045600293ac821b001425d4039800a00e2085c00519e9040e0028c5881fb001464b40f3800a34b2074c00517d903960028cbe81bf001462140dd800a2f2a06cc005198903560028cd081a3001451d40cf800a2a12065c005148503260028bb6818f00145d240c5800a2f72061c00518fd02fe0028b0c8177001459140b9800a2daa05bc00516fd02ce0028b8e815b001467540ab800a32e2053c0051a8502860028d7e813f00146434097800a3472044c00516a5021e0028c9280ff0014612407d800a2d3203dc00514d101e60028ade80d7001454c4069800a2baa032c00516e501860028afa80bf001459c4057800a2a9a02ac00514b101460028abe8097001458e403f800a29ea01ac00514c500c60028af48057001453c4029814a3d1c2db83e327ca42e41564007a296003a002c0070e36005483d80050d3a00ac014803e8057014c014800d0176001c38d80150c760d94015907b021900ae38d8007002a41ec014802d00a900a6003871b01320052003c71b0062003403b8007017600d42be811b0eae0f8c0158365024600a41c0402b801a00d4003871b00550106376838d05ae045c090878680631a6c018803f801a4b0a018c05f06ee001c38d8693000601dca218030807b1a6405140298b620834a3480df04aa0f848ad879500521f32000c5850002084a019c03d00f900c6035810a805701dc10685b1005500be03b820d0b6200541bb807700574cec09b4025801a) (ReplayFast.packedGroup 5 0x10006007a000c7e70001000e000802d0006020c3f381328003001404c8000800b00040028b33001100060058001000e003400a86990016028a006c005003600340278077000600b41b2812b02aa02ec03c80b1001e00f4415854301de1fec05f400f800a006c030856d01a1002e0088004800f0014008801c800b00140038003001201cc01b80150d3200ba004c00300861a740174007800a0084003907b002a1a34012869b00720024032800b001e004c0658089016601742b68075038d004e34d8841008d003e004907b002a1a6c0058089016602e40038065016e03b4019400ba0f6005434d80090172001c03280b30072002c05b80150d36008c0658051015201b2005d07b002a1a6c00480390c56011a004c039000e41ec00a868d004a002c00480ab002601ec007800b01fa02ac3888087017a046c0918203118e02a408a8363004d004e0439221270202f408d816d00e90026003907b002a1a34012800d002e00240098019006a033c035803f01da00aa00cc0d31231004e00b800900b600e483d80150d1a00940138069002601da00bc039001f06245b680fe801300e4005800d022a001c027907b002a0024007812f012e171410188c7000603ec016819a801f013c27b800f0142151400b807f0629005e346802500ea019c838841f0ee602d2007c68d004a15b403a810700ce41c4076841f016a18740018101017e044401680268013002c08a804f20f6005434680250216029c0798103039a002403a801920e2022c05a88ed0c3a067c089800f0b76246a009c5b71e8e029408f80d30082474c0de808f0051001e0028007027a00b4013800d000a0d2c003c00d0096001c04f8003017600b40404007a0f600543468025008a005c0c4800d0096002c1fe8115013602d40318013007600c40048007009201643bf86bb05a60ce2018c0b520f6005430e8003017e04940184013a0f600543468025008a0034025800b022a026c05a80630c3a00b41aa8ccf25ae1bec396869f2316225c4398013009301d4003861b0125011683d80150d36010e001804500ad00a60149381056e498419e879a807301cc002c697007200143708055004d00e634980150d2a00e4013802d1276038201cc693002a4bbc0a5402180a6012c098401d8096013200cc0090989004e27c80fa801703e400a80430026002c01091190d72051c3bf801d05f1004e006801900264d54010803905b20f6c02f921f05060124154405f803208b40094019802600e49a482f88027008407c803900320b641ed801322320f5c272837300de063417c8129024e48e47a6814501d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35088 : (runProg 6 (evenMask 217) (s35088,get4 s35088 0) p35088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h89 h96 h100 h104 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s35088 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z771,Z4873,Z771,Z771⟩,⟨(R (R Z1604 u79 79) u96 96),Z5399,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2479 u64 64),Z6900,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z188,Z3859,Z188,Z188⟩,⟨Z958,Z5038,Z958,Z958⟩,⟨Z1871,Z5505,Z1871,Z1871⟩,⟨Z2761,Z7266,Z2761,Z2761⟩⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4334,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨Z1116,Z5168,Z1116,Z1116⟩,⟨Z2145,Z5770,Z2145,Z2145⟩,⟨(R u57 Z2940 57),Z7781,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z573,Z4753,Z573,Z573⟩,⟨(R (R Z1340 u92 92) u122 122),Z5299,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u100 Z2288 100),Z5854,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4892,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,Z5415,Z1720,Z1720⟩,⟨(R u57 Z2516 57),Z7044,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z291,Z3967,Z291,Z291⟩,⟨Z982,Z5066,Z982,Z982⟩,⟨(R Z1921 u69 69),Z5568,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2826,Z7369,Z2826,Z2826⟩⟩,⟨⟨Z477,Z4570,Z477,Z477⟩,⟨(R u7 Z1148 7),Z5191,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z5791,Z2194,Z2194⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7824 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z609,Z4781,Z609,Z609⟩,⟨(R u28 Z1398 28),Z5323,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2346 u105 105) u125 125),Z5872,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z4933,Z894,Z894⟩,⟨Z1755,Z5461,Z1755,Z1755⟩,⟨Z2613,Z7141,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z4082,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5087,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5719,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2858,Z7483,Z2858,Z2858⟩⟩,⟨⟨Z493,Z4654,Z493,Z493⟩,⟨Z1195,Z5212,Z1195,Z1195⟩,⟨(R (R Z2241 u105 105) u123 123),Z5815,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z657,Z4802,Z657,Z657⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z5366,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2404,Z6780,Z2404,Z2404⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z4962,Z913,Z913⟩,⟨(R u100 Z1797 100),Z5485,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2675,Z7184,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z361 71),Z4253,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1070 u69 69),Z5114,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2016 71),Z5747,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,Z7604,Z2878,Z2878⟩⟩,⟨⟨Z546,Z4714,Z546,Z546⟩,⟨(R Z1233 u96 96),Z5265,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2272,Z5835,Z2272,Z2272⟩,Z3317⟩,⟨⟨Z701,Z4853,Z701,Z701⟩,⟨(R u126 Z1545 126),Z5382,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2438,(R Z6879 u116 116),Z2438,Z2438⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z780,Z4877,Z780,Z780⟩,⟨(R u32 Z1614 32),Z5403,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2487,Z6921,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z967,Z5043,Z967,Z967⟩,⟨Z1897,Z5534,Z1897,Z1897⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),(R Z7288 u116 116),(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩⟩,⟨⟨Z452,Z4351,Z452,Z452⟩,⟨(R Z1126 u118 118),Z5173,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2160 u58 58),Z5775,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3020 57),(R (R Z7789 u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z581,Z4761,Z581,Z581⟩,⟨(R u28 Z1349 28),Z5307,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5858,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u89 (R u65 Z845 65) 89),Z4898,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R u100 Z1739 100),Z5421,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2560,Z7064,Z2560,Z2560⟩⟩,⟨⟨(R Z295 u69 69),Z3986,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z986,Z5073,Z986,Z986⟩,⟨Z1925,Z5574,Z1925,Z1925⟩,⟨Z2836,Z7414,Z2836,Z2836⟩⟩,⟨⟨Z481,Z4586,Z481,Z481⟩,⟨(R u71 Z1163 71),Z5198,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2206,Z5797,Z2206,Z2206⟩,⟨(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123),(R (R Z7846 u104 104) u116 116),(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123),(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123)⟩⟩,⟨⟨Z631,Z4788,Z631,Z631⟩,⟨(R u28 Z1404 28),Z5330,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2382 126),(R Z6726 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z901,Z4941,Z901,Z901⟩,⟨Z1763,Z5467,Z1763,Z1763⟩,⟨Z2632,Z7149,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z4106,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1032,Z5093,Z1032,Z1032⟩,⟨(R (R Z1976 u104 104) u118 118),Z5730,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2863,Z7492,Z2863,Z2863⟩⟩,⟨⟨Z517,Z4666,Z517,Z517⟩,⟨Z1201,Z5218,Z1201,Z1201⟩,⟨Z2246,Z5820,Z2246,Z2246⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4806,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1475,Z5370,Z1475,Z1475⟩,⟨Z2412,Z6790,Z2412,Z2412⟩,Z3525⟩⟩,⟨⟨⟨Z162,Z3823,Z162,Z162⟩,⟨Z917,Z4977,Z917,Z917⟩,⟨Z1808,Z5490,Z1808,Z1808⟩,⟨Z2684,Z7198,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z366 71),Z4270,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1075 u69 69),Z5145,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2022 71),Z5751,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2884,(R Z7658 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u28 Z552 28),Z4733,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 (R u89 Z1271 89) 121),Z5271,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R u100 Z2276 100),Z5840,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3326⟩,⟨⟨(R u7 Z707 7),Z4860,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1554 32),Z5386,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2450 u79 79),Z6887,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z802,Z4884,Z802,Z802⟩,⟨(R u1 Z1663 1),Z5407,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u104 104),Z6935,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z973,Z5051,Z973,Z973⟩,⟨Z1902,Z5547,Z1902,Z1902⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7300,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z459,Z4403,Z459,Z459⟩,⟨(R u7 Z1132 7),Z5179,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z5781,Z2177,Z2177⟩,⟨(R u57 Z3030 57),Z7793,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z590,Z4767,Z590,Z590⟩,⟨(R u89 Z1378 89),Z5313,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨(R Z2321 u61 61),Z5862,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z4903,Z864,Z864⟩,⟨Z1744,Z5425,Z1744,Z1744⟩,⟨(R u54 Z2573 54),Z7078,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z304 7),Z4014,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z990 28),Z5079,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1931,Z5581,Z1931,Z1931⟩,⟨Z2850,Z7457,Z2850,Z2850⟩⟩,⟨⟨Z485,Z4603,Z485,Z485⟩,⟨(R u71 Z1171 71),Z5202,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2220,Z5804,Z2220,Z2220⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4792,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u28 Z1409 28),Z5335,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2390 126),Z6744,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z905,Z4946,Z905,Z905⟩,⟨(R Z1788 u36 36),Z5473,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2661 u113 113) u116 116) u123 123),(R Z7158 u104 104),(R (R (R Z2661 u113 113) u116 116) u123 123),(R (R (R Z2661 u113 113) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z335 7),Z4162,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1051,Z5097,Z1051,Z1051⟩,⟨(R u7 Z1986 7),Z5736,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2868,Z7536,Z2868,Z2868⟩⟩,⟨⟨Z523,Z4686,Z523,Z523⟩,⟨Z1215,Z5229,Z1215,Z1215⟩,⟨Z2254,Z5826,Z2254,Z2254⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z685,Z4810,Z685,Z685⟩,⟨(R u89 Z1485 89),Z5374,(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨Z2426,Z6852,Z2426,Z2426⟩,Z3550⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3833,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z941,Z5010,Z941,Z941⟩,⟨(R u100 Z1853 100),Z5496,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2691 u36 36),Z7220,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z4290,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,Z5153,Z1082,Z1082⟩,⟨(R Z2053 u36 36),Z5757,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u54 Z2894 54),Z7769,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u28 Z556 28),Z4741,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 (R u89 Z1279 89) 121),Z5282,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨Z2280,Z5845,Z2280,Z2280⟩,Z3352⟩,⟨⟨(R u7 Z716 7),Z4864,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1566,Z5390,Z1566,Z1566⟩,⟨Z2454,Z6892,Z2454,Z2454⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z808 u79 79) u96 96),Z4888,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1692 65),Z5411,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u104 104),(R Z7007 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,⟨Z977,Z5056,Z977,Z977⟩,⟨Z1911,Z5558,Z1911,Z1911⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7339,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z470,Z4546,Z470,Z470⟩,⟨(R u7 Z1141 7),Z5185,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2186 u105 105) u122 122),Z5786,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨(R u57 Z3034 57),(R Z7809 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z596 u92 92),Z4774,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1392 u92 92) u123 123),Z5319,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2336,Z5868,Z2336,Z2336⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z887,Z4918,Z887,Z887⟩,⟨(R u100 Z1751 100),Z5429,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),Z7124,(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),Z4042,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1008,Z5083,Z1008,Z1008⟩,⟨Z1955,Z5586,Z1955,Z1955⟩,⟨Z2854,Z7464,Z2854,Z2854⟩⟩,⟨⟨Z489,Z4631,Z489,Z489⟩,⟨Z1177,Z5206,Z1177,Z1177⟩,⟨(R (R Z2236 u105 105) u123 123),Z5810,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3231⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4796,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5339,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2396,Z6761,Z2396,Z2396⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3795,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z4950,Z909,Z909⟩,⟨(R u100 Z1792 100),Z5479,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2668,Z7167,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z341 7),Z4194,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1058,Z5101,Z1058,Z1058⟩,⟨(R u7 Z1993 7),Z5741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2874,Z7597,Z2874,Z2874⟩⟩,⟨⟨(R Z541 u79 79),Z4699,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1227,Z5259,Z1227,Z1227⟩,⟨(R Z2267 u36 36),Z5831,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u126 Z3301 126)⟩,⟨⟨Z695,Z4820,Z695,Z695⟩,⟨(R u126 Z1533 126),Z5378,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2430,(R Z6858 u104 104),Z2430,Z2430⟩,Z3566⟩⟩,⟨⟨⟨Z184,Z3840,Z184,Z184⟩,⟨Z947,Z5019,Z947,Z947⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5501,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u54 Z2729 54),Z7261,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1107,Z5162,Z1107,Z1107⟩,⟨(R u57 Z2089 57),Z5764,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2926 u116 116) u118 118),Z7775,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u28 Z562 28),Z4748,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),Z5290,(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R (R Z1313 u25 25) u30 30) u58 58)⟩,⟨Z2284,Z5849,Z2284,Z2284⟩,Z3359⟩,⟨⟨(R u7 Z723 7),Z4868,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1597,Z5395,Z1597,Z1597⟩,⟨Z2472,(R Z6896 u104 104),Z2472,Z2472⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z774 32),Z4874,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1605 u79 79),Z5400,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6909,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,Z5039,Z961,Z961⟩,⟨Z1879,Z5506,Z1879,Z1879⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z7267 u104 104),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4342,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨Z1119,Z5169,Z1119,Z1119⟩,⟨Z2151,Z5771,Z2151,Z2151⟩,⟨(R u57 Z2945 57),Z7783,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z574,Z4757,Z574,Z574⟩,⟨Z1341,Z5300,Z1341,Z1341⟩,⟨Z2291,Z5855,Z2291,Z2291⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4893,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z5416,Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z7049,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z292,Z3974,Z292,Z292⟩,⟨Z983,Z5067,Z983,Z983⟩,⟨(R Z1922 u69 69),Z5569,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2827,(R Z7388 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z478,Z4571,Z478,Z478⟩,⟨(R u7 Z1149 7),Z5192,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z5793,Z2196,Z2196⟩,⟨(R (R (R Z3118 u116 116) u122 122) u123 123),Z7827,(R (R (R Z3118 u116 116) u122 122) u123 123),(R (R (R Z3118 u116 116) u122 122) u123 123)⟩⟩,⟨⟨Z620,Z4782,Z620,Z620⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5324,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2347 u105 105) u125 125),Z6713,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3755,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,Z4935,Z895,Z895⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨Z2619,(R Z7143 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z321 71),Z4086,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5088,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5721,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2859,(R Z7484 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z503,Z4655,Z503,Z503⟩,⟨(R u32 Z1197 32),Z5214,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2242,Z5816,Z2242,Z2242⟩,Z3245⟩,⟨⟨Z663,Z4803,Z663,Z663⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z5367,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2406,Z6784,Z2406,Z2406⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z914,Z4964,Z914,Z914⟩,⟨(R u100 Z1799 100),Z5486,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2677,Z7189,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z362 71),Z4254,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1072 u69 69),Z5140,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2018 71),Z5748,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u54 Z2879 54),Z7614,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z547,Z4718,Z547,Z547⟩,⟨(R u121 (R u89 Z1265 89) 121),Z5266,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R u100 Z2273 100),Z5836,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3318⟩,⟨⟨Z702,Z4856,Z702,Z702⟩,⟨(R u126 Z1546 126),Z5383,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2439,Z6884,Z2439,Z2439⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z795,Z4881,Z795,Z795⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5404,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2490,Z6923,Z2490,Z2490⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z968,Z5044,Z968,Z968⟩,⟨Z1898,Z5539,Z1898,Z1898⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7294,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z453,Z4354,Z453,Z453⟩,⟨(R Z1127 u118 118),Z5175,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5776,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R Z7790 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z583,Z4762,Z583,Z583⟩,⟨Z1358,Z5308,Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z5859,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3390⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3718,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),Z4899,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1740 100),Z5422,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u54 Z2561 54),Z7071,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R Z296 u69 69),Z3987,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z987 28),Z5074,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u54 Z1927 54),Z5575,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2839,Z7435,Z2839,Z2839⟩⟩,⟨⟨Z482,Z4590,Z482,Z482⟩,⟨(R u71 Z1165 71),Z5199,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z5799,Z2207,Z2207⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R Z7849 u116 116),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z632,Z4789,Z632,Z632⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5332,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u126 Z2384 126),Z6731,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z902,Z4942,Z902,Z902⟩,⟨Z1765,Z5469,Z1765,Z1765⟩,⟨Z2635,Z7151,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z332 71),Z4114,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1044,Z5094,Z1044,Z1044⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨Z2864,(R Z7499 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z518,Z4670,Z518,Z518⟩,⟨Z1205,Z5219,Z1205,Z1205⟩,⟨Z2248,Z5821,Z2248,Z2248⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4807,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1476,Z5371,Z1476,Z1476⟩,⟨Z2413,(R Z6791 u116 116),Z2413,Z2413⟩,Z3545⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3824,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z926,Z4978,Z926,Z926⟩,⟨Z1817,Z5492,Z1817,Z1817⟩,⟨(R Z2687 u36 36),Z7199,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u71 Z368 71),Z4274,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,Z5146,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5752,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2885,Z7659,Z2885,Z2885⟩⟩,⟨⟨Z553,Z4735,Z553,Z553⟩,⟨(R u121 (R u89 Z1274 89) 121),Z5275,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨(R u100 Z2277 100),Z5841,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3328⟩,⟨⟨(R u7 Z710 7),Z4861,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 Z1556 32),Z5387,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2451 u79 79),Z6888,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z805 u79 79) u96 96),Z4885,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u1 Z1666 1),Z5408,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2502 u104 104),Z6937,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨Z974,Z5052,Z974,Z974⟩,⟨Z1903,Z5549,Z1903,Z1903⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7303,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z460,Z4414,Z460,Z460⟩,⟨(R u7 Z1135 7),Z5180,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z5783,Z2180,Z2180⟩,⟨(R u57 Z3031 57),(R Z7794 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z593 u92 92),Z4768,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u89 Z1379 89),Z5316,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2323,Z5864,Z2323,Z2323⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,Z4905,Z877,Z877⟩,⟨Z1746,Z5426,Z1746,Z1746⟩,⟨Z2576,Z7079,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z305 7),Z4022,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z997,Z5080,Z997,Z997⟩,⟨(R u54 Z1936 54),Z5582,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2851,(R Z7459 u116 116),Z2851,Z2851⟩⟩,⟨⟨Z486,Z4606,Z486,Z486⟩,⟨(R u71 Z1172 71),Z5203,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2222,Z5805,Z2222,Z2222⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4793,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u28 Z1410 28),Z5336,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2391 126),Z6749,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3491⟩⟩,⟨⟨⟨Z87,Z3776,Z87,Z87⟩,⟨Z906,Z4947,Z906,Z906⟩,⟨(R Z1789 u36 36),Z5475,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2663 u113 113) u116 116) u123 123),Z7159,(R (R (R Z2663 u113 113) u116 116) u123 123),(R (R (R Z2663 u113 113) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z338 7),Z4170,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1053,Z5098,Z1053,Z1053⟩,⟨(R u7 Z1987 7),Z5738,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2869,(R Z7537 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z529,Z4687,Z529,Z529⟩,⟨Z1220,Z5233,Z1220,Z1220⟩,⟨Z2255,Z5827,Z2255,Z2255⟩,(R u126 Z3291 126)⟩,⟨⟨Z689,Z4811,Z689,Z689⟩,⟨Z1487,Z5375,Z1487,Z1487⟩,⟨Z2427,(R Z6854 u116 116),Z2427,Z2427⟩,Z3551⟩⟩,⟨⟨⟨Z181,Z3835,Z181,Z181⟩,⟨Z942,Z5013,Z942,Z942⟩,⟨(R u100 Z1859 100),Z5497,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2692 u36 36),Z7223,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u1 Z392 1),Z4295,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1103,Z5154,Z1103,Z1103⟩,⟨(R Z2055 u36 36),Z5758,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2897,Z7772,Z2897,Z2897⟩⟩,⟨⟨Z557,Z4744,Z557,Z557⟩,⟨(R u121 (R u89 Z1280 89) 121),Z5283,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨Z2281,Z5846,Z2281,Z2281⟩,Z3353⟩,⟨⟨(R u7 Z719 7),Z4865,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,Z5391,Z1579,Z1579⟩,⟨Z2459,Z6893,Z2459,Z2459⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z809 u79 79) u96 96),Z4889,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1698 65),Z5412,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u104 104),Z7031,(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨Z288,Z3885,Z288,Z288⟩,⟨(R u28 Z978 28),Z5057,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1914,Z5562,Z1914,Z1914⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7349,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z472,Z4554,Z472,Z472⟩,⟨(R u7 Z1143 7),Z5187,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2187 u105 105) u122 122),Z5787,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3071,Z7812,Z3071,Z3071⟩⟩,⟨⟨(R Z597 u92 92),Z4777,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5320,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2342 u105 105) u125 125),Z5869,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z888,Z4919,Z888,Z888⟩,⟨(R u100 Z1752 100),Z5456,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z7137,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z4046,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1017 u92 92),Z5084,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1957,Z5711,Z1957,Z1957⟩,⟨Z2855,Z7465,Z2855,Z2855⟩⟩,⟨⟨Z490,Z4642,Z490,Z490⟩,⟨Z1182,Z5207,Z1182,Z1182⟩,⟨(R (R Z2238 u105 105) u123 123),Z5811,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z652,Z4797,Z652,Z652⟩,⟨(R u28 Z1414 28),Z5363,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2401,(R Z6762 u116 116),Z2401,Z2401⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3799,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,Z4952,Z910,Z910⟩,⟨(R u100 Z1793 100),Z5480,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2670,Z7169,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z342 7),Z4226,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1062,Z5108,Z1062,Z1062⟩,⟨(R u7 Z1995 7),Z5742,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2875,Z7601,Z2875,Z2875⟩⟩,⟨⟨Z543,Z4702,Z543,Z543⟩,⟨(R Z1229 u96 96),Z5261,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2269,Z5832,Z2269,Z2269⟩,(R u126 Z3302 126)⟩,⟨⟨Z696,Z4824,Z696,Z696⟩,⟨(R u126 Z1535 126),Z5379,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2432,Z6866,Z2432,Z2432⟩,Z3569⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3841,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z948,Z5027,Z948,Z948⟩,⟨(R (R u100 Z1868 100) u116 116),Z5502,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2735,Z7262,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z418 65),Z4310,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1108,Z5163,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z5766,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),Z7778,(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u28 Z563 28),Z4749,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u89 Z1319 89),Z5292,(R u89 Z1319 89),(R u89 Z1319 89)⟩,⟨(R u100 Z2285 100),Z5850,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3372⟩,⟨⟨(R u7 Z725 7),Z4869,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5396,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6897,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z777 32),Z4875,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5401,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2484,Z6911,Z2484,Z2484⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z964,Z5040,Z964,Z964⟩,⟨Z1885,Z5507,Z1885,Z1885⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),(R Z7278 u104 104),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4346,Z440,Z440⟩,⟨(R Z1124 u118 118),Z5170,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5772,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z7787 u104 104),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨Z577,Z4758,Z577,Z577⟩,⟨(R u28 Z1346 28),Z5301,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2295,Z5856,Z2295,Z2295⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4895,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1732,Z5417,Z1732,Z1732⟩,⟨(R u57 Z2521 57),Z7050,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z293,Z3979,Z293,Z293⟩,⟨(R u28 Z984 28),Z5070,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1923 u69 69),Z5570,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2830,Z7392,Z2830,Z2830⟩⟩,⟨⟨Z479,Z4574,Z479,Z479⟩,⟨(R u71 Z1158 71),Z5193,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z5794,Z2198,Z2198⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123),(R Z7828 u116 116),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123)⟩⟩,⟨⟨Z621,Z4784,Z621,Z621⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5325,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u126 Z2377 126),Z6723,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,Z4937,Z897,Z897⟩,⟨Z1757,Z5464,Z1757,Z1757⟩,⟨Z2620,Z7144,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),Z4098,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5091,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5723,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2860,(R Z7486 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z514,Z4658,Z514,Z514⟩,⟨Z1198,Z5215,Z1198,Z1198⟩,⟨Z2243,Z5817,Z2243,Z2243⟩,Z3246⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4804,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5368,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2407,Z6786,Z2407,Z2407⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3821,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,Z4965,Z915,Z915⟩,⟨Z1803,Z5487,Z1803,Z1803⟩,⟨Z2679,Z7193,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z363 71),Z4255,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1073 u69 69),Z5142,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2019 71),Z5749,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u54 Z2881 54),(R Z7624 u104 104),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u28 Z549 28),Z4722,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5267,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨Z2274,Z5837,Z2274,Z2274⟩,Z3321⟩,⟨⟨Z703,Z4857,Z703,Z703⟩,⟨(R Z1547 u96 96),Z5384,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2444,Z6885,Z2444,Z2444⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z797,Z4882,Z797,Z797⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5405,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2493,Z6926,Z2493,Z2493⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z969,Z5045,Z969,Z969⟩,⟨Z1899,Z5540,Z1899,Z1899⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7296,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z456,Z4362,Z456,Z456⟩,⟨(R Z1128 u118 118),Z5176,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5777,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z7791,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z585,Z4765,Z585,Z585⟩,⟨Z1361,Z5310,Z1361,Z1361⟩,⟨(R (R Z2319 u46 46) u61 61),Z5860,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3413⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R u89 (R u65 Z851 65) 89),Z4901,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R u100 Z1741 100),Z5423,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u54 Z2566 54),Z7073,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R Z297 u69 69),Z3990,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u28 Z988 28),Z5077,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1928,Z5576,Z1928,Z1928⟩,⟨Z2848,Z7440,Z2848,Z2848⟩⟩,⟨⟨Z483,Z4594,Z483,Z483⟩,⟨(R u71 Z1167 71),Z5200,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,Z5800,Z2210,Z2210⟩,(R u126 Z3202 126)⟩,⟨⟨Z635,Z4790,Z635,Z635⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5333,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u126 Z2386 126),Z6733,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z903,Z4944,Z903,Z903⟩,⟨Z1779,Z5471,Z1779,Z1779⟩,⟨Z2658,Z7154,Z2658,Z2658⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4126,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1046,Z5095,Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z5732,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2865,Z7532,Z2865,Z2865⟩⟩,⟨⟨Z519,Z4675,Z519,Z519⟩,⟨Z1209,Z5220,Z1209,Z1209⟩,⟨Z2249,Z5824,Z2249,Z2249⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z679,Z4808,Z679,Z679⟩,⟨(R u89 Z1479 89),Z5372,(R u89 Z1479 89),(R u89 Z1479 89)⟩,⟨Z2415,Z6809,Z2415,Z2415⟩,Z3546⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3825,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z938,Z5006,Z938,Z938⟩,⟨(R u100 Z1846 100),Z5494,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2689 u36 36),(R Z7200 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R Z386 u104 104),Z4278,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1077,Z5148,Z1077,Z1077⟩,⟨Z2044,Z5754,Z2044,Z2044⟩,⟨Z2888,Z7701,Z2888,Z2888⟩⟩,⟨⟨(R u28 Z554 28),Z4736,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 (R u89 Z1276 89) 121),Z5279,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2278,Z5842,Z2278,Z2278⟩,Z3337⟩,⟨⟨(R u7 Z713 7),Z4862,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1557 32),Z5388,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2452 u79 79),Z6889,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u79 79),Z4886,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u1 Z1672 1),Z5409,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2503,Z7003,Z2503,Z2503⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨(R u28 Z975 28),Z5054,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1905,Z5550,Z1905,Z1905⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7305 u116 116),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z461,Z4418,Z461,Z461⟩,⟨(R u7 Z1137 7),Z5181,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2183 u105 105) u122 122),Z5784,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨(R u57 Z3032 57),Z7795,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z594,Z4769,Z594,Z594⟩,⟨(R u89 Z1381 89),Z5317,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2325,Z5866,Z2325,Z2325⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z879,Z4906,Z879,Z879⟩,⟨(R u100 Z1749 100),Z5427,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u54 Z2579 54),Z7103,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z306 7),Z4030,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z999,Z5081,Z999,Z999⟩,⟨Z1937,Z5584,Z1937,Z1937⟩,⟨Z2852,Z7460,Z2852,Z2852⟩⟩,⟨⟨Z487,Z4614,Z487,Z487⟩,⟨(R u71 Z1174 71),Z5204,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2224,Z5806,Z2224,Z2224⟩,Z3211⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4794,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5337,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u126 Z2393 126),Z6755,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨Z907,Z4948,Z907,Z907⟩,⟨(R Z1790 u36 36),Z5476,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7163 u104 104),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),Z4171,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1054,Z5099,Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z5739,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2872,Z7538,Z2872,Z2872⟩⟩,⟨⟨Z535,Z4694,Z535,Z535⟩,⟨Z1221,Z5234,Z1221,Z1221⟩,⟨Z2258,Z5828,Z2258,Z2258⟩,(R u126 Z3292 126)⟩,⟨⟨Z691,Z4812,Z691,Z691⟩,⟨(R u89 Z1490 89),Z5376,(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨Z2428,Z6855,Z2428,Z2428⟩,Z3563⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3837,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z943,Z5015,Z943,Z943⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5498,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2719,Z7257,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z398 1),Z4298,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1104,Z5155,Z1104,Z1104⟩,⟨(R Z2056 u36 36),Z5759,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2913,Z7773,Z2913,Z2913⟩⟩,⟨⟨(R u28 Z558 28),Z4745,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u89 Z1282 89),Z5286,(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨(R u100 Z2282 100),Z5847,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3355⟩,⟨⟨(R u7 Z720 7),Z4866,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,Z5393,Z1592,Z1592⟩,⟨Z2461,Z6894,Z2461,Z2461⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4890,Z811,Z811⟩,⟨(R (R Z1706 u105 105) u113 113),Z5413,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u57 Z2509 57),(R Z7032 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨(R u28 Z979 28),Z5058,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1919 u69 69),Z5564,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7366,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z473,Z4562,Z473,Z473⟩,⟨(R u7 Z1145 7),Z5188,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2188 u122 122),Z5788,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u28 Z3080 28),(R Z7815 u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z598 u92 92),Z4778,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1396 28),Z5321,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2344 u105 105) u125 125),Z5870,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z891,Z4922,Z891,Z891⟩,⟨(R u100 Z1753 100),Z5458,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z7139,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z4058,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5085,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1959,Z5713,Z1959,Z1959⟩,⟨Z2856,(R Z7479 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z491,Z4646,Z491,Z491⟩,⟨(R u32 Z1193 32),Z5208,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2239 u105 105) u123 123),Z5812,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z653,Z4798,Z653,Z653⟩,⟨Z1447,Z5364,Z1447,Z1447⟩,⟨Z2402,Z6764,Z2402,Z2402⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3800,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z4958,Z911,Z911⟩,⟨(R u100 Z1794 100),Z5482,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2671,Z7173,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z343 7),Z4235,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1064,Z5112,Z1064,Z1064⟩,⟨(R u7 Z1996 7),Z5744,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2876,Z7602,Z2876,Z2876⟩⟩,⟨⟨(R Z544 u79 79),Z4703,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1231,Z5262,Z1231,Z1231⟩,⟨(R u100 Z2270 100),Z5833,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3304 126)⟩,⟨⟨Z699,Z4825,Z699,Z699⟩,⟨(R u126 Z1536 126),Z5380,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2433,(R Z6869 u104 104),Z2433,Z2433⟩,Z3570⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3854,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z950,Z5032,Z950,Z950⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5503,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2738,(R Z7263 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4311,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨Z1113,Z5164,Z1113,Z1113⟩,⟨(R u57 Z2099 57),Z5768,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2928 u104 104) u118 118),Z7779,(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩⟩,⟨⟨(R u28 Z565 28),Z4751,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u89 Z1320 89),Z5294,(R u89 Z1320 89),(R u89 Z1320 89)⟩,⟨(R u100 Z2286 100),Z5851,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3373⟩,⟨⟨Z758,Z4870,Z758,Z758⟩,⟨(R (R Z1602 u79 79) u96 96),Z5397,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6898,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z778 32),Z4876,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5402,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2486,(R Z6912 u104 104),Z2486,Z2486⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z966,Z5042,Z966,Z966⟩,⟨Z1894,Z5508,Z1894,Z1894⟩,⟨(R (R Z2769 u118 118) u125 125),Z7287,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z450,Z4350,Z450,Z450⟩,⟨(R Z1125 u118 118),Z5171,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5774,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),(R Z7788 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z579,Z4759,Z579,Z579⟩,⟨(R u28 Z1347 28),Z5305,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,Z5857,Z2310,Z2310⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4896,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u36 36),Z5420,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2522 57),Z7059,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z294 u69 69),Z3985,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z985 28),Z5071,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1924,Z5573,Z1924,Z1924⟩,⟨Z2832,Z7407,Z2832,Z2832⟩⟩,⟨⟨Z480,Z4582,Z480,Z480⟩,⟨(R u71 Z1161 71),Z5197,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2200,Z5796,Z2200,Z2200⟩,⟨(R (R (R Z3120 u92 92) u122 122) u123 123),(R (R Z7844 u104 104) u116 116),(R (R (R Z3120 u92 92) u122 122) u123 123),(R (R (R Z3120 u92 92) u122 122) u123 123)⟩⟩,⟨⟨Z625,Z4785,Z625,Z625⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5326,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u126 Z2380 126),Z6725,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z899,Z4938,Z899,Z899⟩,⟨Z1758,Z5466,Z1758,Z1758⟩,⟨Z2623,Z7148,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z328 71),Z4103,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1023,Z5092,Z1023,Z1023⟩,⟨(R Z1975 u118 118),Z5724,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2862,Z7487,Z2862,Z2862⟩⟩,⟨⟨Z515,Z4662,Z515,Z515⟩,⟨(R u32 Z1200 32),Z5216,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2245,Z5818,Z2245,Z2245⟩,Z3257⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4805,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z5369,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2411,Z6789,Z2411,Z2411⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3822,Z141,Z141⟩,⟨Z916,Z4969,Z916,Z916⟩,⟨Z1805,Z5488,Z1805,Z1805⟩,⟨Z2681,Z7195,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z365 71),Z4258,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1074 u69 69),Z5144,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2021 71),Z5750,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u54 Z2882 54),Z7627,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z551,Z4730,Z551,Z551⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5270,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨Z2275,Z5839,Z2275,Z2275⟩,Z3322⟩,⟨⟨Z704,Z4859,Z704,Z704⟩,⟨Z1553,Z5385,Z1553,Z1553⟩,⟨(R Z2449 u79 79),Z6886,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,Z4883,Z799,Z799⟩,⟨Z1659,Z5406,Z1659,Z1659⟩,⟨Z2499,Z6928,Z2499,Z2499⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z970,Z5046,Z970,Z970⟩,⟨Z1900,Z5545,Z1900,Z1900⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7298,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z458,Z4366,Z458,Z458⟩,⟨Z1129,Z5178,Z1129,Z1129⟩,⟨Z2175,Z5778,Z2175,Z2175⟩,⟨(R u57 Z3029 57),(R Z7792 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z587,Z4766,Z587,Z587⟩,⟨(R Z1367 u25 25),Z5312,(R Z1367 u25 25),(R Z1367 u25 25)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5861,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u89 (R u65 Z854 65) 89),Z4902,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨Z1743,Z5424,Z1743,Z1743⟩,⟨(R u54 Z2572 54),(R Z7077 u104 104),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R Z298 u69 69),Z4010,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z989,Z5078,Z989,Z989⟩,⟨(R u54 Z1930 54),Z5580,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2849,(R Z7456 u104 104),Z2849,Z2849⟩⟩,⟨⟨Z484,Z4602,Z484,Z484⟩,⟨(R u71 Z1169 71),Z5201,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,Z5803,Z2212,Z2212⟩,(R u126 Z3203 126)⟩,⟨⟨Z644,Z4791,Z644,Z644⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5334,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u126 Z2388 126),Z6739,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z904,Z4945,Z904,Z904⟩,⟨(R Z1787 u36 36),Z5472,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2660 u113 113) u116 116) u123 123),Z7155,(R (R (R Z2660 u113 113) u116 116) u123 123),(R (R (R Z2660 u113 113) u116 116) u123 123)⟩⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,⟨Z1049,Z5096,Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z5734,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2866,Z7535,Z2866,Z2866⟩⟩,⟨⟨Z522,Z4685,Z522,Z522⟩,⟨Z1212,Z5221,Z1212,Z1212⟩,⟨Z2252,Z5825,Z2252,Z2252⟩,(R Z3261 u125 125)⟩,⟨⟨Z683,Z4809,Z683,Z683⟩,⟨(R u89 Z1484 89),Z5373,(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨Z2423,Z6848,Z2423,Z2423⟩,Z3547⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3830,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z940,Z5008,Z940,Z940⟩,⟨(R u100 Z1848 100),Z5495,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2690 u36 36),Z7201,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z387,Z4286,Z387,Z387⟩,⟨(R u54 Z1080 54),Z5150,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2052 u36 36),Z5755,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u54 Z2890 54),(R Z7728 u116 116),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z555,Z4737,Z555,Z555⟩,⟨(R u121 (R u89 Z1277 89) 121),Z5281,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨(R u100 Z2279 100),Z5844,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3351⟩,⟨⟨(R u7 Z714 7),Z4863,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1560 32),Z5389,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2453 u79 79),Z6890,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z807 u79 79) u96 96),Z4887,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u65 Z1689 65),Z5410,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u104 104),Z7005,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨Z976,Z5055,Z976,Z976⟩,⟨Z1909,Z5557,Z1909,Z1909⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7316,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z467,Z4535,Z467,Z467⟩,⟨(R u7 Z1139 7),Z5184,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u105 105) u122 122),Z5785,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨(R u57 Z3033 57),(R Z7796 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z595 u92 92),Z4773,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1384,Z5318,Z1384,Z1384⟩,⟨Z2330,Z5867,Z2330,Z2330⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z885,Z4914,Z885,Z885⟩,⟨(R u100 Z1750 100),Z5428,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2584 u58 58),Z7119,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z4031,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1002,Z5082,Z1002,Z1002⟩,⟨(R u54 Z1943 54),Z5585,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2853,(R Z7463 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z488,Z4618,Z488,Z488⟩,⟨(R u71 Z1175 71),Z5205,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,Z5809,Z2233,Z2233⟩,Z3228⟩,⟨⟨(R Z650 u69 69),Z4795,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5338,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u126 Z2394 126),Z6760,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3793,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,Z4949,Z908,Z908⟩,⟨Z1791,Z5477,Z1791,Z1791⟩,⟨Z2667,(R Z7164 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z340 7),Z4182,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1056,Z5100,Z1056,Z1056⟩,⟨(R u7 Z1992 7),Z5740,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2873,Z7543,Z2873,Z2873⟩⟩,⟨⟨(R Z540 u79 79),Z4695,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1224,Z5258,Z1224,Z1224⟩,⟨Z2261,Z5830,Z2261,Z2261⟩,(R u126 Z3293 126)⟩,⟨⟨Z692,Z4816,Z692,Z692⟩,⟨(R Z1497 u125 125),Z5377,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2429,Z6857,Z2429,Z2429⟩,Z3564⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3839,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z945,Z5017,Z945,Z945⟩,⟨(R (R u100 Z1866 100) u104 104),Z5499,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u54 Z2726 54),Z7258,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u1 Z402 1),Z4302,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1105,Z5158,Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z5762,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u118 118),(R Z7774 u116 116),(R (R (R Z2925 u104 104) u116 116) u118 118),(R (R (R Z2925 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u28 Z560 28),Z4747,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1288,Z5288,Z1288,Z1288⟩,⟨(R u100 Z2283 100),Z5848,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3357⟩,⟨⟨(R u7 Z722 7),Z4867,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,Z5394,Z1594,Z1594⟩,⟨Z2463,Z6895,Z2463,Z2463⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4891,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5414,Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z7038,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z290,Z3955,Z290,Z290⟩,⟨Z980,Z5062,Z980,Z980⟩,⟨(R Z1920 u69 69),Z5566,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2825,(R Z7368 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z476,Z4566,Z476,Z476⟩,⟨(R u7 Z1146 7),Z5190,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z5790,Z2189,Z2189⟩,⟨(R u28 Z3091 28),(R Z7817 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z599,Z4779,Z599,Z599⟩,⟨(R u28 Z1397 28),Z5322,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2345 u125 125),Z5871,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z892,Z4931,Z892,Z892⟩,⟨(R u100 Z1754 100),Z5460,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7140 u104 104),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4062,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1019 u116 116),Z5086,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1968,Z5715,Z1968,Z1968⟩,⟨Z2857,(R Z7480 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z492,Z4650,Z492,Z492⟩,⟨Z1194,Z5211,Z1194,Z1194⟩,⟨(R Z2240 u123 123),Z5814,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z654,Z4799,Z654,Z654⟩,⟨Z1461,Z5365,Z1461,Z1461⟩,⟨Z2403,Z6768,Z2403,Z2403⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z912,Z4960,Z912,Z912⟩,⟨(R u100 Z1796 100),Z5484,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2673,Z7177,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z344 7),Z4246,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1067,Z5113,Z1067,Z1067⟩,⟨(R u7 Z1997 7),Z5745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2877,(R Z7603 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R Z545 u79 79),Z4707,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1232 u96 96),Z5264,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2271,Z5834,Z2271,Z2271⟩,(R Z3315 u96 96)⟩,⟨⟨Z700,Z4849,Z700,Z700⟩,⟨(R u126 Z1544 126),Z5381,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2435,Z6878,Z2435,Z2435⟩,Z3575⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3858,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z952,Z5036,Z952,Z952⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5504,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R Z2745 u61 61),Z7264,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4330,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1114,Z5166,Z1114,Z1114⟩,⟨Z2136,Z5769,Z2136,Z2136⟩,⟨(R (R (R Z2930 u104 104) u116 116) u118 118),(R Z7780 u116 116),(R (R (R Z2930 u104 104) u116 116) u118 118),(R (R (R Z2930 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u28 Z566 28),Z4752,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u89 Z1322 89),Z5296,(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨Z2287,Z5852,Z2287,Z2287⟩,Z3375⟩,⟨⟨(R u32 Z770 32),Z4871,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5398,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6899 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35088 ok35088)
