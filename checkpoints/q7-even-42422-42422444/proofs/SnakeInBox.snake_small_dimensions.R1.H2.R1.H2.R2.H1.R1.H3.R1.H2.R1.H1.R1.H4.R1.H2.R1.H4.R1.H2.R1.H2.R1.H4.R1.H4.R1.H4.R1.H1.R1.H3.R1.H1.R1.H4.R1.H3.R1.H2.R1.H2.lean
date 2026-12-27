import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s28683 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 6040223784) (lf 125355399856260) (lf 125355399856260)) (node (lf 117111478853827) (lf 8486457149184428113996) (lf 117111478853827) (lf 117111478853827)) (node (lf 1630363545428901930) (lf 7969876226739257507860) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 106507) (lf 837764098019508268) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 94564040310828) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 5903588682303826657288) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007253) (lf 828750299346173984) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 116553870213131) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 126450683035700) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 7010528434717234380808) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490073) (lf 7453313361573549899818) (lf 3490073) (lf 3490073))) (node (node (lf 102265051635850) (lf 954848888546983964) (lf 102265051635850) (lf 102265051635850)) (node (lf 34638576050203) (lf 9150639005135377612858) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 7010555458514021908492) (lf 15504023779) (lf 15504023779)) (lf 3227975))) (node (node (node (lf 1335431) (lf 85770967089180) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 125351036977192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 9150639019429028773972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941709) (lf 6789140491931134230550) (lf 1941709) (lf 1941709))) (node (node (lf 86321394720901) (lf 9060220980) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 1035922479141044268) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 666607518621007880) (lf 1679437) (lf 1679437)) (node (lf 8121032761) (lf 7969759141945038684196) (lf 8121032761) (lf 8121032761))) (node (node (lf 117108525670533) (lf 954873081494143048) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 100061330014262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 7305766438277950718008) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 819740898383806492) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 116554004594752) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 5682272796012252938260) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375445))) (node (node (node (lf 4630683653) (lf 1026906483658555403) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 1117009263874179112) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 1103483072902791176) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943847) (lf 8781559988681230073878) (lf 16040943847) (lf 16040943847))) (node (node (lf 81605370723245044590002182) (lf 128652189450292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 102260353220660) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 7010456377123196321800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958079) (lf 7674728330355460833316) (lf 1958079) (lf 1958079))) (node (node (lf 2214780949) (lf 116554273030155) (lf 2214780949) (lf 2214780949)) (node (lf 9076653869361651925142) (lf 1053942375477067830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 6789068428839538032652) (lf 14564368585) (lf 14564368585)) (node (lf 3211569) (lf 972878681561825336) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 7822320292945868685340) (lf 4228112407) (lf 4228112407)) (node (lf 35738356228129) (lf 1053967664244621376) (lf 35738356228129) (lf 35738356228129)) (node (lf 108203214755541699262988326) (lf 7010456383720266088468) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3514795))) (node (node (node (lf 1122439) (lf 109960223064104) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 94564040212524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 1103486374658949176) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 7453232287984164061210) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 900822189384204346) (lf 5436088337) (lf 5436088337)) (node (lf 26941055115281) (lf 1026930672914726964) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724066449) (lf 7305649318299359805448) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293449) (lf 7231952430489609371686) (lf 3293449) (lf 3293449))) (node (node (lf 5972959241) (lf 1053967664244621323) (lf 5972959241) (lf 5972959241)) (node (lf 4362543157) (lf 1053944574500143162) (lf 4362543157) (lf 4362543157)) (node (lf 14832738461) (lf 6051252709085342334988) (lf 14832738461) (lf 14832738461)) (lf 3440955)) (node (node (lf 15235080355) (lf 1116978477548650524) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 9150539933640156676168) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 7969714097152671875092) (lf 57731273498665) (lf 57731273498665)) (lf 3457387)))) (node (node (node (node (lf 286731) (lf 3539321) (lf 286731) (lf 286731)) (node (lf 30239724216359) (lf 100061598367784) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182403) (lf 1117004865827717196) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411765419) (lf 7969885233938512265236) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155211) (lf 918828887084204043) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458380) (lf 7822320301741961707564) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1663051) (lf 6493884492663606050824) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 7674737335355692335136) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 9328869440) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869924) (lf 1117018059967332404) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522401300) (lf 7010555456314998652936) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277083) (lf 7674755355251759988778) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 774704902110019612) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559979) (lf 109957203165248) (lf 105016045559979) (lf 105016045559979)) (node (lf 15772475619) (lf 7453313345080875483148) (lf 15772475619) (lf 15772475619)) (lf 3195211))) (node (node (node (lf 1597579) (lf 837755296490422283) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 918844280247222312) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167501956) (lf 1117018059967332438) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906480301) (lf 7453250300183650320406) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 109955995041803) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 6493929528659879837704) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905708437688) (lf 7453277329477995986980) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 116558232961156) (lf 1035937874786959432) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107957927) (lf 1053942375476887606) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713690646) (lf 7969885227341442498568) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3408169) (lf 7674728341350577111096) (lf 3408169) (lf 3408169))) (node (node (lf 121506840682637) (lf 7527109337371195686940) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244527) (lf 1053958868151468096) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099008066820260004) (lf 6493929535256949604372) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 1116978478555529244) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 125351037190184) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 134699302060040) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960209) (lf 6125039693076896153626) (lf 16040960209) (lf 16040960209))) (node (node (lf 1433739) (lf 100064618348598) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 112155286831156) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 6493974564656153624584) (lf 7449747535) (lf 7449747535)) (node (lf 3187075) (lf 7969885242734605287460) (lf 3187075) (lf 3187075))) (node (node (lf 2214780937) (lf 125353654517846) (lf 2214780937) (lf 2214780937)) (node (lf 1515577) (lf 1116992771199811638) (lf 1515577) (lf 1515577)) (node (lf 136354006204616) (lf 7453151215494289850380) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326257) (lf 7674737355146901635140) (lf 3326257) (lf 3326257))) (node (node (lf 10805813393) (lf 8633977032190565351452) (lf 10805813393) (lf 10805813393)) (node (lf 35737953509409) (lf 7822338331533634011208) (lf 35737953509409) (lf 35737953509409)) (node (lf 135805726941383) (lf 7674539170375017906196) (lf 135805726941383) (lf 135805726941383)) (lf 3457381))) (node (node (node (lf 1122313) (lf 9328836648) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 7379517379178834346028) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333745161) (lf 1103500668310323256) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007267) (lf 7969822186842263846938) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 102260621656075) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681310224) (lf 1053954470104891444) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1712329) (lf 6272640657369000624136) (lf 1712329) (lf 1712329)) (node (lf 3260685) (lf 7969822193439333613606) (lf 3260685) (lf 3260685))) (node (node (lf 10330573028833030750216) (lf 1053968763756265483) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 8120639541) (lf 900822186095870010) (lf 8120639541) (lf 8120639541)) (node (lf 1777873) (lf 7305631306099873546252) (lf 1777873) (lf 1777873)) (lf 3244351)) (node (node (lf 1351717) (lf 94561490010152) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 1053952271081717832) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 6789149498030877360148) (lf 66527500738633) (lf 66527500738633)) (lf 3244399)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 900822184887795752) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125908377215173) (lf 9150639015030982262860) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071986469458493610) (lf 972858890352525332) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1155085) (lf 1026915279751708683) (lf 1155085) (lf 1155085)) (node (lf 103915728511147) (lf 9150485875051465343020) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829979639883) (lf 5682263782215928414216) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040055) (lf 972865487422292000) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 126450682822667) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 837769590544482358) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510599237829) (lf 7231952413996934955016) (lf 121510599237829) (lf 121510599237829)) (node (lf 3440925) (lf 8781478938181588418608) (lf 3440925) (lf 3440925))) (node (node (lf 10477894764999764770828) (lf 8412490002516081475612) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 102816351084699) (lf 1117002666804314176) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442787) (lf 7305793435686459179020) (lf 15772442787) (lf 15772442787)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 900805696441352220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 1035937872303685672) (lf 31338833174537) (lf 31338833174537)) (node (lf 98530627489893313900199942) (lf 1053967664244621402) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1648378493627121710) (lf 7674674279463350894614) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 6346382602072256233604) (lf 116557561364532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 900819985864507444) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 7305586267904576503816) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007229) (lf 7305739405685070168100) (lf 2007229) (lf 2007229))) (node (node (lf 3691241495) (lf 1117002668079775816) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 8412616117599299239990) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 972852293282758664) (lf 5973401685) (lf 5973401685)) (node (lf 3244331) (lf 7674737348549831868472) (lf 3244331) (lf 3244331))) (node (node (lf 8117414157133615939724) (lf 918820090991345692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11732417495893935505438) (lf 126450683002944) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 7305586274501646270484) (lf 1892455) (lf 1892455)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 94567328481320) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1035953265466703912) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1103483073171226636) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973843120) (lf 7305631313796454940698) (lf 15973843120) (lf 15973843120))) (node (node (lf 1140957193) (lf 1035927979182309430) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 125351036977204) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 7674566185375712411656) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 8781623046772594769956) (lf 3318163) (lf 3318163))) (node (node (lf 5972877321) (lf 136348770959446) (lf 5972877321) (lf 5972877321)) (node (lf 66524279136309) (lf 9150620988537844842550) (lf 66524279136309) (lf 66524279136309)) (node (lf 190221619118106) (lf 8781316788803793485836) (lf 190221619118106) (lf 190221619118106)) (node (lf 3473717) (lf 936856481612562500) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 8412670146501176623132) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 8486421118188385828936) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 6272613642368306118676) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457383))) (node (node (node (lf 79791760605864921497911300) (lf 126453166161960) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 7379535393577343860780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013063) (lf 1103500669115629636) (lf 119311039013063) (lf 119311039013063)) (node (lf 2023635) (lf 6494001599448057430048) (lf 2023635) (lf 2023635))) (node (node (lf 14026940553) (lf 1116994971229945914) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1026937269984591924) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7305658325498614562824) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 7453340380972290916390) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 1117019160754192486) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639529) (lf 9150485882748046737466) (lf 8120639529) (lf 8120639529)) (node (lf 14832771233) (lf 6493992581253686394892) (lf 14832771233) (lf 14832771233)) (lf 3408193)) (node (node (lf 55528894341157) (lf 1035922479140667432) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 1053952271081750600) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 7231952420594004721684) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 136348502523915) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 112155286831144) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289221) (lf 1117009263874228308) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726117) (lf 7674566193072293806102) (lf 15906726117) (lf 15906726117))) (node (node (lf 80999653353768227677749252) (lf 1116987273641295883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 94564040491052) (lf 97318390243469) (lf 97318390243469)) (node (lf 112163810721930) (lf 7231790284410349322248) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023607) (lf 747687705076613156) (lf 2023607) (lf 2023607))) (node (node (lf 5704491029) (lf 136348502523968) (lf 5704491029) (lf 5704491029)) (node (lf 34638307581975) (lf 9150422830154240180278) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 7969822176946659196936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227941) (lf 7453376415266868084784) (lf 3227941) (lf 3227941))) (node (node (lf 1279039888305586188) (lf 85767947190300) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 846779546229620890) (lf 1026932871938015296) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 57731139018789) (lf 7969885229540465754124) (lf 57731139018789) (lf 57731139018789)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 954848888546885643) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 1026932871938015272) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 1117021358502264922) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958123) (lf 7674728322658879438870) (lf 1958123) (lf 1958123))) (node (node (lf 7527046286980775231620) (lf 126450682724363) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 1053942375476805684) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132676) (lf 675614717875765256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 134156258083004) (lf 828752498369429540) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 84023517546408279781031942) (lf 1053954470104891403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 9150503894947532996662) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 6051198665889813790732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3457325) (lf 909828286778523704) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 1026906483658850332) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 126450683035712) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365607) (lf 5903651739295679725588) (lf 61029808365607) (lf 61029808365607)) (lf 3473755))) (node (node (node (lf 73735) (lf 102263909990440) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 94562295382060) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964745) (lf 1103483073842315286) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 6493992588950267789338) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 1116992772475125814) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 918844280247222324) (lf 16040583343) (lf 16040583343)) (node (lf 1513254010252492816) (lf 6272631650169745866760) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3383707) (lf 6789194543922755797030) (lf 3383707) (lf 3383707))) (node (node (lf 3825377289) (lf 136347495645195) (lf 3825377289) (lf 3825377289)) (node (lf 3825655849) (lf 954865381221597242) (lf 3825655849) (lf 3825655849)) (node (lf 1810637) (lf 7305604284502109274124) (lf 1810637) (lf 1810637)) (node (lf 3408183) (lf 972886378143219782) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 1053928081825906716) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 954873078205808712) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720617126) (lf 7231844334202947633172) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342697))) (node (node (node (lf 109960357789828) (lf 136348770959400) (lf 109960357789828) (lf 109960357789828)) (node (lf 1417261) (lf 900814488306450476) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 134704133898320) (lf 114912455598217) (lf 114912455598217)) (node (lf 1728691) (lf 7453250305681208459296) (lf 1728691) (lf 1728691))) (node (node (lf 7674638256168252833928) (lf 109955995140107) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187603) (lf 126450683002932) (lf 3557187603) (lf 3557187603)) (node (lf 14295916739) (lf 747672311913824264) (lf 14295916739) (lf 14295916739)) (node (lf 3227927) (lf 6789194546121779052586) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 1117021359777448042) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16644513974) (lf 1026922976333479994) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 7010510422517748121612) (lf 6913040483) (lf 6913040483)) (lf 3195205)) (node (node (lf 125905692565637) (lf 4295393320) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 9150611991234194735176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925227) (lf 7969822183543728963604) (lf 1925227) (lf 1925227)) (lf 3506547))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 125351036878888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571876035) (lf 9150539935839179931724) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630361895557480490) (lf 882786897804951572) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 221195) (lf 94562295316491) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 1026915279751872556) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 936859236700815496) (lf 6051162634893771505672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023543) (lf 8781478929385495396384) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 116557561364544) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 128649974726708) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522516036) (lf 7305676339897124077576) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3522841) (lf 7969822195638356869162) (lf 3522841) (lf 3522841))) (node (node (lf 837755303000948874) (lf 85767947091996) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1414164371814629418) (lf 918844280247222336) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772459235) (lf 7453277316283856453644) (lf 15772459235) (lf 15772459235)) (lf 3260743))) (node (node (node (lf 1597575) (lf 85765396856843) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 126450682822696) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 125351037190230) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941677) (lf 6789149499130388987926) (lf 1941677) (lf 1941677))) (node (node (lf 95118293082253) (lf 4295393291) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 1053936877918961708) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 5903633718300100444168) (lf 44535388921925) (lf 44535388921925)) (node (lf 13872496543862660726840) (lf 6789194542823244169252) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85771907383428) (lf 109960491614280) (lf 85771907383428) (lf 85771907383428)) (node (lf 93696104703966975552176150) (lf 100061598449718) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419557713788998) (lf 7674728314962298044424) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260711) (lf 7453340390867895566392) (lf 3260711) (lf 3260711))) (node (node (lf 88521223348365) (lf 8633895967397272535068) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916332482716) (lf 116554273030208) (lf 103916332482716) (lf 103916332482716)) (node (lf 1603338648727093284) (lf 5903633724897170210836) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 1026906486276390940) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061833) (lf 6040502312) (lf 31339370061833) (lf 31339370061833)) (node (lf 126457260597382) (lf 1103489669972656136) (lf 126457260597382) (lf 126457260597382)) (node (lf 131407411994799) (lf 936831192845123606) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187979) (lf 136348502523956) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 1035930175722176564) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898083468) (lf 7305604282303086018568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16510730430) (lf 882795693897973796) (lf 16510730430) (lf 16510730430))) (node (node (lf 1543675913) (lf 1035944471856726100) (lf 1543675913) (lf 1543675913)) (node (lf 9076626847213796245654) (lf 1116992771199778870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 7010429357724455305228) (lf 16711885013) (lf 16711885013)) (node (lf 3244337) (lf 8781623057767711047736) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 900805693153017884) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 1117018059967332416) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 7231817312605183361044) (lf 131407143526599) (lf 131407143526599)) (lf 3375461))) (node (node (node (lf 1237127) (lf 112159514787880) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 1035922479140732972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333810761) (lf 1103489673193881656) (lf 57730333810761) (lf 57730333810761)) (node (lf 679987) (lf 7453250302382673575962) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 954865381221548043) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1035937872303685684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712333) (lf 7453223270889304653832) (lf 1712333) (lf 1712333)) (node (lf 3178765) (lf 7305739406784581795878) (lf 3178765) (lf 3178765))) (node (node (lf 5973155873) (lf 1117018060974129252) (lf 5973155873) (lf 5973155873)) (node (lf 66524816023605) (lf 7527172404258653405242) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810649) (lf 6272613637970259607564) (lf 1810649) (lf 1810649)) (lf 3506491)) (node (node (lf 12013887651) (lf 9150611967044938924060) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 109957203279944) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 720657311219318804) (lf 66527500755017) (lf 66527500755017)) (lf 3506539)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 1053942375476805672) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111747322053) (lf 8486529206778466173004) (lf 117111747322053) (lf 117111747322053)) (node (lf 129207851638955) (lf 891794097059708948) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1269899) (lf 954857684640038923) (lf 1269899) (lf 1269899)) (node (lf 1351104630041640972) (lf 900814489246040108) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 50033081294923) (lf 7010393326728413020168) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986798679) (lf 7969885240535582031904) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 125351036977163) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869908) (lf 1053968763756265524) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311307530437) (lf 7305703361494888349704) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326235) (lf 909820590197129258) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 7379472334386467536924) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 1026930672914726976) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007363) (lf 7969822179145682452492) (lf 15504007363) (lf 15504007363)) (lf 3244363))) (node (node (node (lf 1335443) (lf 837755301926486044) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 954873077803057192) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 1117019159478976598) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 6789194535126662774806) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 112155286732811) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 9150620983040286703660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1495239061920104516) (lf 6789077433839769534472) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1121531563521802424) (lf 792723701350400036) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954848892909928580) (lf 1053952273296474184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 1116992771199598646) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 891787499989942280) (lf 1777753) (lf 1777753)) (node (lf 3457321) (lf 7969876246530466807864) (lf 3457321) (lf 3457321))) (node (node (lf 6936696433977169445004) (lf 837755298369716252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356244511) (lf 1117009263874179136) (lf 35738356244511) (lf 35738356244511)) (node (lf 1099004218327990436) (lf 6789077440436839301140) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539285))) (node (node (node (lf 13221568645) (lf 1116978477548142603) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826477860678582308) (lf 126450683035688) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 48933166964805) (lf 1103463281961631756) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960177) (lf 6272613645666841002010) (lf 16040960177) (lf 16040960177))) (node (node (lf 1433735) (lf 100059853537291) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 116553870213172) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 6789122469836043321352) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 891802893152731172) (lf 3195139) (lf 3195139))) (node (node (lf 3825475607) (lf 126453166162006) (lf 3825475607) (lf 3825475607)) (node (lf 35737953558581) (lf 8634103147273783115830) (lf 35737953558581) (lf 35737953558581)) (node (lf 50033349713947) (lf 7674512144379207122956) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375413) (lf 891820485338775620) (lf 3375413) (lf 3375413))) (node (node (lf 10805805200) (lf 9150485866255372320796) (lf 10805805200) (lf 10805805200)) (node (lf 4362477601) (lf 918844280918343752) (lf 4362477601) (lf 4362477601)) (node (lf 135805726941351) (lf 7969687075554907602964) (lf 135805726941351) (lf 135805726941351)) (lf 3506533))) (node (node (node (lf 4899020805) (lf 125351036780555) (lf 4899020805) (lf 4899020805)) (node (lf 102816082649251) (lf 8633895976193365557292) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455614661) (lf 134702523285560) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007251) (lf 7969885237237047148570) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 1035930175722176523) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 1117004865827602484) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 6494001586253917896712) (lf 14027399313) (lf 14027399313)) (node (lf 3326221) (lf 828753597881057318) (lf 3326221) (lf 3326221))) (node (node (lf 10330573028833030733832) (lf 1053968765970890854) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 4362543145) (lf 8412616119798322495546) (lf 4362543145) (lf 4362543145)) (node (lf 1777825) (lf 7453205258689818394636) (lf 1777825) (lf 1777825)) (lf 3277119)) (node (node (lf 29140078370853) (lf 94562295316520) (lf 29140078370853) (lf 29140078370853)) (node (lf 8338874188302428700867) (lf 1117002666804428872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 7010510426915794632724) (lf 66527500738601) (lf 66527500738601)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3277185) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 102260621656104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 116554273046612) (lf 117111478853765) (lf 117111478853765)) (node (lf 1062978719843958954) (lf 6789122477532624715798) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 42333143932933) (lf 1035922479140667403) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460059301) (lf 9150503889449974857772) (lf 103915460059301) (lf 103915460059301)) (node (lf 99739700883462732043010058) (lf 5903624711100845686792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 126453166161984) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 7527109351664846848054) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 7305739390291907379208) (lf 119311307415701) (lf 119311307415701)) (node (lf 3490077) (lf 7305793455477668479024) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635348) (lf 85766202359836) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855787295844221098) (lf 954875276826345536) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8634112179769926238370) (lf 7674728317161321299980) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490125))) (node (node (node (lf 1089541) (lf 900805692213133323) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 1053952271081603112) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217785703672605851654) (lf 1117018059967332442) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1648378493358686254) (lf 7969822184643240591382) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7526974222789667537028) (lf 6040223755) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 100061329932340) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871749) (lf 7453160220494521352200) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941725) (lf 7453313358275015016484) (lf 1941725) (lf 1941725))) (node (node (lf 5838725143) (lf 1026932871938015243) (lf 5838725143) (lf 5838725143)) (node (lf 135802102669463) (lf 8633977046484216512566) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 5534689831825006821388) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326251) (lf 891813888269008952) (lf 3326251) (lf 3326251))) (node (node (lf 8117414155484147122316) (lf 954848888547180572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732417495893667069982) (lf 128649974693952) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029942616135) (lf 7674521155976508391444) (lf 61029942616135) (lf 61029942616135)) (lf 3359067))) (node (node (node (lf 11074183301) (lf 3489988619) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 1117018059967332392) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874311) (lf 1103483073708097556) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857723101360) (lf 7453205266386399789082) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 2214731789) (lf 1053942377423388726) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 126450682822708) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 7969714090555602108424) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3350935) (lf 6494019617145101828134) (lf 3350935) (lf 3350935))) (node (node (lf 5973155863) (lf 126450683035659) (lf 5973155863) (lf 5973155863)) (node (lf 35737953558569) (lf 9150639002936354357302) (lf 35737953558569) (lf 35737953558569)) (node (lf 1558295504352788506) (lf 6789077436038792790028) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 972885278631592004) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 9150539909450900865052) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 8633995070778330677320) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 6493974571253223391252) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178857))) (node (node (node (lf 79174032212100) (lf 128652189450280) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695816810634) (lf 837764094462738476) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912455614601) (lf 134703328591940) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023603) (lf 6789149504627947126816) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 1116994970222805003) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 1053958868151468084) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 7453232278088559411208) (lf 5839167571) (lf 5839167571)) (node (lf 3260687) (lf 7305793449980110340134) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 1117021358502264839) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515702) (lf 7822338323837052616762) (lf 1515702) (lf 1515702)) (node (lf 14564335777) (lf 6789140486433576091660) (lf 14564335777) (lf 14564335777)) (lf 3522881)) (node (node (lf 55528894275589) (lf 1116987273641295912) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505183301) (lf 1117002666804461640) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282128667113555558440) (lf 7305739396888977145876) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 85764591550475) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 116553870213160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840311429) (lf 8486529211176512684116) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726093) (lf 7969714098252183502870) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000833945388945089052676) (lf 1116987274916986924) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 1035922479141011500) (lf 130304007577765) (lf 130304007577765)) (node (lf 128656552321162) (lf 7305577260705321746440) (lf 128656552321162) (lf 128656552321162)) (node (lf 16577781943) (lf 6494019616045590200356) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704687637) (lf 136347495432203) (lf 5704687637) (lf 5704687637)) (node (lf 65425170161703) (lf 900819985864589366) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002017000365523092) (lf 828737105206640648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3309861) (lf 7674737344151785357360) (lf 3309861) (lf 3309861))) (node (node (lf 88521223397525) (lf 1026906483658752028) (lf 88521223397525) (lf 88521223397525)) (node (lf 855786745484361882) (lf 1035940071326974016) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1603338648727339076) (lf 891789699013197836) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260753))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 1117004865827602472) (lf 57727649128485) (lf 57727649128485)) (node (lf 127007083520195) (lf 9150621013826612281444) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040943791) (lf 7674737329858134196246) (lf 16040943791) (lf 16040943791))) (node (node (lf 253969) (lf 126453166161972) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1116992771199516724) (lf 3154468903) (lf 3154468903)) (node (lf 8117504253868195217548) (lf 8781325793804024987656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023663) (lf 8781478931584518651940) (lf 2023663) (lf 2023663))) (node (node (lf 100065692762246) (lf 1117004865827602439) (lf 100065692762246) (lf 100065692762246)) (node (lf 135801968320663) (lf 8634031089679745056822) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 6124985642184786214924) (lf 5973385289) (lf 5973385289)) (node (lf 3506477) (lf 8781560007372927746104) (lf 3506477) (lf 3506477))) (node (node (lf 4228128799) (lf 1035913683047809052) (lf 4228128799) (lf 4228128799)) (node (lf 12819292335) (lf 128649974726720) (lf 12819292335) (lf 12819292335)) (node (lf 56631493189671) (lf 6051225691885624573972) (lf 56631493189671) (lf 56631493189671)) (lf 3490139))) (node (node (node (lf 188423) (lf 9060220968) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 900814488306352172) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 1103483074513403936) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 7453223280784909303834) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 102258876825611) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 954873077803057204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513254010118275088) (lf 6493992579054663139336) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3178761) (lf 7305703377987562766374) (lf 3178761) (lf 3178761))) (node (node (lf 5972860937) (lf 136348770959450) (lf 5972860937) (lf 5972860937)) (node (lf 66524279136297) (lf 102260353269818) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810589) (lf 7453178237092054122508) (lf 1810589) (lf 1810589)) (node (lf 3424567) (lf 972891875701358672) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 1116978477548617756) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 8412670170690432434248) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 7305631310497920057364) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083))) (node (node (node (lf 109960827576454) (lf 94561490010123) (lf 109960827576454) (lf 109960827576454)) (node (lf 26941055131685) (lf 918828887084367916) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 5460866824533992112136) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108019663920054450) (lf 792721502327144480) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1204243) (lf 109960491499584) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 128649974693940) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 8781397851398063046664) (lf 14295916691) (lf 14295916691)) (node (lf 3277079) (lf 7010555475006696325162) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 85765396955164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16644513974) (lf 1116994970223067194) (lf 16644513974) (lf 16644513974)) (node (lf 7181475939) (lf 7453232280287582666764) (lf 7181475939) (lf 7181475939)) (lf 3227973)) (node (node (lf 94569074278532) (lf 109955995041832) (lf 94569074278532) (lf 94569074278532)) (node (lf 97926681079912863791333380) (lf 8634112164368642523208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 828743702276407316) (lf 61030076604459) (lf 61030076604459)) (lf 3539315))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 136347495333928) (lf 125355869642884) (lf 125355869642884)) (node (lf 117111747289283) (lf 1035940071327055948) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407546245291) (lf 7453376399873705295892) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 352267) (lf 94567328645164) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 1035922479140831276) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 972891882211819656) (lf 6124949611188743929864) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121147495) (lf 7674728328156437577760) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 9328836672) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 136347495645236) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522515988) (lf 7453250292487068925960) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195163) (lf 828755796904312874) (lf 3195163) (lf 3195163))) (node (node (lf 102264984453258) (lf 1116978477548240924) (lf 102264984453258) (lf 102264984453258)) (node (lf 1414164371814629402) (lf 954873077803057216) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 7010591487311040937996) (lf 15369789635) (lf 15369789635)) (lf 3293511))) (node (node (node (lf 1204363) (lf 85771235524636) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 128649974513704) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 136347495645270) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676941) (lf 7010510428015306260502) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479126669) (lf 9328656436) (lf 112710479126669) (lf 112710479126669)) (node (lf 6936768500368374268044) (lf 1116987273641672748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 6124994647185017716744) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905775325369) (lf 7010555471708161441828) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954848892909928580) (lf 109960491647048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 1026920777310011446) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713788950) (lf 882780300735184904) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3309863) (lf 8781505964177399201848) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638229) (lf 9150404801462079504412) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 1026937269984591936) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 6124994653782087483412) (lf 125909316706469) (lf 125909316706469)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 1035913683047514123) (lf 9463472261) (lf 9463472261)) (node (lf 57728186064937) (lf 126450683002920) (lf 57728186064937) (lf 57728186064937)) (node (lf 126457193447558) (lf 1103490769484300296) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943791) (lf 972859989864153110) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187975) (lf 136347495333899) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 1116994970222805044) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 6051252706886319079432) (lf 5436465227) (lf 5436465227)) (node (lf 991297) (lf 7453376408669798318116) (lf 991297) (lf 991297))) (node (node (lf 3825393685) (lf 1117009264881107028) (lf 3825393685) (lf 3825393685)) (node (lf 9076653869361651826838) (lf 1026920777310224438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762026697) (lf 7231790286609372577804) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260721) (lf 1071957873766760504) (lf 3260721) (lf 3260721))) (node (node (lf 4362346525) (lf 8412616103305648078876) (lf 4362346525) (lf 4362346525)) (node (lf 4362592305) (lf 1117019159478976576) (lf 4362592305) (lf 4362592305)) (node (lf 131407143526567) (lf 7305604288900155785236) (lf 131407143526567) (lf 131407143526567)) (lf 3391845))) (node (node (node (lf 1368199) (lf 116553870016523) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 1116987273641361452) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852041) (lf 1103490772705525816) (lf 48933703852041) (lf 48933703852041)) (node (lf 1666396739890462770) (lf 7453277323980437848090) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 954865384912748602) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 1053952271081603124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 7674584199774221926408) (lf 14027432081) (lf 14027432081)) (node (lf 3195149) (lf 7453313359374526644262) (lf 3195149) (lf 3195149))) (node (node (lf 5973155849) (lf 1117018059967332363) (lf 5973155849) (lf 5973155849)) (node (lf 3825639465) (lf 7822320309438543102010) (lf 3825639465) (lf 3825639465)) (node (lf 1810641) (lf 6493974566855176880140) (lf 1810641) (lf 1810641)) (lf 3522875)) (node (node (lf 15235113123) (lf 9150620974244193681436) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 1026930672914841672) (lf 15235342531) (lf 15235342531)) (node (lf 66527500754985) (lf 6789140490831622602772) (lf 66527500754985) (lf 66527500754985)) (lf 3539307)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1116992771199516712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 9150611993433217990732) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071986469458690250) (lf 7674755343157132083220) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1400971) (lf 94563771711499) (lf 1400971) (lf 1400971)) (node (lf 1351106279510409228) (lf 900814489514475564) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 50032947060803) (lf 7305541231908302716936) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986798647) (lf 891800694129475616) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 125353654517824) (lf 12013756563) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 1117019159478976564) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311307530389) (lf 7453277314084833198088) (lf 119311307530389) (lf 119311307530389)) (node (lf 3375389) (lf 7453313364872084783152) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 7527046286976412385308) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 1035937872303685696) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 828739304229896204) (lf 15504007331) (lf 15504007331)) (lf 3342667))) (node (node (node (lf 1597587) (lf 85766202163211) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 109957203165224) (lf 26940786663433) (lf 26940786663433)) (node (lf 47833655337027) (lf 1117021358502264918) (lf 47833655337027) (lf 47833655337027)) (node (lf 1648378493627318318) (lf 7305739397988488773654) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 112711552835717) (lf 116557292929076) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 9150638997438796218412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495239061920104460) (lf 7010438362724686807048) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007277) (lf 7010591500505180471332) (lf 2007277) (lf 2007277))) (node (node (lf 116558702747780) (lf 1117002667811340360) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015777091735) (lf 7822320307239519846454) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 7969930263337716285448) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522857) (lf 882806689014251576) (lf 3522857) (lf 3522857))) (node (node (lf 8117288054694580748428) (lf 9150422815860589019164) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356211743) (lf 6040502336) (lf 35738356211743) (lf 35738356211743)) (node (lf 9003074083391570215076) (lf 7010438369321756573716) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 10000375941) (lf 10000375941)) (node (lf 89464347826474012186542088) (lf 128649974726696) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 57729259987013) (lf 1103472078054785036) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040730801) (lf 6493974574551758274586) (lf 16040730801) (lf 16040730801))) (node (node (lf 95667176423558) (lf 100064886784054) (lf 95667176423558) (lf 95667176423558)) (node (lf 16040468655) (lf 5771886644) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 7231844327605877866504) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 7969903257133114802212) (lf 3227907) (lf 3227907))) (node (node (lf 5972959255) (lf 136348502523990) (lf 5972959255) (lf 5972959255)) (node (lf 31339772813353) (lf 9150611981338590085174) (lf 31339772813353) (lf 31339772813353)) (node (lf 190221619183690) (lf 7969660049559096819724) (lf 190221619183690) (lf 190221619183690)) (node (lf 3391797) (lf 8781541999571487998020) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 9150503880653881835548) (lf 1335331) (lf 1335331)) (node (lf 11806208975238511067168) (lf 918844281186779208) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 131407143297191) (lf 6051252713483388846100) (lf 131407143297191) (lf 131407143297191)) (lf 3539301))) (node (node (node (lf 2751602697) (lf 125353654517800) (lf 2751602697) (lf 2751602697)) (node (lf 129205167022243) (lf 9150404810258172526636) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502125765) (lf 1103490773510832196) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007219) (lf 6125057710773940551712) (lf 2007219) (lf 2007219))) (node (node (lf 10805715081) (lf 1035930178205564986) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 116554004594740) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 6789149491433807593480) (lf 14027399313) (lf 14027399313)) (node (lf 3162383) (lf 8781478932684030279718) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 8486403096093294919738) (lf 66524816023593) (lf 66524816023593)) (node (lf 1712289) (lf 7674566187574735667212) (lf 1712289) (lf 1712289)) (lf 3309887)) (node (node (lf 55528357437477) (lf 94564040146984) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 1026930672914874440) (lf 1613893) (lf 1613893)) (node (lf 57731139051561) (lf 7453232284685629177876) (lf 57731139051561) (lf 57731139051561)) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 126452897726475) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 1053944574500093992) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571875973) (lf 1117009263874195540) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071985919098699946) (lf 7231844335302459260950) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 42334217674757) (lf 1053936877918584843) (lf 42334217674757) (lf 42334217674757)) (node (lf 103915460059277) (lf 8412670155297269645356) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291179273090748661770) (lf 6124985639985762959368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130743) (lf 6789149506826970382372) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465171) (lf 128649974513675) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638441930791) (lf 8486340043499488362550) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 7453313342881852227592) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522845) (lf 7674728336952530599984) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635340) (lf 900805692213329948) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855787295844221082) (lf 112155958018112) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 882782499758440460) (lf 1876069) (lf 1876069)) (lf 3178833))) (node (node (node (lf 872488965) (lf 900805696709787676) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 1117002666804314152) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 1053968763756265562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503516619794991923246) (lf 8781478923887937257494) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046280383705464964) (lf 125351036878859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 100061598367796) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 7674521149379438624776) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941693) (lf 7674674287159932289060) (lf 1941693) (lf 1941693))) (node (node (lf 5838921751) (lf 1026932874555457612) (lf 5838921751) (lf 5838921751)) (node (lf 105015642841255) (lf 9150485880549023481910) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401673) (lf 5682263784414951669772) (lf 5973401673) (lf 5973401673)) (node (lf 3375405) (lf 8781541992974418231352) (lf 3375405) (lf 3375405))) (node (node (lf 8117414157133615890572) (lf 85767678853148) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11732412989545260630046) (lf 136347495612480) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029942616103) (lf 7969669061156398088212) (lf 61029942616103) (lf 61029942616103)) (lf 3391835))) (node (node (node (lf 13221666949) (lf 9328558120) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270563) (lf 1117019159478976552) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535120453641) (lf 1103486372243030036) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973613744) (lf 7674566195271317061658) (lf 15973613744) (lf 15973613744))) (node (node (lf 3288473613) (lf 1053942377691824182) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 128649974513716) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 720650714149552136) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3449251) (lf 6789167522324991524902) (lf 3449251) (lf 3449251))) (node (node (lf 2214764553) (lf 128649974726667) (lf 2214764553) (lf 2214764553)) (node (lf 4362543159) (lf 900822184887844922) (lf 4362543159) (lf 4362543159)) (node (lf 1558295504352788506) (lf 6272586616372495335436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522869) (lf 7969930297422576746566) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 85767947468828) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 9150503904843137646664) (lf 5033746499) (lf 5033746499)) (node (lf 1071983720075411622) (lf 6789122476433113088020) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3228009))) (node (node (node (lf 900799099506311300) (lf 136348502523944) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 8412553061706957799468) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502125705) (lf 1103496271203270726) (lf 119310502125705) (lf 119310502125705)) (node (lf 1859795) (lf 7453232291282698944544) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 1116994971498381370) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 1117009263874179124) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 7674593206973476683784) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 7453376409769309945894) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 1117021359509012586) (lf 50031738707987) (lf 50031738707987)) (node (lf 16644513974) (lf 9150503897146556252218) (lf 16644513974) (lf 16644513974)) (node (lf 120960776274080) (lf 7453223273088327909388) (lf 120960776274080) (lf 120960776274080)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 100059182432296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 8486529204579442917448) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807751456828358694338600) (lf 7453313349478921994260) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391859)))) (node (node (node (node (lf 1138823) (lf 85771235426332) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 5771886632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726061) (lf 720658410730946582) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000834017446539126980612) (lf 100064618266676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 1116987273641639980) (lf 103915728511117) (lf 103915728511117)) (node (lf 1053954476615417994) (lf 7674512142180183867400) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2039929) (lf 6789167521225479897124) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 136348770959424) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 918834384642506806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834291348) (lf 7305766411889671651336) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162407) (lf 891809490222497840) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397517) (lf 1053928081825628188) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107373) (lf 1053954470104891456) (lf 12685107373) (lf 12685107373)) (node (lf 1603338648727339044) (lf 909804097522712588) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3293521))) (node (node (node (lf 2483134469) (lf 85767678558219) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 116554273030184) (lf 31338833158153) (lf 31338833158153)) (node (lf 109964519030918) (lf 9150639028225121796196) (lf 109964519030918) (lf 109964519030918)) (node (lf 1958119) (lf 7969885235038023893014) (lf 1958119) (lf 1958119))) (node (node (lf 647185) (lf 128651921014836) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 102258876825652) (lf 4228243499) (lf 4228243499)) (node (lf 8707800064226900869260) (lf 5903651732698609958920) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577847487) (lf 7305793448880598712356) (lf 16577847487) (lf 16577847487))) (node (node (lf 10134634630) (lf 1117004865827602443) (lf 10134634630) (lf 10134634630)) (node (lf 7010591510958326464662) (lf 9150539923744552026166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 6272559594774731063308) (lf 8120901717) (lf 8120901717)) (node (lf 3522861) (lf 7969930289725995352120) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 1053928081825726492) (lf 2080595991) (lf 2080595991)) (node (lf 105015844192430) (lf 136347495645248) (lf 105015844192430) (lf 105015844192430)) (node (lf 61029808136231) (lf 6125012668180596998164) (lf 61029808136231) (lf 61029808136231)) (lf 3539291))) (node (node (node (lf 319495) (lf 4295294987) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 954857684640104492) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729796874309) (lf 1103483074781839396) (lf 57729796874309) (lf 57729796874309)) (node (lf 974899) (lf 6789149501329412243482) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 102263910039610) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 109956934729780) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 6789140484234552836104) (lf 14027432137) (lf 14027432137)) (node (lf 3211529) (lf 792724800862027814) (lf 3211529) (lf 3211529))) (node (node (lf 5973155861) (lf 1035953265466703883) (lf 5973155861) (lf 5973155861)) (node (lf 8120639543) (lf 102260621705274) (lf 8120639543) (lf 8120639543)) (node (lf 14832804045) (lf 7674539165976971395084) (lf 14832804045) (lf 14832804045)) (lf 3359035)) (node (node (lf 11476983971) (lf 1026906483659063324) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 8486457146985404858440) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 7453205263087864905748) (lf 66527500755045) (lf 66527500755045)) (lf 3391851))) (node (node (node (lf 109960827576452) (lf 94567328546860) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055131661) (lf 954857684640202796) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013001) (lf 5534653800828964536328) (lf 119311039013001) (lf 119311039013001)) (node (lf 2040053) (lf 7453313356075991760928) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 112155286831115) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 136347495612468) (lf 12550856883) (lf 12550856883)) (node (lf 116562394103954) (lf 6494019600652427411464) (lf 116562394103954) (lf 116562394103954)) (node (lf 3293463) (lf 7305703380186586021930) (lf 3293463) (lf 3293463))) (node (node (lf 102814874558611) (lf 85766202261532) (lf 102814874558611) (lf 102814874558611)) (node (lf 2031801) (lf 9150611983537613340730) (lf 2031801) (lf 2031801)) (node (lf 6778806339) (lf 6494019602851450667020) (lf 6778806339) (lf 6778806339)) (lf 3162439)) (node (node (lf 125355869642914) (lf 116553870114856) (lf 125355869642914) (lf 125355869642914)) (node (lf 97926681115941660810297348) (lf 9150620998433449492552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1630363545429098570) (lf 7453367392674450538516) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3252619))))) (node (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 100059853537320) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 1117004865827684428) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411962027) (lf 7674737328758622568468) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 614411) (lf 900814492534374444) (lf 614411) (lf 614411)) (node (lf 11068262641749675245580) (lf 1053936877918748716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 972891882211803272) (lf 6272523563778688778248) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121147479) (lf 7969876233336327274528) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 6040322059) (lf 10403111059) (lf 10403111059)) (node (lf 837769598262853778) (lf 1053967664244621364) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1531270608053633044) (lf 6789194527430081380360) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244315) (lf 7453367404769078444074) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 774704901304713244) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 109956934729792) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789603) (lf 7305739392490930634764) (lf 15369789603) (lf 15369789603)) (lf 3342663))) (node (node (node (lf 1335435) (lf 819740897712504843) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 136347495432232) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 1035953265466703958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676909) (lf 7969741119849947774998) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 109960223064116) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 8486529189186280128556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 6272568599774962565128) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708437720) (lf 7305703376888051138596) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 116558702747794) (lf 1026930675532202056) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015777091763) (lf 1035927976698970166) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511405016791359471638) (lf 7674737322161552801800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326247) (lf 7453367412465659838520) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638221) (lf 837755296893321244) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244535) (lf 1035944469373550656) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 6272568606372032331796) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3473749))) (node (node (node (lf 10000343173) (lf 1035913685531148316) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 136347495612456) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 1103496267042521096) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 6051252716781923729434) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 136348770959412) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 109955995140148) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 6125039683181291503624) (lf 5436465223) (lf 5436465223)) (node (lf 25770786880) (lf 7674737337554715590692) (lf 25770786880) (lf 25770786880))) (node (node (lf 5972877333) (lf 1117009263874179083) (lf 5972877333) (lf 5972877333)) (node (lf 9076653868811560468630) (lf 1053942375477100598) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 7305577262904345001996) (lf 16711885001) (lf 16711885001)) (node (lf 3309873) (lf 7453376426261984362564) (lf 3309873) (lf 3309873))) (node (node (lf 10625612834976808796176) (lf 8486403079600620503068) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592289) (lf 1117021358502264896) (lf 4362592289) (lf 4362592289)) (node (lf 127008828350631) (lf 7453178241490100633620) (lf 127008828350631) (lf 127008828350631)) (lf 3424613))) (node (node (node (lf 1630343) (lf 116557561364520) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 819749694476828716) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874249) (lf 1103496270263746616) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023669) (lf 7453313352777456877594) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 102260353220619) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 1117002666804314164) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027432081) (lf 738665112659066888) (lf 14027432081) (lf 14027432081)) (node (lf 3244301) (lf 7674674288259443916838) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028833030750228) (lf 1117018061242564708) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 66524279119913) (lf 900822185827434554) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810593) (lf 7231844329804901122060) (lf 1810593) (lf 1810593)) (lf 3211583)) (node (node (lf 8338730055520019054755) (lf 9150638988642703196188) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1035937872303800392) (lf 14161633475) (lf 14161633475)) (node (lf 57731273269289) (lf 6272640663966070390804) (lf 57731273269289) (lf 57731273269289)) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 102258876825640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 9150621000632472748108) (lf 112713432342661) (lf 112713432342661)) (node (lf 1071986469458690218) (lf 936830093333495828) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1663115) (lf 94564040146955) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 8412616112101741101100) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 5534689829625983565832) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986667575) (lf 936836690403262496) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 126452897726528) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 1117021358502264884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 792708308187611144) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391773) (lf 828759095439196208) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 7822194192156302082076) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 1053952271081603136) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772442819) (lf 8781478918390379118604) (lf 15772442819) (lf 15772442819)) (lf 3375437))) (node (node (node (lf 1597603) (lf 85771235622940) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 1026930672914726952) (lf 57727649128487) (lf 57727649128487)) (node (lf 56630687899719) (lf 1035953265466703962) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503516619794991923246) (lf 7453313350578433622038) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552966797) (lf 116553870114827) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 100059853537332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495237412451287052) (lf 7231799291609604079624) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007261) (lf 7231952429390097743908) (lf 2007261) (lf 2007261))) (node (node (lf 5838659603) (lf 1117002666804314123) (lf 5838659603) (lf 5838659603)) (node (lf 101717107859607) (lf 900819986804178998) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 936823496263729160) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195179) (lf 7453376419664914595896) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615939732) (lf 900805692213428252) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96111964126363120197550110) (lf 125351037157440) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820014244) (lf 7231799298206673846292) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408215))) (node (node (node (lf 11074117765) (lf 94560953106443) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826477860678565896) (lf 136347495645224) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 40136939708425) (lf 1103475376589717516) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973843152) (lf 7231844337501482516506) (lf 15973843152) (lf 15973843152))) (node (node (lf 1187857) (lf 100061598367755) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 6040322100) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 7305631303900850290696) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 936838889426518052) (lf 3260675) (lf 3260675))) (node (node (lf 3825393673) (lf 136347495612427) (lf 3825393673) (lf 3825393673)) (node (lf 3825655861) (lf 8634112154473037873206) (lf 3825655861) (lf 3825655861)) (node (lf 190221619183642) (lf 666609717644263436) (lf 190221619183642) (lf 190221619183642)) (node (lf 3424565) (lf 7969930296323065118788) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 954848888949997596) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 8412634141893413404744) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 6125039689778361270292) (lf 135805189808295) (lf 135805189808295)) (lf 3359079))) (node (node (node (lf 4899282953) (lf 126452897726504) (lf 4899282953) (lf 4899282953)) (node (lf 6862972516324592599178) (lf 837764092986343468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 110514274869385) (lf 1103496271069052996) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023651) (lf 6789140497428692369440) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 1053944576715079738) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 116554273030196) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712273) (lf 7010510420318724866056) (lf 1712273) (lf 1712273)) (node (lf 3211535) (lf 7305766428382346068006) (lf 3211535) (lf 3211535))) (node (node (lf 32437673631771) (lf 1117019159478976523) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 8633977048683239768122) (lf 8120705081) (lf 8120705081)) (node (lf 14832836817) (lf 7969714092754625363980) (lf 14832836817) (lf 14832836817)) (lf 3350935)) (node (node (lf 55528894308389) (lf 1026915279751708712) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530236715075) (lf 1035937872303833160) (lf 55530236715075) (lf 55530236715075)) (node (lf 66527500509225) (lf 7453250299084138692628) (lf 66527500509225) (lf 66527500509225)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 136348770959367) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 109955995140136) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 1026937269984641108) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941739) (lf 7305631311597431685142) (lf 1941739) (lf 1941739))) (node (node (lf 42334217805837) (lf 1116987274648551468) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 9150539918246993887276) (lf 103915728511141) (lf 103915728511141)) (node (lf 129206375243971) (lf 6789068426640514777096) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023655) (lf 7305658340891777351716) (lf 2023655) (lf 2023655))) (node (node (lf 3557007381) (lf 128652189450304) (lf 3557007381) (lf 3557007381)) (node (lf 34638307680295) (lf 8633913996089433210934) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406084) (lf 7674674271766769500168) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277089) (lf 882802290967740464) (lf 3277089) (lf 3277089))) (node (node (lf 1279038238836817932) (lf 85767678754844) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855787295844155546) (lf 112156226453568) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 57731139264581) (lf 7674737324360576057356) (lf 57731139264581) (lf 57731139264581)) (lf 3211601))) (node (node (node (lf 2483101701) (lf 954848891969896476) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 954875276826345512) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217821735768226848774) (lf 1117019159478976602) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040943847) (lf 7305793441184017317910) (lf 16040943847) (lf 16040943847))) (node (node (lf 7527046286980976582794) (lf 125353654517812) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 1026920777309929524) (lf 4228259887) (lf 4228259887)) (node (lf 130305886822541) (lf 7969669054559328321544) (lf 130305886822541) (lf 130305886822541)) (node (lf 1810621) (lf 7969822192339821985828) (lf 1810621) (lf 1810621))) (node (node (lf 47832447049751) (lf 1035940071326973963) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841239) (lf 8633995060882726027318) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901719) (lf 5903624713299868942348) (lf 8120901719) (lf 8120901719)) (node (lf 3440941) (lf 7969903268128231079992) (lf 3440941) (lf 3440941))) (node (node (lf 2214846491) (lf 85767947288604) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 125351037190208) (lf 12819325111) (lf 12819325111)) (node (lf 57731273252903) (lf 675621314945531924) (lf 57731273252903) (lf 57731273252903)) (lf 3440987))) (node (node (node (lf 13221798021) (lf 100059182333963) (lf 13221798021) (lf 13221798021)) (node (lf 58826892337187) (lf 1117021358502264872) (lf 58826892337187) (lf 58826892337187)) (node (lf 57730333745223) (lf 1103489670777962516) (lf 57730333745223) (lf 57730333745223)) (node (lf 15839396016) (lf 7969714100451206758426) (lf 15839396016) (lf 15839396016))) (node (node (lf 5435957261) (lf 1116992772206690358) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 136347495432244) (lf 16040452263) (lf 16040452263)) (node (lf 1513254010252525584) (lf 6125057697579801018376) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3514795) (lf 7010528451209908797478) (lf 3514795) (lf 3514795))) (node (node (lf 3825475605) (lf 136348502523994) (lf 3825475605) (lf 3825475605)) (node (lf 66524816023607) (lf 918836583665762362) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810645) (lf 7231817308207136849932) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 936857581124190278) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 1026906483659030556) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 954873077937373256) (lf 6644359235) (lf 6644359235)) (node (lf 1108012517094375590) (lf 7010483405318030360596) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309929))) (node (node (node (lf 900799099506311300) (lf 136347495235595) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 8486340038001930223660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311039013061) (lf 134703462809670) (lf 119311039013061) (lf 119311039013061)) (node (lf 1859763) (lf 747685506053357600) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 109960223064128) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 6040502324) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 7969741112153366380552) (lf 6107619411) (lf 6107619411)) (node (lf 3326223) (lf 891803992664358950) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 1117021358502264843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16644513974) (lf 1116994970223034426) (lf 16644513974) (lf 16644513974)) (node (lf 1859683) (lf 6789149493632830849036) (lf 1859683) (lf 1859683)) (lf 3178821)) (node (node (lf 125905692565667) (lf 102258474123304) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 8634103157169387765832) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757367775272) (lf 7674674278363839266836) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 774704900767711243) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 6040322088) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670172896167502018) (lf 9150621005030519259220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941733) (lf 6493992586751244533782) (lf 1941733) (lf 1941733))) (node (node (lf 81000834017453136398098442) (lf 102263909990452) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 1026915279752085548) (lf 130304007577741) (lf 130304007577741)) (node (lf 128656485138570) (lf 7969660047360073564168) (lf 128656485138570) (lf 128656485138570)) (node (lf 8121032793) (lf 7453250307880231714852) (lf 8121032793) (lf 8121032793))) (node (node (lf 117108525670547) (lf 918844284475113544) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 954863182198341686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106587207) (lf 7453340364479616499720) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211559) (lf 936845486496284720) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 1116978477548339228) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 1117004865827602496) (lf 12685107357) (lf 12685107357)) (node (lf 13134550210374361710628) (lf 936825695286984716) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342673))) (node (node (node (lf 4630618117) (lf 85767946993675) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 1026937269984591912) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035937878814244998) (lf 9150639029324633423974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958063) (lf 891795196571336726) (lf 1958063) (lf 1958063))) (node (node (lf 647199) (lf 128649974415371) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 900822184887795764) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132620) (lf 6125012661583527231496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023615) (lf 7453367401470543560740) (lf 2023615) (lf 2023615))) (node (node (lf 12215050374) (lf 1117004867103031372) (lf 12215050374) (lf 12215050374)) (node (lf 9076653869361651925158) (lf 1035927976699150390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 6493920523659648335884) (lf 8120901705) (lf 8120901705)) (node (lf 3178801) (lf 936849884542795832) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 1116978477548437532) (lf 4228112411) (lf 4228112411)) (node (lf 35738356228145) (lf 1035953265466703936) (lf 35738356228145) (lf 35738356228145)) (node (lf 108203214782563847118798886) (lf 6272586620770541846548) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163))) (node (node (node (lf 581639) (lf 9328656424) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 94563771777068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 1103483074916057126) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 7010510430214329516058) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 900822184887795723) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 109957203165236) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432137) (lf 7231862342004387381256) (lf 14027432137) (lf 14027432137)) (node (lf 3227913) (lf 7010591501604692099110) (lf 3227913) (lf 3227913))) (node (node (lf 3825475593) (lf 1035953267949748324) (lf 3825475593) (lf 3825475593)) (node (lf 35737953542185) (lf 1026922976333267002) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832803997) (lf 7969687071156861091852) (lf 14832803997) (lf 14832803997)) (lf 3391803)) (node (node (lf 12013854883) (lf 1035913683048022044) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 8634031099575349706824) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 7674566191972782178324) (lf 57731273498697) (lf 57731273498697)) (lf 3441003))) (node (node (node (lf 1138699) (lf 837764092583575563) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 94563771875372) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211819716) (lf 5682227753418909384712) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007269) (lf 7969822190140798730272) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 112159514787904) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 125351037190196) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 6789167505832317108232) (lf 1744981) (lf 1744981)) (node (lf 3408153) (lf 7453277332776530870314) (lf 3408153) (lf 3408153))) (node (node (lf 85772310036618) (lf 900805692213231644) (lf 85772310036618) (lf 85772310036618)) (node (lf 1531963) (lf 9150620990736868098106) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 7453250294686092181516) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 1026915284114751620) (lf 5771788328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943860034904068) (lf 9150639012831959007304) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1630363545429098538) (lf 7674728321559367811092) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p28683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c24e422180ca088210ec0650439086e032821a843f019410f4277811a09da137c08d04dd09c6046827084e702341394f71811a3dc213ac08d04e91466340851880f7018403d40b3811202ca058c089016102de04480b68b4f19fc2d345af8cfe16ba2d5c67f0b5516b633f85ac8a3b1a0428e45178d02145a28dc6810a3501de03080768d5719f43554f6781163d9a0bfc08b02fd060e04581828883019c220444380ce110a843c6930d4d42161f0843c9f0301247c04f8980963e227b0c0651ec106b60d181ac85430a8435c508385b20332840c0ff027541fe30d86b8a0fb1d4439cc7f10e7141ee30b8656835b039c0e5413f80c604fa0d5c1ad0d6e06aa09dc063027535ae6b5818b031235226b5cd6b031a377283cc6290971111603384449fff0e741cb476d8f7e1db2390c2c1037e0e047ff83b50e421ff43b4478d8ede1e3283bc02d084d41d6045906aa0e70194197813aa0e3114c812472f8e5e098a7b9c08d1ee51bce030804900ed030637980c080e701140308072a0df01247c6506d80923e8a835c0f7019901f6025807ca0d313a432b5067891e28b2832c0852039418e3be86daa0a3016404386d320a1403e80780c0a0c30aec7ff4789901a1e2282fc08d058e033224dc08f09351bb602c80c10dda202c36d80710006411a82ec2ed0199416e03282c9019941662718656a09b06fc041904ca0af0f0c4d7504d81fa0c6480e449fa09a127a82ac59503fd414e01a809ca0a3131402c83d508aa10ca378c6f10181413e3ca84d4a09b008c066504b81d60aba378c6f10dbe01c237bc6f70181412637680c0a08f400c10747f5901e1fd4332501b87860ba2807d01b04211dae3f5876a8d970044060900f0d9504f6031813c8ef71ff43bd504583ae0aaa3c3c76f0f0d410e7f2902ea083075c0fd46ef8dde0302808c381018240440bb4f7f818213647bf86eca07f0b34327503d81d20bba80bc1d5202d097e1c0825e9fef01947fb503b810a097a3afc80f0ebd3fce03080471fe53f9e17a8fe6a0731e7c3b786eaa06f03a414c82ee8da31b443cf503585920862395c7f10e553fde1648ff68f6b203c3da46f58dea03023d1c80f0f4540ce17a830aa0630bd41c2502f85ea0c227fdc0e71ff51c76072871ca05b05c4814500580c64012814c2f520511cbe060900f0e5d40ae3fe87208dbf1ff436f501d80b6030480e8138a0530c247ee83848ebb20443ae47418e5e1d0417246e5901a1b927fecffd05c9402e332900b0f854086406872ea037406c390501980ba4082392c0c101361bb440586e28e3b022402280b08da71e1c368c0c10da61bda364c71d0e4a1b2436886db0f0a4062813c6f10181406680c8070a04b030421986f10f031ff43c050238e4a1efc3c2502183a6083a171c09905c61b943a0c80d0e81407e04780cc8df31ff437c501d8df2406e3fe86f08e8f1b443a35019800a10ca7fdc08903463fea80bc2d5202b019419582188e131fac384500da01a1c72809c80b0e391c1640687048efb202c3be50118e0a403e40686ee8303022c0c0407381ca01ca37dc6fb0fd61c8a806c80b0db5402e40887f2840b02341025009811e127a803c6d10e491f7640787dca00b0cb409d50038e4a030436886f4840b0b4413941fd83fa0064102500188f601e20c2c08b03093ffe0e9820c830b041c0c24ffd81821cfc40586ec9ff701340584ff980ca0b547fbc1d5043101e603080789feb006c01781fa88f3012c23c4ff381da01ca7f8c08b03093fbe31e86c29fdb1a04205855d0a2d3f767ee875c83bf077c0f0867a9fd702942614fe982e2064a7f3c30b1fcb20043a6c80f0e993f8e345842f0a453f860ed80309fbf013c0ff475790221d5a7eec8110e953f6e27a85049fb304d419047f78fee19927ebc7110f4b200c3d247b38f6620443864fd58d221b0a380c6910d5319f435446d78dae1c027e9c6910d4d3f462178fcf80de344a36cc6d90f6615327e6c4e30c9d3f2e281854d1f931e847e3c8110f653f1635985650c9d3f0e07982ee8d4f19f435346d58a46123c3d8854d0daa1eda7e0c7a10f5b20443d64fbf872a0e5c18182709f7b3edc33d4fbb8e221d3e401874e9f7313dc2a74fb7805600b42c94fb58ac202940e481b09f67079416982709f630b441374faf859e09c27d6c52d1f5713cc2814fa9802e00b42104fa7872a0e6404681d705a209c27d2c1d7052609ba7d1c06101de01ca7d0c3e109313e7e04783e1093d34b67cf8d2d08a634a27cfcf991a5e115c6934f9d85ca1c74405873e9f370e741cc4f9988c61144695407580c203b403a4f978fd61bea472c08d073223920edc1d903b619ea21ec06708793e5632786571f270b340664f91820a13f27c7c559097d3e360768f8b80c201ca7c4c0ed00c211ec03a4f8781fe04927c2c55909853e0e33e86910d553e0603080ef00ed3dfe40587948933023c24c45718ae21ae27bdc08f07b63dea21fc06708d60f6421f4f7d80c211cc21f447980c203c423c80749ef712c424c4f7988e610f27bbc56107421ae27bac5610d713dce16982729ee307741374f6f891e18027b6c8010f8b203c3e2466b8cd618a47b5c5590d713da6247855289d713ac0664f67821e05fa7b2c4f909f600c27b1c2fb074e0e0a7b0c1dd059e08827afc4f70a993d7610583530495) (ReplayFast.packedGroup 6 0x2d251bca3f146e0fcc51551638cb2197c29141e383c6079433d51618cf607941cc515f810a0acc37a515d83aa086a8adc4cd07aa16f421c5159848e454477544b38ab212cc35c515781e603328aacdf708be37c2147c2c7051e075c1375151a2a2343c1188edca2a7363401d8dfaa2a30914115824319f1453e2bd85a0a29b44f4066808b0731452e25284a31a8945266a681511a65451e30a861b09310c9607a80e71a950c7618e865d064945160298128a28717341105141837a03f40bb513f85960ef2318c5fb0c6144f604682d1019944ee7cf8fa12273186c3075137821a3fc289ac057006144ce26785b3086544c6083813aa25f0e3c16883bca25b0e3c7d8429f853e03a405a512b8af21672894c5570d71449e2ab8516825b1a543544127825a005c093512587da140a891c6750b4d448630b86b8a23f0f84220511d8c4e1ae288dc61f0cad10a62c381f70b51107e20f801b08514466353866f0b51445e3aa8308a22b1e8c3e2859b0cbe140a889c4110a3944460798f94a21f13a42ba43dd8cea16a42d3805707ba1082886c7db0e69442e20b85aca0bb3f74819496f84d23e6a4a9c5830c19244604180870aa613d4475c7b70f4a1412449c1210a3518062c38585006112b630084ac902b0bac82e44ad92a6205425687b8902b254c3dc87e111d61ce440a807f010202142b2865305ba24444b786c3059603341768289112525be348896e8c03254c3dc87e10c0144261ce86b892df1b144b7510783920332880c4f70aa9254e8808952a20b04740cb51038e7a0a2a880c083010e154287fc6690c1943f6134860ea1f709a41c950f98f221ee24b4c2f5070d25760eb8270926f021c04288b8895b12b433e896f0d8a2442422c4ef0199180604380850c5618e430044ad8fc223ac2568845112523ae04380850c3e185c4ae8969117315ec30144ad810a020439c828905ba1e44043865709a212b42718936908b020c04080850c461ae41d0839d108a23ac45c82f5070e1d8c3898117032d180630089688aa713d42a950f780ba1e143c09007204e002410750f5810e13343e050f38d6a1adc25c50f187b211b421e50ef80a202ca876c381076943ae24d900907b63e12831c43320c601c26c0c2b9058a3602874c1c91ecd439e07a80cc875f0adc1e183aea1cb19fc10050e38072036c123846100e143862c4860ca1bf0adc1e186f50eda0eba86ec55b0369436e31484c0a1b316cc31750d78cf6076c01885850405425630c90948e8309ec0e887408e630aec0e9838106321cc223ec47d00f543562e185c90cf5164e2c9867aa1a71ad432750d18abe1ae2867c3e507c619ea808c085057a4042397c085057a0e0439750cd8ab212e2865d00d041d4326094855f0361431e3f387b70a991cc63988262a18b0b2c7e150c381e6072a860c2cd0d8542fe0168444a17b009409d50bb862604fa85cc79f09b142de0c58e7ca16b186c30950b3802e3e2a858c0151f1542be2c185a6a15b185c855c6390c2142a616682eea14f018c06650a58742188c15650a3859641aa850c5890c25427e31086b8a13b0c4c09d509b827a00b421e5099841e003c2195097856a16d431750958b06184a849c6170c25424617a8382a11f12a404d508d884a18947c7508b8c7e0332829c3d908793e7631284b88beb19f435c4435856a16d47ce820e87fb083c38f87270ef21e1c3ec83fd086a14bc2fa504f8f82413a828c7650cc941361ec8444a09300ac00b81faa08f16c42225023901e40ba80dc6df00e1203e367874a8e63203c398500f8b6e0aa61e88432854b0aa435a82a48e830acc3a08260834f069c0584f9987b21092472c32d027d06a60d381a90d710a8e1ef83dd0cf50a8615182a090271d5c3a54811808e3e2a171c2b50446035401e828105c5203e81590608ecf40843b3434581fe04f219ec33d0ce60d12406d02308650b8e04082e290170174823480380ba403a3fec4cb20a11b2602f86c88e430174390425f810a097a3fdc2b720351fe6160904c8fef022c47247f180ce41aa3f7c08120a51fb602981fa8fd711947cc407180b201c20bbc08302ed083602e820c813b020404e4261810a09820bcc08302f105ee041817a886b017c21a443380be10ca04cc0810131125604384948863017c218443980be10e221bc05f086d084e02e8212841f0174107421180ba084209cc05b0271124e04384928137020404d409f8102027a131c08504c51f9e40187f68f63200c3d8475b90061d6a3e3c8030f8d1c3e407870e8d9b1ff436647d58ffa1f5238cc7fd0e311f0640590488eeb202c3f347738eea1dca3b2c7750ec91d563ba87548e7b1dd439e472d8eea1cb238ac7750e291c0e3ba87028f771f043dd47a98f821ea23c9c7c10f251c4e3e087128fc31fc43f047d18fe21f423c8c7f10f211f263f887c88d9f204436747db90221f6a3e7c8110f9d1dbe3b787ee8fb31dbc3ec479f8ede1e7a3dfc7bf0fd91f5e3df87d68e371efc38d46c78fd61b1a38bc7eb0e2d1de640687788d8f204c36346658ff619923f9c7f90cc91b3e3f9866480231b3c00846cd8d9a0042844c381037e0af41d7506180ba418281ac06520693ece0468fb29f5f02347d74fb1811a3ec27d2c08d1f493de60338f788173022405c40b5811202d22d4c67f0b5108660328218893b)) (q (ReplayFast.packedGroup 6 0x50466752158cea146a7a7cccd19a211246674f49889232d2748c45324653a2e140809c9c7b48b47a446d18c3e471a26bc6d109ad381e91a8e069c2309647b14d31873e05fa696c7ab0eaa0c42691cc971be611546fb451580ce018471e8d3088d3111c7088d231a5a11a422a844f08b214547454565803e004c90a45158a2a15947a74e8b9a5a11a47088d231d163a4491d8574a033074c4054e919a4634b423484590ada116c0318e91029239127adc1f106223d4e8cb85a29d17111c22784591d163d646384e8b88b2116c22784470d72483c7a94e3d88b2116c22a8f5a88d3348c69680671eaa348c696806700c615b42348e3d02923a2a71fc2bb203111a669684690ada019c746806300ce052471f4d2d9a46019c03092371a5a34ac03380611a6334b4698806700c234b42288d2ea477007c00981a50245145601180130a2a156421052379a46018c030856d246e32ac68c814d199548e631186b8a3fb088c8fe52379a463f4c1be52158742048a7acc02300261a0433f84249a4715a47089215246e348c91c844900c23d6469252399c22485491b8d2300c234ba691c06108a611347ac8d22a46f4854708806700c2349c91b845d1eb23482903c699240d48de90a806100ce34aa90ac06700c6485422f844f0ad238ec2b581491d1148567088569242a144c03392371e92116c7a8523780ce1154916c4671e953d6628992149eab3d5423284671eb13d567aa84691ead38467088067245a381c0338061246b326c2338e0aa45b384403080671936382c23485691c113846916845508b6116470885691c1d48b6030922d08ae3282916c061193e15a49168c9ca46711346914e518b0216a2687cd0f19f135a63a683108bb3176433785d49ab33564728818d1ad135660c781891ab1385e03380631c2e050c6ed520f8046004c310861f084532f634b920e992307bc8174c81992631ec0c58c9098ff31fc640818d197931fe0c7818918fd48c63e2922f83e2168a916c06700c232842298c9aa0c7003c0019062a4571b041a3522980ce018c0308cb908a632c2913c06700c233542298ccea44b187c2d352238af2166a76dcc9b0892326274bce9704723b6a910c80f0611487e88b912aa43b0bcc0f7857922561a34805521b9946054c66552198296323a90bc1411955485600f80130251368e6d1815f029205546d54da3a42a37540a78da2a42b050c0ac8e12a427084c37d8138a42332d40a08c9c9a1f088c6874db3829205546d9520f80ce019431e85d89c87116c7214c958b6e3252906c22f19b53326663822f199139c611a82471ce145f6032806122f9482e08d90330ea61ea48c05209a2e240ca903c06500c60edc17e8346a40b08b41138ea2a40716042eb516f8d6245ba900cf8b003208628ffc6090c1617421d7c1bb075d47f615a880a8d931b2410751fb84ee09c48fcc2fd23ef0e741ca51f587a2112c21851f3839e47c6161820ea037157c28b5001a0361e62170c04505c139ee02590009cef39ec1168e76a3df0f6c24c51ed8d321b0a8f5c1df043147a61df824505d13dd61cf8f74a3cf06f407e8138a3cb0fa433d51e38576084a8f0c0550846109c2898484a31b042c09d4733838204e2170c0e500ed098604385fb03a60984107918d0e4d098617082610e6646363b7862e85c30b848c6862ea3bf0dac1b08a04a3bb0e848edc1b121ba04047f851d98fc21ee2578d0eb1f1d27463ed874a933704f41a348ad891217f22cbc74b0eaa1b3c40485970d4520de41b81170236274241bc99b02322bc2410c8ad1042046c41b48ad8232045c45651d780c604f401280cca3ab153c3d98194a37f025c8df51d3808e01e28e8c6950d4d0c361fa85090f4e1eac3e487550b42198418651cf87ea47362bd859a8cb7196c32e9174a3970fcc2f4859aa3931ad435981b1035e013405a51c78b02169a8e2c5df0af2166c25591c38f261f2a8e0c403082a00c28dfc1991fae141a83bc01720ed46f60f682df05194286047808d214146ee1ad820b1dd546e62bd859d222f445c3e650cba19601c28dbc63d0c9d3f062798fc0a11b023c0448029002a423425d51b5823246028d9c3a51fdf1a5c7f751b183da168a8d7c761070946b634986a8a3570f5436551a9804e08627c1c5431f05461e2ac9186a157185c85551a787ee1fce3f991a58f52140a8d1c61f0d7146862b084bea33f18dc328519d841639728c3c621230d466e2a08516a33316748cbc7c90ea1465617981170615464e179830aa32313348c7c633231b1efc37a518b9b9a062c69c50b1818642c28c4c74d205d21b68c481eb03e221b28c4c85503da22da8c3c08f0112138c25f4d638af616726aac08d1aaa358c0c5818d1ba1358e6aa8089011a34f40c48d62a30b15ec12c85fea307123c2a648b1a306046408b88b0a307209408d883a9fb31a3c7ec518189e614c4282517f82e2256a8becdcf192608d46f14fc18d1e04d429881190a4a3f04282517b84b2123c74f51798af609648bbc48f0c0545d62829173861645c63aa87aaa19302240128015011643240d5516fa1ca0ab28b6c6230555392e3e4859a9b7f07b48954d55811202340458d551c96063c6df50ab811e0234855516b8ebe1d626aec18f031235728b4c6390ca535be0c68d6ea2cf0b3c0ee821aa2cb0b248ae4a3f80a2) (ReplayFast.packedGroup 6 0xbcc4079204a5b70bcc34686cea5b30bcc18452d7a32e0c4281fd03f0cad4b5608e8311238a1d4c1f68713098602440cc52d3a2e649ba968c6a10b394b3e0b6839aa59b04d4965c7ab0e06059a26fc4df0c9d4b26179834b06114b1e179834b03e20c22962c3490e014b0e2a386a6a38712bc8e191cca22f0d4488b8d6ea5830bcc1a88308a3cb0f9c8f252bf9ca2176432a924d1fed4af60f48e50a577025c25752b981ee0bba95bc4e90c9d4ad62348830a567465c1875275a4ea26ea958c6630a0d4abe268864ea55b1ea428452ab869a289a954c1ef22554a9e1fb8faaa54b0f8424e52a38d8a230a950c4f509e6308a94fc17f1f351ece3d98552a53b0f9c8044a518bde178c528529b8522194a505c35106ce282a449c55d0832224a94cc92d11ae0d2c2345297961e1b1456a5295805a006c094529380360802948d1710a054a3e1b1835116494a36089830a89c31384066528b902a194a944c7a90f954a1e34b85da87d30fa4942c3db0b4d4a0e1a09281820e05fa93fc80124fb1d343d1927b8616198c282527982da47da93bc6930ba149d610583229f9313d42a98fc90a0549ce1af836314ad1ece3d991049fbb25a47ee902ea4bf1f9c3ef8602a49f0fd47d652058696464a20dc41b240307e42d651e989be103424151df8eca0e1a8eecfbb062147166968508a37707741678276a33711c42ec516f820204aa8acc55b23b9450e0349158a02306fc808472f837e1cba876c6ad22dd4366076807a9cef0adc8f44e719ce239da847c5e5237542361f991c49f67038c1744f71857a43b27a8c4cf21b110d611784348ffb03743fe4e918cee497a745c4d1249d0a9e30e82a69ceb00f47454e6384624812730c2c9240137be22d8e909bdb15648464d9d86de477a6c1c0d7211d35fe165915684bf0af412f47fb81be1fea6bdc557233534a601d8d289a1b041c09e496185ae450a3f7c0d10fdd254e30c895292ab0b447a848ab8c0e3eca44ac2cf1ee1011630b8044911309c416982c70ca917562de85d50959213e2de86c88173020c0428968808b22ac04180870102021402288950c3e25840f8828b0e6a3f1c4aa40459156188c30f9275017207f40438085010235fc30f88890c46128474f884f053e3c2c0228d05048239d2427c085010e3a7c0408d7f0c3e222431184a11dfe213c0728d05047239d2427c081010a021c6bf80831cc602dc05a819d033e011473c8def02aa341205cd2751156187c311808701023ebc6f680c704e200640eb80b901d236746bd8d75045239d205cc61f010e020405c8d7b1b0635d205cc61f11121284041808701ca02e4686819f109d37b645586231f5e49d430f8ded24e607f47305273858e09c4010905e9cc302040438d751af6187c6c1cd83044639d272dc2d3019937b67d7861f111212840418087016e02d400c8045009e013413882c7109e34367308e5b1a1a39d2427c087010202140ce8ded1a1a21ac42792731ceb21ac0f8884e9a1b3434671822d1d51343611182271a1937b66f68e7502aa33ca93ac8ab1112128424d48958c4622524aac55112a9440e0f8828a9273075410c49338a8e3f4a444c61f1112188449948898c4222223f2c93703e2440c3f248898c46020404288890c2e07c449c92738516443449b527185fa0cfa937c11b230149b60f7884ea4d71f1c2ce48bf8fc615563dd85549157185c45f861f116a24dc3f18793010e020431088ab095e188c43d80850fca1cf49358599051549ae311887b0c3e22d430b88bf126e1f7c3e3857b0b3a07b44295269874a47b26dfc5e11b7d499e164821ea4cb17840f6824d2256498e3e28728a4c300ac00b8200a4bf0e541cd839d1f65069e07381a6a4bb075410e525b8932425292cc6770bad495e2c186190b51451e8a3860ea4ab036c36452538cf20d0a831c0eb016d1b2683186c8a4a3073c112820ca3c7074c8f14e579e723d142fd8f049adf0fdc8a74d5f9abe35bc72b4c8f8aae14620aec15d191d493e22a8e3ca49b1a6c2c085d0a4970dbc1b48ac6a4932b845ed811d1389491e1fb83f5145149160878ff09f0f011c7c3524383ae07fa7d7c1dd1f5d48ce160831510053a5e74b822d24654906021845d0b320fea91fc61b0b1e125c306523d8c460bba91dc0f303960bbc91cc55b074248e291bc5d90ba20cec09d42a784d20a9a91ac2c904353dfe15b80e31efd48a602880b09b6b327c0a78db4a44f1e6426951f180f2390e00d843c8fd716f48f8446980c61fac2348e43244e116422d8e44a44f018c0308cb708ae32e28fec5610369390e2b4806300c211a4721922919691c66373871903e9390e3f5846900c611547214f558aba146a28ac4f50a0511a67aa851508d201848fe81430ad615a466851fd828211a27aac46902823d527d2c1cf23f93d563f5851508aa15ac913456f8ade1ae27a8c3891f4935ee04080871af5385e2278f508a2b11a40a185149abf063c0c48d5e8a2b11a40a387eb08d201840a08cd30ada14523f5d2351c2e1fac033856d1ea948d62b58e169c7b38f422f84611ead48b614b922c9c2f11a491a81131c2e1faa91ac46902aa1faa919c2271d4d48b6009802103f534a60c780d301351fae0308067245a349c91987eb1a5148ce030806708d2018c65881410ad6333a916c06100ce018c65884690ada))) (q (q (ReplayFast.packedGroup 6 0xdcc35453b385fa4dc29d8c3f7278d4d1e00a8129268d0c3608d830ca6f34b1c8b88514a53307b451d5291a76e14528d8d299118539062a3910e912f1a54961475ba73e0a3235ec693258516862bd81f105e64eca18ec39f0b421a4434c889723624fac18e9291182a2a5c6108bab27fa2cf218ec691112e46c41cf93b10639149e6df939f23790c7634893eb0d3205f409d8697182a2a5c6108bab18062cf460f848f06aa0c740b68f690f6e1f1c6df8a40863b1a5c3488c1f0d322cf46108683073e0e5498a8399074a1af40178251093a22e43ef81350eb61ec42938e410b7a0c728d8c6970d2230e460c8c25181230dc27993790bc2293a44bc667278916861cf8897236216849f593f327ea4cfc948d3ff155a2f1c6088b5307ee4a4496353ff8af64b9c5cf8a93180e4ebc59c53f5982a2a5c6108bab0af64ebc99f8b3ca7e7225c8d885a1073e4ec457a53ef87ea2f529d8caeb25ce4a5a2d0cc3918322a946128c090af613cc1fb85030f4e1f242d081ed149d4da69b487a092eb0fcc4ba51b1a6664dc24bac5ed2361225e1cf935327e64ec49f593c50d5a4fd49f7933f27ee4fec4ba889711ae25349fec57b275d4fee27180cd27f3029457853f7877218fc36153af8d1e4ebc96353efa7624fac9e286ad27ea2f1c5da857b27de05b499f8b2b27561edc2a753f58ab62bd44618ad714ca138c9fa816d0a9e1edc3dc87a50e7214541f684c3012246f450253b198723064612857b09e62c1499f931d96924ec498e53f5873e0e541cc8fb522794fce1cf93a2a7e3441c2ba5299a53224629f7c39f072a4c541cc8fb527db008489e53eb89ea13dc60a48f788d223da455c8ab0d854d061dc934107254fa627280cc912719e444951d9a3b23da29f3c1d71fbd4ee69dc8308a56707c4959914ea7cb17f48ec8550a7931a249e44405880a146a9f1c6630a9d4c661db869926314f865de835f149d4aae95593df9b3a2b5a9eed31116094f6e244854ca7b3188426153d7a3b222e29ead03909a54f4e1fb8d6f251214529e8c63d0ca2428c32753cf8cb216729e6c7b50a9d4f2e07182b91ff94f2617983510d9e1fcc2cb87ff06121664351522185e60d4491053c78d1e1fca9e2c6211ee94f0e8b88506a7834da43a553bf85e60d3c96953bda51235ba8bac11b0a7645d29ddc7a90a294ee68cb914ea76f4a248a750f9a1f212aa407cb1d172a2b2434784f705e6203c9c446d98db21f0a995c30b265614929dac06f049d4b9608d92e4a6330bf498c927082fb0e7c015817ca7671b3c3e18d62a7631a3c9d7c2f3101d127e047849ea75b046c185531183de4c429d5c2f30d1e1f9a9d4c16d035d27fe898813b00560c1498a49f593ea04d44ff53a38ac24e8a9d3c5790fe94e960f882df05094e8e31085f4a74315ec2ff5161a2c24c529cfc73d0f99224e449840526914e7694687f4a73707c48dc5265841649929ccc0ed03694e5e3a686fea3cb47948045395a3b217f29c9c06701994e4601784fca71f141c94491cca71b177c895538b891e12aa9c4ca7b163a0d3c9c3c1f125b14b9e24783f70a2a3f243d3816d0fc24b9c1cc53858546108a9c1c6910d554e0654081ed143d4dfe32b937da0da120a9bdd0cf08894de61fb91a4a6ef0bcc27a9174a6eb0134094537385ae47aa9b8c3730e014dbe2d3805703f54db634584f30fe54dae34b86c2a6bb05b49ae53699f8e153a979c2f303d64bca9b3c32b07254b4e08d92d2a6670edc999536587e23eb29b1c5810b554d8630f8e50a6bf187c2d740118e12004295ec61f257902d60d781b301ce02d29aec4f51ed14d6e00c802f08414d665c483f1172d4d5e1ae89f506da2aba925d24b15ce0d845c8535586c60d9c50d48a788d2229a135c02103ce09ac06653538116009c98a52ab86d20d8495553519c6634640a48e7ea69f04f419e534d8d121a1c559534b873e4d24018817d82fa4c5299fc39f265e05f41cf813d267d4d26181830500614d1e045808903654d16344868716414aae9558b2aa687402426046ab86e61aaa9a0c2d30d854cfe17e83b70d324c641a348ab872622ac33d51a38cfe468a946c4f10cc64a3428d533d8c3e17d299dc1eb06114ce610a9337887a175a99ac67f0c4a3dd2999c69505fa266e1cf8393072a3ebc0be899aa66305b4997c2fd076e0e52996c2fd076e0e4a995c74d0f5d4ca61ed849ca46348c440053278c4644221f4c3e909394c9661e8bc7155a2ffc61f8b5303e2177c9649323a32e44aa990c2c90ca14c7e09a8e20a63b2a945de92c716914c6e016801b02454c667d78392a62f0db44ff44198832130a98ac399072a0b441385313826a07c4710531183e227b2987c2f3069e0c227b6cf6d0d454c3696b914ea617466418852638d8a2ea2125d26304954c2630f864ea60f19cc2eb530585fa0e6a96ac1f125a946968d291cca6070fd48e791a5a34a1f2a980c4f525ff13cc61252fd83e207bc4f54feb8ac23faa97dc3f71f914be63df8784a5ef08642ed4bd387ee0fd45e952f582361412979c34d061144561fb9114a5e300bc13852ef89c6126a976c09703314bae1b18a20a5d31b1453e8ba5174e2c7c0f885dd05e60d4490f4e6181de3982973c25111714b9629d830ca2e745cc28452e38fae1e12956d2ad0f954b860f483ed23894b7e2958fd2a5bb) (ReplayFast.packedGroup 6 0xc7660a853517c10b8e7a9830882fb38e465784551c6d004618e855b00221a740be86790ce60c0c17e85550a32145c090837704060b8c1b48eb703e20e3435f84230a1e008c9fb884527e11afe18e801102fa156c33c85550a2e1464171869d05fa0ddc181812104060da475b81f1071a061c1bf84470802127479b84e9221e3cf40cd81a3210213147348d8b1c66450406b84a50e161e7c26a438d86d2102c287838d1125143e362888485c705f4181831d0ab619e42aa85190242080c008869d05fa0ddc28b839f26ae3adc35f82e313fe143a171c2fd08160b8c44946bf811a022443e8f0304fe362a2aac17d05fa004418e8681073e15044ff93c50a1e0da436293450aaa2e3c5438b9d0bd20fcc91886a28aab1b149a2839f13fe1a741bb857b09361afc443880f1c5e15545c381351635143e9ab869d06ee1b1494b8acf155e2b34443849b09af04d4717417d8a1e135c18e8681278a05f4008869d133604ec1b483771c661b1444e849b0d7e221c79b489d965204d45d948878af6123c40745558bd23db48e5450f863a150426b8681278a00444cd83690a1e1b149a286a310021f143a693890aaa2e3c54383f3245d15562bd91cb0aa91afe9d88a808aab29e49f78b1a8a1f0c742a080110bd217ac3628a1689af0c74008817d073e4d4c34e899b0276135c1bb93571e824d5c34e83771c6617ac4fa44d7a69a1a742a0935709ae1a8c40087c50d8a4a5c9f98ac70a1b15ec8e544d78bd217ac4fd43eb8ab6102c26e8fed0a3a13e42ad85750346402425d438d88d2221a05ac25101690b8e44e88a706ae228205ac4890c05028655581f11619010e0f881ef13e5004618e86810ab60e7c35c80a10022010c33c8673060614649fb86c304e2192417183968087156c340839f0d7200447e9817d072a266c09d80430ce2146428b819b06ee4aac2ba847926a1010e1cf839326a6156c9fb86c304e2192401093f080231a049e283b727060044182838b02761b0424d80b480230ee42ad8681073e1ae49a98011008614641c6819b0aea443c9078844871b0e7c35f9160808700441db817d02761a049c193c509f2143c24e86c100860e3c05ac377255638cc7a18f371e0617ec5a981351859010e2ad839f262a006405a40118ab60edc0be813b073e4d4c1dc8681278a145c28e867109f212743558377255638cc79b8f2b010e0f4c008819b0aea443c8d888448023016c1cf818706fe3e9c98a8e691d6e07348a080fd00860042171c19b0ae909ae7508ecd0bf63b42050c55b063a1a041cf85410a864cfc4ff91b106ee4aac9e280a10ce60c0c9fb827104d63fbc1cb9221088615ac045849b05c606d41708fdf1cde435c6fa8d1502aa39f2171c6770cf2048428983eb269109ae050838d063a1a049e2855b073e1ae42b4856b0d8247240d880e90ca9028618e8681278a150c2ad933f25560ddc2a091b1073e27fc05083951fde0e4c0b6922104a209ac2b581b505c2135c28d93e705c5135e0288a3f0846031c97842e389e219c4361862b274239bc3f193dd21ae1552135c681278a0e7c9a9849b0a823fbc221856907263ebc1ca933f13fe150c0c381210a1a144c0cd819f115619bc35d83eb2696075c13580cf05c603bc73790d727663ce2171cd1109ae0b8c6c08f27094e12947944d81810e354c6bb8d871b0a360402d81c10b7a4642171cf111d063bb46c782e31e49135e0438e211d2a3a8c6b98ead1d6a3abc02d81c1056a129c26284d69a233acc6c48f0d1e463b9473e82e387860b8a050c39f063a1a049e285410a86156c99f91b113fe0ee4688856b035e06d41c786bf0d820b848a680a101d2395c9c2851a9caf126c2a192ab06ee150427c850b087a07f49898e571d3a435e9ee848f1e4f4a645494e9d9e5e34547868f271e02113c13d8a909caf3a7475d85fb1d6534461cf85410a864cfc8d883b9264a05f49a98681278a4aac1bb89ff02421434289856b0d7e1b0424d90d722c24c4c1c780791cae4ecc73793dd0b32123c7948d1108ce2f529d9ceb30b323c9a992c4ef22994c4e5568b0f16a64c4c61652e78af617f2737ccdd1c4205247375221a64a2c3a8d3c4e90909445e2478c06941711a4496459790021a8a18ec31d14160bf488b86c50b2e2ea288bca0b05fa19b4178831d0af6488436293c5234e445c27a93c914ce2c740f893d2a22f2a045918b9703e2445a8d3cacf155e2b2427a8689234d498e09a8e3294170c744cd926325ce1b142cbcad517762a1c59481f114160bcc27a868906121d4c2cb93baa5cf1b144cd92e714b22a0453384f527914b9e4cd839f26a64ec427a92e727e64f2446493b316394f262bd93c8a7e72b2445093b2a7632b3c59193b106a24fbe179939aa4c70c74910926293371a641db899aa4430c742bd86c524414ece9e286210cce4fdc9fd522195962e8c53e81f117421a1c27b9221267e2c7a9d8c5eb143d4de61db91eca63b1a6c2e947f389ea13cc5d6431d863a4ecc3f94a6d87ee4fba3f9c66d278a0bf417893f30fe629b45568c1118722d4c5e383f726f129b62bd931d09ea4fd454e8a93276229b29fac4f50af607c494883f716722e7c9d78c068fe72bac5878abb160a0fdc2bd84f50fe61a3c57e53f3a7e62bd298ecc2509e64c729f9cc15152e308459e8bab18324f1e27b93fca76f)) (q (ReplayFast.packedGroup 6 0x3a7e080817e8663123c74f421f843e086c19881dea7df078c1374fe58a661a1c2f783670d463f9499d4e0b9c1e11547054db7829236da9f6c1e31f614fae31186211522025c5ea5219802e4faa1c2c2fb0709055e0ab81c31b46486466553eb805a108a398cd431a6634d469d87311a794f9e0a0814b1a814f8615982e8a7bf012c23c807708f615d223ec0f108f94f76024820103f6189c2d353d383ba0b3c10c53c9808e04a29ddc3e108891f662da91f30e4e1f642f953b38016003c40553b188a2134a8a8c61922a14e2616b821ea70b04748c9536f85e60d4496953578c7a17429aac4c509a9204e40992c8a36f13a48db53538b12174a9a8cf650a2d49561289090a077015c7684df580d2266c6fa4fbf8b7a16d4799478d856a4952249c39f072a19b41cb808d1eea186c3148fbe813f0f54265805f010e06f437b86ef0f1a40843728493207605c404f534d81c61352378c0590de14d2e0468089054a2142920c4a3248147d6263852123e94bbe078929980c20332942c0ed0ae948c61f08f9f227616242225215811a0b3c06651c789960f54218519188d6414a0f2c27304de0794306517587a2112c28083f89b5305540a48da8a2a3160c307510b8c72194287ec6390c1d43ee06d8070a1bf189c8e34fbb8ef60fea5a3c589168d3ece7dd81929ee3182424e452389e6148a79ec5dd22553a160a1814119a939de17a86ce9ceb0bec1d3831e982b019c03280630d36454433b8346969f0e7487d4b4ba42a16b25a3c61d21f92d0630f8411238d2cee24d862125de43aa59bc5cd1c712cce15c8fb2965306fc7b84b178c2e3cf255cc0af1829106e314841a94d7189488542a7873a0a9a4d1c0d51ce910a6313842891ab021c8c844bd8376437a25dc4bd0d6612ea469c2b70dea1d1c73b480d8b7a20343f5429fa4622ca414f89a3038a29aa14fd34d250a150c59d934b25324d445a3854716662d04279852b16961ebc7f18b4f11aa234c0668e85166e4d943d08fc70a9e05b414f85f5073e2ae458b836105ea45d214fc6b5035e06c4026829f1faf18f432a4e85814a3a12535d2850a862cec9a5929926a22d1c5a084f30a8e14ac33e81191fae141458b87a10f563f1c38a854d033202445358e858c420e32535cb3b16662cdc1f884a5012e3a14535841f0c4e44229a8c56325094d36348934b25322d1c5a093510d824d4c2ba86b70ab64bc458b934d16514d4e9a88647169e2d045a384f7269614ac2a3854316662cec5a587af1fc54d465a08b4709ee1a449a592991faa0ee416a8b29162e4d342ba852b0a8e150c5998b3b16961ebc7f18b4f269f17642e9858b08794d362ab855b1676268c29881c51fad4d2e91893418d2215a4353533f8d2e191c361532589ee05c42a753178c3e4c4e9e88fee9f3b04748194b4b8f461ed49898b470a2a15341f683f107ea122459b8f9d16954c4e2ac850307e22cda97fcfe91f7640ca978c6c305a64d041cb810d02fd4a662b5928596521b147e98b52a463485c5a94fd789ea04642828fd71fd148861669156a42f1b145944df982b237e468c81431c65225630788950bb51306044808f0981483e33886730221472e2c284090b4d3ade75b85ae94171b1450551c98cee19bc1a051b18a6e14fc49151618b9619ea8acc4f50a0d454634d85d69d5b0c047f84d9d8b0e36d2513ca271b3a3ab28a6d3e1160945065678367143d445e31d8f270ca5436e12c8284a1af17945c6450f8a1e14bc29c8b869fbf3ae46c6827f1e09332e6d18ccb242e325a7d3c9d10bfd3db63aa88090d453d0e56483f1158d3cf631b860e9e6f022c04683989d3f35d4754827d1d3d3b460478ed09e57030c06482ee9e5342142ec4f27858e0b343074f25858e09ba791c25907053c4602580789b6b187c2d44d83807e360a13ac1d704e9076633b81d926dd0d961b28aba82b336d40ac8145196d3c36612911718593c0e02b85a69da30f6c0184ecd893a16141ed85ac9d6f10842c285a89d6b0f9c24c4eaf827a0d0a12ac2550d953ab61b4837113f13a8616f8f5c9d3b4fac97f8c189d070e7c44e4e638d3638bc33d4d079a0e33747318e949c6f38dc5668367143939f69aa8acb06da27f2737c1eb205d39a6085867a9a27114c2338d129caf184c31d826e9c5f0bfc72b4d079c5e341a72bc3010061218623488609c730b5c10d42618586098271bc363262d38be11c822319d9127e43e849e9c43346c6facf0f045a3baa6c7c55f1eca00c408f85189b0f361c5d54d8b815e4682683ced91cc6341a6c4c0550251289e9ef8d9d06ca289a6c3ca4106be2bd26c2d151049209141198cea9b03156c2fa41038206041433d4d158c3a1ae2688c10b068d266e4cd8ed9046a341a60ac56121b528fe48c885b0bca243a397c1d30e5d27fe88380cd014645624fac37d269d266e117824719d922ae99a85830c3a09a430992850931229e30e88a1874222762ad86b891270da49ab4887912614ec4434893974214d45c2449f893e2eaa43ec53d10f9221e2988b8690fb14dc5d0431d863a14ec2988bea893f14c45da419d802214ac2ad84e3033a15d21c6d0eb097d06769e2866d0392199c2718621073e4fdc24f838d033a3e3a407c5370a7e1c2e3628b868d7f00949a345558a7a14dc3628ba08a1f2e142998ba0871b0e5498a93ed0731) (ReplayFast.packedGroup 6 0x42c432b86a70ae622ec3f6c089004a0054013808b035623b43f681290a2616ba468c2fd1e6d205e382809301a619fc06480c3004a005440b869521620bbc91d88ed1177048c49488471176244c08b88d0925300540128123004e032410d892925861dfa476c3a12191238647688590bce4b0c470495f811a022c4af481781260324061808d01160bbc40b88f512bf0bf47cd481786fa034c900897910f21c1448e80c9118e0d7c40b89710bce24c430f80270436023c4af94271e5d257e04585b30b6e397477683810d823c82494c089011631fc64a809e902f1c144b880270192086c0618089002a023404589291f1a20446aa81ab10991c1606980930c7a4932049c0d30e0a024c40b8f2a9253340c2db8ce891a30714649481781a6189c9b888138112023446c897110f20dd446392ab123a1a34105881705e63ffc1ce83a5055a0c7c0f48812902f03241de80270442236448e88c711ea25c41a583a71e41024e8588092813f356468c409381a6024c40b809f0557022404686270555027e00a802703f6027c9b8889a90e3342c2db8cea902f03241de47058192009c10c81798d2e480a04fc089011a321c04f8c8304f6322204fc27d04fe336a049c0d32402023c044807f011a022c8588871102e23644bc891d12be1c1485e88f512520e9c6608d011916347c6848cad04b6096412e80d509960f540de80fd013e0304365848f0e12024c0bc4705a4020324046808b072e1c1435a88d092bf034c9008979123a2364064808d004e022c4b882210afe257c47a839b072e231c33b86b50b52256c0f492c90e964b6c27b895092bf24a41d385b719dd21c606988711fa5252630f8650925302340458d031a3a330a468c9391ca121c630f85690cad1dfe40e88470bce20d2155c39d05551d9e33992588e0b1764046808b07363a44983425f9a7216646a240d3a162034a0e8c08d01160edc98240d381a633f464687050b6616dc18980c90112005404680270116086c1008cd719d232fc6428cfb03a209fc3608cef16521d9c12f47058d32257c4b888710bda4b0c4944177a41a335a069ccfd191a03240138221011e0234069817719e64d2c67d85b3215a25aa0bbc08f004a02342db895f11a21c1409d8177026a329c6598cbb0576132c1ea85fb0c6a4be489947058b6e252a069c0d30b6e257c4a585b711a2023c0448025011a04ec0bb813518fa329c65984cb07aa10cc3c28781200e1e6471f822f1952193465a80d7094a1352069c0c9004e088401280d311a2252c09d8135194905de2f6887081a70324013822101a642f465240d38192009c110808f19e6132c0448c85011632fc0468ce900be03f43608cef01a6148467b85690ad633d466380d703164042069c08d19d2022c65f8cef07020af40de80fd011e33cc2658089190a017c061807f1292111c8e3877f0f021c14813817701a6061c0e58cc69293248c2ef8948a69733a42fd8cfaa0e3017c06b9070a02b1e042194cfd99fa3fba7ffc08d01163ffa67eccfd0e02259c43c85ed284624c2439c8732696096442c4cfd8192009c80a8cd98d821762643cc8719b20a0467e4d1d87023472a13c08f0112256c247893f09ba3e3a646c08b198602246468c450192030c00a808d004e08046709427054a48f491d82ad199e0e840c58825108607bc40e5427811232340468d0304fe3cac428823b1a155096247895aa84700a400a84e9230e12142138482a5371ad431c929b21f90c1e017802d060d508631185f4a83f00b4134925aa40302340479094854f189c20e9200816709a41ce82a7055a03a4059411585f204541854c77989231dc63c541ba8362bd2a0ec3bb019931de22a8c76a8370fdc57554198cc20c22a0bd00b0b351dde3be8776896b12d487754158af24b6a7ccc67f0d023e629f2c9d30236267a8bac4e920d244448874f6f89da195a45fc04122e9197e9f2848f1ede197c45f53e5891e4f921c3c2f504b20e1aa09c61d0b12183a0ffc26904da07faa08c61f26125004328540fa712499c32847cf85e61a34105834d267616fc3e7874aa81b028c15750d18d020e84868540b83de0d3417991b88bb7176ca0483350cf5502616a91eaa80f0b5419591ea9dbb157420b85169a1f1a5c32085d2847308e46878ce6847308e411682271d5508e674c82391db9109e21385410845501617b830a94c7298c56182591615500e35986b5036150068518fd4a7ff156c0bf53fd8d661adc15553518abe4d4236cc4f50af60fdc2cd848f0db14fee02a8516a30713dc8c14b178b122c5a9fac55f0a35433627190cca1c318dc8704f219e4216dc76f53f385820842427c4cf109d3c3e06880709ceb0b4c13b42378d1a082c73a422b846e4fcc1158f0f04463baa9f9d3f3047608a476c53f39d4608bc74a4237846e091411f82331d2508de1158225046e3b72115ceab1d3208ac75c51a98aba1472727c3f30b35359e2a186a69aaf355c0c681891acd355e6ab818f1c9d346668c8d46901b203469d4de1803601da6e5cd4d1b96062c6f04dc39b86062c6ec4d199bb6062c6e2480d9b7a062c6e7444b9a8a34ec6a384cf039e0f44225880c93e7294c50281f113e51c660f581ed161100f601e82810e32268a65bd1a9019905860b08cb7029a052c68c4cb782c232ac0b18cb682c305840af81491c65)))) (q (q (q (ReplayFast.packedGroup 6 0x244a350c59504d600742f987d320261a84044808b002a009409481ab11621dc46aa8e3f101a219c06480270ece086a3b8c84710761d9e36892e126c11b4e20891231af51b2e2a089248beb157420b84c08663155c2a09112864f007449a85eb10c509ae00e80c3011a461c19381cb0a221514135839f0ade1b1448688ff0bba244c58b808f011a1b14484890d110a237448b81f122f509ae06181cb0ab600949a383310d0222743258617064e14442a2801d0ad609ac2b7c6c5114909ae00e808f011a1b1434f890d110a245c0f8826a8a8b022404690a48a23005401382008663030c0e58327002a009c19888bb04050cc61939187003a1b14855833089bf1b1447f4331811a0224152808f1212243447f8917110a22940f8833087571b1448643a98a82323a196c4e91fad0c9e30f92010cfe461c00e869d0186023c04681cb0ab63a0c35c83a10d8a1a8448488dd11fe245c442848f04b20df478042bb891e4e542a6425d8c42137a0bcc46708c237fa00ec01d005205e421e86bd088905e64ad801d02f2097444d82bb123a231c0468b1712f2096c0e8861f12a223649e389668577461c49f808d162e25e447a825912b6123c12d861f12a2460c9eb896684bb05e400e862304b700a431e864f09d210f212bc6291eed05e600e8029088905be33986770ba103f622d8e3c812715ac7e9401d812603240618089004a00540468027003a19f49b8869502de08d4120824901fa23440bc8871247a17d415686a90d4e080491d90c90246095c90188e104b609744588de71b9e0e046f58149065a369212ec16f046a4dc434a80c3019203f40bc88710d5219f491d90c9002a00940918241049248f42fa86a7004e023404482ad0402095c12d88d12406238404585450efe027c0b8845b1249096e0458e4902aa36f212bc015004a4324091852b01922344047808900fe009c045821b06520cbc19585b1249a1b4432683ed0a2222c412b825d04b634d46e38dc11b9237146d084cb07aa070415e907084b709741c0825a84bb02346e881491b4d096e6eb81491b59095e3fb91c5113d05e60b793710186032417782490482091c02c808f011201fc00a808d004e022c0fd81791d463aa472c8ea71ae23a6c10d832f0656132c1ea845b01a216c470f8ea5086606f415e86d281fb05bc120824726e21a5406480c3002a0234013808b0d5203f412b82ef03f605e472c8e9b06560e0475242578d2a1aa4123823501860224012801501160e8409181cb04ae0a5c12e825b104a07146e98d65031a393212dc24704b600540128123038a045c6e9425d8186072c00a80250246022404588a5105e045c4068dd3065e36a212bc0c3039600540128123048202240458257114a20bc08b918b1b75095e00a802502460904044808b04ae20940e28d611c8e06346e642578482095c12dc06f258620d212bc015004a048c0e281171b9903f635a8241048e030c012801501fa257c1d088dd113e048c0e5882b038a045c6e982971b9903f6120824700b20324061808f011201fc00a808d004e022c17781fb02f239647538d711d363aa410d832f0656132c1ea80d1006a428470f93051d4a23bc0de80fd11020af412b86ca82df4dc40b781d110b105be33e93710d2a096c096834906560c9c353825d10aa0e9442f83130186023c044807f004a0054045837f07520e8440e81230396071408b809f1aaa36e469b8ddd1b9e132c0b780d10b6e0aec40143a98d6e1ad41a480c90186023c0448015004e0bbc42881fb07460eac3f685731ace4b0c25f8eb684bb0e9406480c3002a009c79b885904ba1acc91e83a910a207ec8d183ab90aa216417a886d06121d2c3ae9091215621ca1d4c089002a0234013862704020a9212ec85505ea217c0648089011a1ae412e82ad27fa07a416e923b061243243a6881d0ee207141e6425d8192030c177856f0cad096e9b886950d52022c046930510b21a541a488551ace21a4905886682f303240618015004e0bbc0fd80d3846a091c1208e92803b21e40698979012608d402c80c9003a030c047808900fe0234045891d02f232dc46c83a911ea42f41de83a71dae397c6bc8ef11c4a3bbc12e825b01a200d40de80fd099646aa1d4c09310f209240bc83a9003a030c0648cb7011a022c7cd83750ece37d491e88128753007406180c9196e21e417783751be905e648e817910f2034c4bc8093048e08d402c80c90186023c044807f011a009c0458817260a23d449482ef113609647698eff1dfa35f477d821b08b6132c1ea80d107560ea42d890249253022400a808d004e43b491c48bb874221c240bc179012621e411a82470492034c4bc808d0192074447a88170742022400a802721da030c438923d113921c6044808d22d9205e06480c3011a0bbc44d82591da60cac77c4179812621e41248241048e08d406480c3002a0234013808b102e23d40bc930512be0bbc0fd8e9306563a8a0bcc09310f208d41208249019200740618015004e32dc1ba8df51d2a48f4177820102f2204a40bc84d10f2024c1248241118e40bc3a58fc722fe25447dc895a8e0b39bc83e90da81a7023490089670bc22c5c4b84093818600547c580d301261c1440b88bb12e221e42f38931240225e401380c90436023c43891e9045e24fca128cf29177187c01280150d2a) (ReplayFast.packedGroup 6 0x247e05f8d4b05ce351c1f08fa1201212842fc84d5212e190e3df879c8b87352c2d882b50002007403482dd18961bb426384c91a8e3544033840f1a6e03e48418d43029234cc2e190848003000400490ca881f16c403385cd1a76353c15a822f003a190c87380cd1a9603b463d84671226352420790849227021c26286ec881f353c6a580ed18f6119c2e68d3b045e16c462586c11a86170c699840f063235149f9900d21c5170e21d801d045e170c2d8806712260c4c9f990130db601c4019813d0216398a321cd4f0b9a34ec11782b50b620b4c3218d3d010a074c71f880b0e4e1e7c48f856d1a9613148428d48923f111c2b68d4b098a136c6a484a12549245e0e08d0d1a65103e047806721e20f6c6258fa12012103c3219149019a03b463d440fa0a6170c03383db011e103c20589131cc6042c27e49138276463408490d48fab353c173c4c700be114c48987d51666091c122822f047631ec6a08d3b1a7241bc80b8d371a8606ec173913300163dfa173c9130faa2ccc11d8d39048e31ec1228d4120de34dc1178d3b202e350c0dd80e305720b9c13c84c700be1e143c087bf204e3d4404285f91f5e34f23eac7d5048e0914117823b18f6350469d8d3920de405c69b83c31a851f560718453098e1f543cc84d88fab16cc22987d50d8a17da489c45301c6131c85c874891df1b046a848ed9a9e08a48368d3891d716f41e884cf087123861d080a303692346468836906c22e7a468cac906de2baa45dc8bb19a639fc0a78e1a9177486c0a881651c25227e44f898f0236261a44fc11702322972440c4f7057521a62bc82ba90ab158425c4847a29637fa251c4a31c1a129c6a544a38952128c6a4483b81ba4004431407d80fa20d40308854904b19fc0ea8200903b2cdc2e6802f08891b76263845109b104ae00d844080fb19f41be807d107619f434086dd0256210c513813d02863162095c1a302551b7603e883b0cfa1a045139375103901f636e80dd00fa21a401b867d05da09e41be8a271102209404c86e70dbe01c41208c6a904b19f40c388248dbb01f443480370cfa1a0413c837d144e220463380d118d6090478786dd0dca02640c381271086211c0ad8c6890d321a433f851110760bb4175889e90db19f4436489f8cfa1a041be8a27228a210c0a190a718b1220633e837d144e3142436c37d144e318a434c67d06fa289c62e412b809a04aa3c4c4a310c617ec3cb87890929219e2fc900890c7128c9aa485f8d8a288a42ac67f0d620bb4311881520be214604485110559211e33e8a2706fa05542b98c5a908719f41be8a2718a520ee00f8025102920ae5c586af8d8a2fe203ec2ed088e1abc415883b108631e46378c7508b601f46234843905620ec4218c7318da115c22d8c7108fa310a421c83b0cfa11e41be867d144e3194635845b188120ee41d801d05da0bac9c9483b90561abc22382eb18e631e47cc80150fe120ae33e837d1056118433e8a2718d520ae41588358cfa0df45138c409057111c176807a8d5f111c357845d08be1d9c62446af888e1abc170882b106a31cc2338c42906b01447cc482b89a231dc229846718891abe31184d1088e1ac4176882b0d5e0ab47ac905e9057111c639846700f6310a357c6af0cfe1a0420f8057097e0f6c21248258d02049c0e5837d144e207662d815518a518c615f8630902f1a4c31b93528493092475c8eeb044e346a124c249046a08a466e42499d2a0904676423d847a3a641248cd6847b08f411f8cf8902736144cd8e20901b39c46648cd48fef1fdc736823519891fde1208229198d1dfe27a88eb0a9908e60d583a282ef04340c140d384721dfc06981768fdb27e497e8a208eff08e411d8241045233aa0abcdbf142d05166d18ccb02ae324c0a28ca28ee311542248d248ecf03bc03d46d1805e1092365c6171fa618e42b4864e84b7187c2c0863d0d2e096c2e845f5811e0234849456f8cea19c49ab4427812e04740cc43ab89e614bc282433189ea09ae08c8504803b09ac2b7801c864f357c6e5426b864e00540128331030e048c13583ab084e030c04480290116045c6e591870a8210f403b809f0bea1b2c22d8c808d971b2c247891e8beb007426fc6c52156245a213c26b003a14ac2ab910f23610eae0478089011635ac3688e53031e356a198c32704d60074044808b0756109c0d58331106a17bc40e4427864e0eac30f85f524021a04135801d0186023c0128015011a048c4768e8309be1b14442890911ba245c24782590da639e403b813d1a0a052471443ab864e09ac00e84270abe0eac2f486c511f61a862a0910e884f109c00e432784d600740448025002a022c09481ab0d420c9c213c8430bd62072193c01d0d3e022c1358089002a009409481ab1162372c350826b002a00940948089011606ac45886d1003a1a740149187084e1524274876722960c9a3b3c0890116377c6e4818b1a951a861358089011600540128129035622c400e869d06d21d9c35084470bc61dc42a48dca8ecf1a7c00e46a1803a1a842f285b104d602240458015004a04a40d588b1019200a4013881d043620342db8445013d1b460478089011635ac6e346a184d602240458015004a04a40d588b1003a1a841b387710c3e02240458dcb0ece250c49086d108ee11b431e92be8ecf00741b387670d8a)) (q (ReplayFast.packedGroup 6 0x34066a5832519f703c4677cc8b1a6d090667d8d510482190467782b119fb00ac10d4cfb858a350c1588cef0056086401282b91a7e007c6bf8cd319de0ce4195814499eb173422248e580560862120ccef056200ac10c8cef0482354415f8d3d23760b141db8d42857b0c04083833919e5090667782b1003e009401580cd19ea09dc69e82b3057a34fc6a18c7918f6086c1208d3911ca3fda67ac0250562007c677802d002e00ac625934919ea33e610d8cf78b8a458267ac02d004a007c00b934919de043c3608cf3a3ee3ebc1cd4cef9a760b046a182c311dd33ae26484cf099a352c6a38d49011e1fc2674c1491a6d337611690fa99b735146a383d1098e017c047844701ba336c6a88cdd1a6e33a403080ef18f2416c82f82cb1a7634f46a185bd0376405463a4ce989a2120a66ec4d1006615ac2404cdb89a20b344afcc7909051de6166895f18f108fe15a81cf041e1c7c3bc908521e210f46a48d45079e08fa66bc0f100f5334e15882b918f234fa664c6c11a85331e80391e2998b119c6a740dd81ba038465b4cc3846a353a660c44708f6353c8078d44997f078c13b4cbb8b1218242e940db81be036c65bcd37006631ea65ac5570a3532ce26784c9099a351c6a58d49195311c48424c8d8626086221ac067003a033489e82d5059634f469d84351a7d312606e86f0988f451c94e4b339f1631ea0eec1dd1a7a009c01082bf1aa2420c1598c8d1a7d125607782c908ff353c00e80650199115e07990a687a713141e98494847f49046a74033988e115c6a380331a9e0074030823f1a9a11fc6a584791a8a0f448378f8d003231246548e3916663542654c21721cd31267c680191a9e115c6a38c47047e353423f8d4b08f241bc12f803327a6398410e936313dd311e22b8d470066353c00e806120de34e411d8c491a7e352c16490e69887416c69f44579a9e00cc03080ed003a033416b905b00f611cc32a43fd88e637847be40339a76353c07683fd1aa200cc69f906d00f63e2c69c8447009608a422b40338066351c6a7822f01da01ec837844708de1f6669c845784be1f621fecd3b1a9e03b46218d3f0066351c654807b20de11bc12f935f13dd00ce6a7822f047e353423f8d4b08f235141e884570b6e0ad40768f8b20de00cc69c825f039e0ff211fcd4f01da11f403d906f1a9611d469c823f1a8d310e0308c471a9d08fe11f847f188532b6223846108820f646a24ca981da0184643c08d1cb5038e2d882cf1a7a0b2469f82d71aa2016c158915f0f7e18ca006c2cf1a7a02141648d3f05ae354402d82b101c613248c740078382016c18c8007204e4074815800d0425001e003800924251bee15882c9059634ec6a181d30632084c37d91e684c313341304c67837206ec69983391a85090604285cd1a8e017c6a780cf018e030c1208c7b01e203b463c8d4b1a6e34fc26382b304f608ec6338ffc848317346a38d4f019e00dc22d824100e21b6c3708c870e8e34fc653c2b3192b09ec1724c8781ee352c64384c70992351c2e68d50990f03cc69b80cf010a325415e8c86994b0ce409d8ca3821239a264ac05902921f0469981b7037634d46a18339226132360798d3701de322e0a48c7a990f0afc6434c899a924eec6a34c8791de350a642c149190704ec69948e586720cac699814f1a81058e16e84d1038603e464084751a66353447281631a81190e27586430992352a321c2b9088e13ac6a584d90c8618ba640c0ed18ff34dc23a814d1a9931f62da8d4e98f3018407780cc830b4a0486e839f0309116622a84591a9615a46a64c7783760adc3e04c75810a0af481340bd817a02fc26384c50992351c6a48d51011e4eec910840f1a7d31ce05e80bf064a03cc26384c5099234fc6a38d491aa2103c9dd4c7187c23de2637c2a3226931b61958d4098d3038c224879910c5319e0dc81b71a66343469a4c658b6e353a4f7cd3d1a7234fc152827b13dd29760f081dd1a7a07a40778d3f054a09ec52e846f1a9e16ac12f89ef847627ba52ec02f087908fe1e88451098e007411f859914ba16dc69d82d701da4a62624c241047631ec6248d3e98a303740384a5d94ba10ca624c23f00c2311e00e9220847f11fc6a68f891a8a0f442288d5105ce16cc8998d3f0f0a41b43eb8d3904be2ccc2f8823f0d3a0df46a0447f81da10ac268852b188e11fc03d4c4780963e32622c0e309b1114622a8451089231ec621cd4d1f12351259bc27b04460b92121c243077e4f82599c5b31a8a097c226913314bb4b8c2f9499b810a40624c3c0f1130e111c37949878586133c2de898f130e1fa4319498f845e353a4c3c5bd099e1e048158433001e1faa4b5c0e3058608b422a884e896312c4994495f803a353a4aac56d1a6d250e3108650926b250c69e8e3f0e4e1dbc49a862e9287018489e838f01da34dc0dc81851a6510d62da822f1c7e1c9c3b78435126b17e42fd89299f3e3522316c22f003a0ad402e81cd0012003c00181d31a7a0b44138827704f20e3c1728d350e861e0436f913300e2351c63d806705a24bbc89e8d4b01da13249e581b71a6d10d62da82b50c5909ce2da822f056a202c0428083001234f469a8435041e0e3c16882790e4e09cc3b785f90c5d202e15a805d10161bd47d28ffd039a074c3df8d3904f234f43178955225a3ec42fc838b2629) (ReplayFast.packedGroup 6 0x2f406e8261077f0ec469d85cd0ca90ec611a800110050ebe0198c7e84c301b4699805b048200b41d782c905960b1c69d8d431a7a07040428261204e03746a5843d08e211cc8a48c7a875f01b4699801f004a0ce619c80cc862f009400f80cd00da34cc0158c4b037206f469b8d3521d204342e7821a818301b46998025018234fc18b8d3b0592416c19ccc7901e633ba199c02b191903060608d35021e04340168c4b062e0ec469d431780da34cc0e08241005a0c64130876907690986815904723c5030603683a504a205b40608d3b04c235247cf85f9131e1cc2130c06d1a6607040608d3b0632016c01684450b6209848f18d510e46103c3b583af1a6d0306120806d1a66070402d82510182457c3df802d19ea354485f85b10b8e44ec6a485fb0c5d07fe80e810786260872060c02d19ea354426692311a9101b601680c100da11146a3406d83fe01b46a882d71a76041c1698d3d03a6090400b80c7059a34fc1318c65041d098e1168b32820f07fc0368d5105ae34ec02e81071a6a0b646a182d31a7a0e040e982cd1a7e036c18b8083048200b438f902b2042409c13184cb0bf21382060c1ff00da354416b8d3b05a634f41668d3f01b60b646a181071a6a042c0848c4b0b6243546a38d4f045e0cca036c1ff018234fc16382c91a7a34ec19c871f00da16c471f88ed198631ea036c3390e3e07fc0608d3f059234ec02e81071a6a0b1c69e81d3062e020c1208c890dde42fc6a387eb11da01b463d4339820e34d40ff80c11a7e0b2c6a182c71a7a0e041648d3b03a60904016902104c617e447240c1821604240168c4b067234ec0608d470763173c22240c1820e34d40ff83391a760b546a182cf1a7a0e0418b80db0106090422b8c7b00b2133c060876b0a9635041df83b08a970cbc09f4459848e353a22bc1ff018e42ca19cc98f06710cee06d85bd1f4a34e43ea89871a950ce606d8241005a005c01583390992133c2668c891a96351c6a485b1087a464463884471a8a31ec6a790e30fb21b843a387d705ca17cc13c90548673017406d8317020e34d404182410dea1d1c19c8d43067631ec01987fb1a6d0cee18b81071a6a020c120802d08ae351c2de833a88af111421e85b10783111c376433981b609cc6a7431783fe031c0838d350482007c01280bb036e06fc69b8d43210600cc6bf82d51aa231ec69f8d3b045a0af46a38459109d0af621a8d4e83ff00b400f8025057a34ec06680cf067235443038d490a96351c1e08d3701ea115c69f81ff087a111c48f8d4e83ff009400f80cd078234dc19283391aa2115c69f84c9062e033c0ff8d43057a34ec0838d35010618b440543c18a96351c3038d4906723544012801f019a033c016862d0c6a33ac1e08d3f0bf2190c21e4635820e34d40db862d0c0e352419c8d51004a007c06680cf057a34ec02e8083048200b437a87bf10ce18d2316c3391aa20af463e8d3a8a970ce46a88317004a007c06680cf057a34ec0838d35048216f4267854a8c0f0ce46a88317004a007c06680cf057a34ec0838d35048213343038d470b7a152e3168d37036e152a316c0cf00660c94228884f18f5181e19c8d51099a0c5c012801f019a033c0ff8d43057a34ec02e81071a6a042c0848241005a312c222843d0b621a5c223867b0b12353c46a8633036e1fa469b902b08ae083c3168d3e8a97020c19dd0bb10050ce60ff8cc8862f009415e8d3b062b0c6c6a741ff83fe34240838d35074a0af469d810b021200940158c4b062e16c486a8d471a9e0c6c19983151a790cce0df8241005a074c1c0899b1c7e132c38f8d49204240242fc8262863708bc11a8d3f18f231ea18ac3390c0e0c5218bc025003e03340ff8d09020e34d415e8d3b005a0cec18b8d490e8a402218bc02d03fe34240838d35048206fc15e8d3b00ba04240858025003e033419d83330ed61c241d280fb0056312c39783391a7a1aec1c09011165219ec0bd83b106360c5c2bb854b0fce1c441e381988e5f017462585f90d7619ec303872e8e8b01742fc86090e5f1cbc69e433b888a351c26384ef1a950cce0ff8d09020e34d40df82bd1a760174041810b0212090462580c10666131c2628d471a9243549dd433384820af469d8d09004a007c06687451a960c9483580f11a6e34fc63d83c3045a0ba218ac6bb0cf507fe00f80251a0a354419d82bd1a7601740838d35010609040df8c89204e1e0437a9007005a11146a385bd03fe350418a9233042649444c78231001e34e469f8c7b0866111c7c041ff827e0af469d85bd00ba041c69a8083048206fc37a9007074a042c08480170056312c189833323c6084c401867b1a7a073c4c791fb1a7234fc2c181ff051d322626784cd191124a69dd8d4886770cec34d813e867735440838d35037e0e9415e8d3b00ba042c0848241005a00ac625867b0b120ce469e81d307020cec13188e58bf613868048d48878300b400f80250992133c24e8d4b1a8e138421e433b8106090481086ef099e13344948d46867309dc8fb8270857b041c69a8083021604241208c4b11ca0c4c19d8339065e19ec6a18d41037e340c6a3805f19fa33dc2c48d51057a46ec2678d3d1a121bd43b69089077e0f0469f923b1a6d342600f80251a0b033c0664d0391ca04240858c4b067619ec01585c70435173e2e385cf0cf5))) (q (q (ReplayFast.packedGroup 6 0x34240718d3b017a351c0368d3300b6090400b81b90292409c63d814d0f020ce205dc06d1a66005c05d8d3f018234dc0a48fa318f50306003801f017634fc0129156817702f46a380e31a7616f40038d09018201b46998241003e00944c78107037234dc01990e718f625ac6a540078182038c69d80bd1a8e01b46998241017604346a885bd000e350c16582d11a7e34f44c787d51c7e352c393878722b623ac19d40bb8182038c69d80bd1a8e01b469980fb0176037406d8d4b1a7e03dc16682c70272354469e86fd0b7a331a086c0c101c634ec0368d33048203ec16c82d31a8634f40e0831920c9030605e8d4700da34cc2908d4d08ae02f46a3806d1a6614846a6838101820ccc0878d50818301b469980e31a7603046a180bd1a8e016c12086f70ede319436086331aa1030605e8d4700da34cc0718d3b063204340608d510666319412080e31a76009418a8802818304340718d3b018234d405e8d4700da34cc02d8241003e16f4087902710061e04815898f042634fc00781cf20ea10cc69c8d4b08aa41b463d410f817a351c0718d3b0b7a18ac0168085010e12b469e8d492012182c943410d81c634ec05e8d47005a043404280871a7a352416990091aa2182c2ea410d821a34fc06380e31a7601b4699805b0482005c813902b021e35441698d3d04c64182087c0bd1a8e09042de898f042104360718d3b017a351c0368d3300b6090416682c71aa234f42de80852006478a071c10d021e0b2469f80db00da34cc16a8d430382038a087c10d059e34f40428241059234fc06d806d1a66016c16a8d4303821bd43b680fb0056043c69b83c303fe070409a83b2821f01b469980bd1a8e043c29083ae821f04341648d3f01b601b469982d51a8607041678d3d010a090407d802b03fd04360608d35021e04340368d33048203ec0158c4b1a1204440988d5119ee0ccc1108313203a07046644131822204c405e8d4700da34cc07d802b078231ec22a8cfd0b6210dc3c18f9704320c4c3998d43029e31b2088c131017a351c0368d330a42353421c8d51078231ec0a481108873030469a810f021a00ac6258cf8878302f46a38d4f092a0b9c69f438183720442098c06d1a66007c0128130867735247bd8d44866700b404280871a7a0ccc6a443399a9a330403c43338c124022083d0f7276610e2060c0c1020e35440368d33003e00941668338818301b469980c11a760ccc18c833a866734fc199833b9a86041c47743338676036c0608d3b00da34cc0de8083017a351c02d824106661bd43fc876d0a4235342b583b3078634da199c0bd1a8e01b4699801f004a0cca19dc0db020e35440608d3b00da34cc05e8d47005a0b641698d431a7a0c641c084cb1a9219148044107818234ec0368d33037a020c05e8d47048216f426783c1097a34fc06d833b020e31ec18c84e11a8512f61e080bd1a8e030469d85bd00da34cc16382cb1a7a350c37d83190a42041c6a6845781ba15a46a543c19a1201b469980c11a7602f46a384cf037a0904041805b0dea1efc2de8632820f02f46a384cf00da34cc0de82410106016c37b87870dea401c0608d3b0b7a200c109898f001e073c69f84331a72111c0378f8118f5030601580c1020e036c91a8d3e820f03041e0802b08ae0b3c16a82c91a7a350c69f81070701115e0608cfc878302f46a3806d1a66007c01284cf098e35446a582d721ce33ec06640c18056030416a8219065635040368d33029e4f9c65b43af8ad63532060c0c11a9d0e0605e8d4700da34cc04181bd01f6090480e85211a9a016c1c084bd022315ac69b40c19a8605b405e8d4700da34cc00f802501820b5c0888333898e04c668080cc822301b405e816d01820b5c68485b11a6606f40418d4700b6090400f80250dea1bdc3b6878706660334680845308660f546a48b29076a34f41bf860923750306907816f0ba219d408840bd817a01b46998131018234ec22b8c7b198600b4012806d1a6602f418c8d43048242fc2d883af08ae31ec27083130a9634fc3f88d4b01ba266c1e08d3c8a97115c63d83af217e16c4120802d01b608b421e844700021bb21e0d12f1a6a10f404183c089c30b2c1688d3f1a7a036c116899a8183115c63d83af017a0c4c0368d3300b600ac81a93d30432353c69f8d3d05aa036c1238d43038203048af83a70e8e4f8222bd0bf0b6202f4189806d1a6600ac0198d37037213846a183191a76115c10c8473001a352a270c45700da34cc0198d3703720ebc00f802508e632046a58d4f019a037416c82cb05aa354469f82731a75115e00b8078875f01b4699801708ae31ec1d7807888af02f4189806d1a66007c012802b229205246598d371aa2258469d83191a860b6463980cc877f416c69d40f780da34cc00f8025214603dc6a1905b063234ea18bc5731a6d02f601680bd08790986019814d1a6d000e1168cdd0006083205ec44700da34cc0168c4b08ae350c05e80bb017e06e40de82611a6e34d469f8033021a043c63d83171a7608b422283bf21aa0c9415e8d50877f090401684450b62084485c8726862f0b5418b40bd88ae350c223806d1a660904016801f004a0ebc2228c7b0b6245240a484711a6e352c6a78d7f01ba02f41df4457888e01b46998241005a007c0e084450b620ebc63d9149029211c469b8d4b1a9e) (ReplayFast.packedGroup 6 0x1c60058c7b195a002c63d8071007203046a2914907b211b4220405d88b61b22019c01d1f25002e00581311a7d002e00580dd1aa2353c00e80610256006616b80cc801700642d8805d1a8e03746a88d4f003a01840038c4b018e03bc0788d3f1a96131c22981391a76172c005823b048a34e46a0804912720754194803119ee31bc1e783e71a8a10cc6a4878118d1002e00c80dd1aa204e469d85cb0b8a353c0778d3f01e2352c02e8d4708a6131c0198d371896002c6998c450f3a1d1c3fd8ca51a85002e09c8d3b1a9e03bc69f80f11a9601746a38453098e033c00c85b100be00cc69b8061000e06e462287990f3a1e543c087470866043c3fd800b07aa35146a187c11a92012c0ee8ed0827301746a38d4f01e2352c0778d3f018e007418d8138803301746a38d4f003a006469d815f018e03bc078831b1a7e04e46a5415f9a9e006406e8d51003a01840958f931a7d04ae69d8d4f003a01840668d4f045e01746a385b701ba35440198d3705a60b6469e8d43025638fa098c0dd0ef2354207dc04b1f15006606e8d51006634dc16b938922ce38e48ae8c671a7a006469c8f8b010a01746a3805f1a9e033c07780f11a7e352c159827b0476131c7fe405d9a9e03746a887791a7e01740788d4b01f634e411d80331a6e06143ce87470ff6350c0af8163088503ee0af8d4f01ba35443bc8d3f00ba031c024915d1a760ad411781850f3a1d1c07d81311a6506160af8d4f01ba35443bc8d3f00ba03c46a580db030a11120afcd4f01ba35443bc8d3f00ba03c46a580db003a018400385b10b9a34ec15a822f02be1d0c3a4902b0f3e083c0e681cf1a720124018818587b20f846a28d4908ba218a0afc15f1a7a03746a887791a7e353c2e68d3b045e0ad42d8805d01e2352c06d80331a6e1fec07d82e51a8634cc13c8163030a34e411f81fe830b0124820415f81ba35443bc8d3f1a9e173469d822f056a16c402e80db1c7e40ac3a18b3701f634e469980490263320403c405d81ba35443bc8d3f1a9e00740198d3700c2033415882d705a60b6469d8d3d1a8608bc0e9805d0b62083c095d02b0e861fea02ec0331a6e03746a882d91a8606ec1698d3d010a1de469f8d4f05ae34ec117805d0562036c0af8d4b0ff61cfc3e084c5125103766a7801d00c2001c09885b10b6a16cc69d8d4722ce34f40af8d4b01ba13240c28d39009207548ae8031018e0f3c1ec83e1025635146a484470f1106166a781310b66351c2da8d3b0b6206140638a5d043506166a781310b6216cc6a3815f1a96132406e85b51a76459c69e82bf003a04ac22384d90f3a1d1c82d8d3f04763252095c12b00ed057e07883fc8263353c0af81311a9611e423e8d4d030a34ec0db8d390452112a0dbc1311a96057c6a384cf1a9e11e46a2844d07a210cc3c29007030a34ec0788061130e34fc82f8d3d11da38fa0c2c185095a057c6a384cf1a9e04c46a584791a8a11341e884330f0e03c402f801d006634dc8b38d3d057e06dc63386f701b6310a0dbd1671a7a353c933925d1a7e0a9469c823b04f627c20c2c15f1a8e133c6a781311a9611e46a2844d07a210cc3c0805f0c5600740198d3700c2001c2ec818500920754018858b0ba248dc34d8d331fee4f4c7fc81b91a7e34f46a180db18e90616315815f0bb204c46a5847901e201849b192151a9e04c46a5847904be03c400e905b13dd04c60af8d471a9e0b9c69f8767026235340af8d471a9e0b9c69f845301ba11ec6a2810f0f021e6466d8184826306dc256815f1a8e353c22980dd099e017c00e80330dba1e643cf8781086e1484699813119a61bda0dbc15f1a8e353c1738d3f01de18ac00e905b0bb106164318d4882bf353c00e8061000e057c0c28d3f045e08ec69d8d390092075401883d907ca4f720c2c15f1a9e0074077905b11da34ea0afcd4f003a057c69d81851a7e03bc82d4185830a03c4239807a830b0b74315865482bf353c00e8cd3006634dc0af80bf037606dc6a189351a69057e6a7801d19a600cc69b815f1a7e036c0c287fb01f6350c6998273196607fe1308d4c830b01746a7801d00c2001c3a1873f205643d410791f31a92073469c83e1009200c20afcd4f003a334c03080ef20be31e469e82cb1a86057c18c80c11a65057e71f87230ed6001c39083b51a6a0dfc7f840fb81b600cc69b800705d21fec1e480fb1a8504e615a84c708a616dc62287990f0240ac84c41319a6e06dc0c28d348223012403c410f898e1124154410d888a04346a6846501ba00bc1e783d907c235146a484c522ce38e469e87891aa104368788cc51a8a11149dd8039005235246a781071a7e091c41d4107a0b6001c0798d37190a057c6a0832f029234ca07dd0051a81000e15a80070dbe40ac001909d229103de268822d056a036c2d889131a92170c6a740e38b0616b206ccc7b017b02f4060c007027902f606c8d3701ba352c2b991488177111c23090531a8901b603292151a7a1b6c3ba801d019a0b5c6a884cd0c61001e016806d1a6602f46a380070996131c6a48d4b093215b469b84dd19ae322a003c06d1a66007c0128007019a340405d80c11a6d02ee05e8d4701c634ec2288025003e02ec6a892211a7e03dc0198c7b18ca1e3207bc0bb1aa2038c69d801f004a030469b8033244231ec1168d3e8183001c05d8d510666)) (q (ReplayFast.packedGroup 6 0x160453542e38c52442216dc53724c50b663409128857f0afc94b42d59c961e9a15fc2bf117a23049898afb1fa6150c57984f30a8e2b942b4852b16163f8c3d787a326ca2ba416a9309249e2c1a16ac5630ad20afc45e88c10cae422c074838c859f029c57842c78bce082c77b42c387ee13cc08c91be857f0b0c56a82bf0d221a9c1638fd5074a1acc7208ae50d222b545818afb09ee187c58386b5117a23042b4854315e6493c3d087ab1f8e1dcc2a7816d0caa1aa416e82cb06920f3406681c501d206c44ce42c795aa188457d861f160e1acc324863d0d7615d458586c5161e150c9618af3083e2b942218bd30bbe10bc7a542c395aa15ac7e982bf8d8a2c3a15ec11d0a11080e02b86d104050ad608e81928567107c21280511f1d0ac634c8eae85530abc152839d1ce909ee206922484e714fc29b853d17ad098e888865684c3082c09a832284bf04d40e9424980aa144c7d48128848f0bd41874245868a0372121d323062103761a0834305aa0372120ce731c460524676423f891e47642fe423d8c363dd2071c61901c508ee17d87f4846b131c26a416983e21f143a694190b39016e02d805902d108ce00585d2839b07f41008623208907060e681c08463192c35c422f8cee0c0417f91c1244908a608b811b1365089e2bc868b0cc9089617a82e28433177490f420fa4421b0a106c20d041e28e2109d0cf087908465708ad907ee2b6a107ca37041a0fc4517420da48e28da0ffd009097507d616082271891077e1fb938e83bb09a4a0f88ab253d074e08b834f02ce4e5c8c941cf83de17ac98541cd849208cc11e41c1849208f4118822519cd051e0f78147062106de3ad859c830b054c35141638c423daa0b0c6390d85057e30b90e1162e3e848ff415d8c7603320acc3f70b35054e34386c51759051e8cb859e82730f6c80441319a620e4a095c6c5177104363118656820f041c4e7811715dd041e08c811b133100660478065003103de17e8eac800f37e400380f71b56056c65540f782a2051c64b40db8cfe447206cc48f21f2460a004c065001103060b088ba817f04749048508817b0a0c83e83088177102c8d440718c4e16b2036c52f254d00e60b68968806718741348612801b18a46c5400b8cee19bc19f400782b2054c0b2815c8007049c6654001818234cc000800b18f6003400080c1001631ec2688007000603e2006c32519d100260ea8c6e800f00040058c7b018234cc0798ce8800300040058c7b018234cc0dc8d37000715ac8a44001817a352c05d806d1a8e019c019800d1a760ad40058c7b045a036c00380d91a7a00046a2803908be02fc37886db0012404c1068313227a01c2000c0d91a7a023405d806d1a8e019c019800d1a760ad40058c7b045a036c02c83d90006409c0438d49019a0b4c6a880f70b620004223908481ef003469d8c7d0959000e0368d47000610f206cc0bd1a9602ec0368d470066003469d82b5001631ec11680db00b202144cd90270b621b7c05f8d4507b21104001c00b18f600cc0068d3b045a02f46a586df017e35140368d47088e11b400140bf8072117c62840bd817601b46a380670066003469d82b5001631ec11680db00b202f46a7801d019a0b4c69e8085017e409c4cd86df0b62438c21f8d44817f02f40368d4700ce353c00e80cd05b2350c0df89171a6902f66a780bd1a9235440368d470066003469d82b5001631ec06d80590b6a10d446a8d430376255205ec06d1a8e4eec006806d1a8e019c80f803305ba354405e82db001631ec00380bf2336452409d869b19763e7a05fc06d210a351a05ec06d057a351a05dc00b18f603048a48cb31aa2030469980bf00da351c01980db001643c46a280bb1a9611c4677840f088502ee0058c7b017e01b46a38033001a34ec262845f1a9203dc9dd406d800e04f4699806d1a96002c2b68cee80db00cc0068d3b056a002c63d822d01b611542638c650d91003623f82d71aa200cc0368d4b05aa350c0058c7b000e1f546a3810d0b62085c09d8d3303820032036c47f0066002c63d806d08b20b3c69e82d51a86036c0058c7b000e02ec05e873f04861fec6a08d370ae641cc8a440bd810a036c0058c7b00b231dc4aa40bb85ae354416a8d43001631ec2678d4708d602ec6a7406d88fe0b3c69e82d71aa200cc06d800b18f6353c123806d1a721d0465385f90bf61d0c6a486df0962438c6a2406d806611fc6a7800b18f6091c16a8d4300ca001c0ea806d207602ee6a290e30dc21d1c3fd895480db0754019800b18f6091c23f82cf1a7a0b5c6a880c900ca001c6a485fb00da438c6a2805700620f641ef8d470c2a116c51940339a7e00cc6a740719a860c64641405d8072117c41d4037844e073c01b8c5103ea1c6c3704033801631ec00e8107006600742da85b71aa2351c16693928067002c63d803300ca34ec11a886f00660174033806519b101760058c7b00ca34ec11a80671a8e018c05e80071a863054160914900ba131c64283171a9500ce00e800b18f600cc11a83be806700cc6a8801d001631ec038812b1a76176416180cd01b20b2c6a180bb018234cc8a481c1063232cc1d840bb801602ec63d412b803a416a038c01d001631ec0388107820e34ea06ec1df043501c60198d51001631ec161905f1a7a036471f90130db601c46a384cf00b9) (ReplayFast.packedGroup 6 0xdca068c33d0d8a21d406885471fa61924011834908d2019c49640d180460d2443040c182360302033c06700c2469a060d2b1061500d63e4815880470cf436280230e020cf4461835f10e9008e0318061003e004c01184ff0252001c2b5814480470cf436286430e0225142a087011186190c032806300c2007c0038113129a008c46b833f240e0ac489388f105e210444ab903312c613dc3aa8227197a25b2011c0c500c6018406081cb000e066c0d181a502261c0446188190c86111c19e80cb00ce0194011801300420bcc902868f026a1d2c7168cab1c4638cc6a987570a3e034401a8fd90d9e0e9416083a7075a0f5c2dd856d099e23c42408e311c6a124c1cb8411098e1ff47b8820103ea3aca321c33d0e02190c50546498d8a0cf2321c33d0e024a8c19e870106be0d8c43a44ab89563ac2319c14b19990cf619e8cbd121d16f67588e95095716f475d448589d2194a19ec5b10c661a7451f8485067a18cc255837110b518d61fb82d48957019c03284aa867b121403280630c6a2324360833c8c6b18cc2428065211e216a319c9190d2212143548918890b0d241be88f709d201842a384848c63155c350439984da0e621c8c67b07224fba317c62f0c6230ec2f68bfc8c63179c2f08bf88c5f28d452985df14a90d4e1a98d2f1c2e3d5a0b7c6770ce619e42eb937302dd0d4e74583531a550eae08c83aa8c5b08742c381d50b5118561db81608c1747f42b086b5098506260c4818d0316377a0c4c001031235b2304c6ad0c9d134e6c6818f1d011316061807687f712a401f844907a2043c3bb83fa813b131425284d320720272303c5410aae1472267c05f099e40922fdc4f7174517ce3628a188bab13bc32945cf8c3a1644133860e826304c41cd45cb97a230041fa8c0a8b8b410c35145c38bba469212fca8b14d2296c12f898a89573d147df8eea890f15642718657097e03a415444578c4e121c21491c088a30b7c0f681b685cb19cc33b85d2855312fc91484b8847f13dc0b8823e80e30e841ce89ad133e276c03889d3137e26141af920a80e30e844cf839d135a0bd4424884d13b61adc35a82e5139a0aa422b89cb0b86146c278867509f2114425585cb13ca1a2c2e789e300e20a9c0fb8f64895727344f089cb13b6279c24e85c5091e1f0c3a5878f061207a42d6843d13c60fcc8e684ab08a63d1a2e1c3a105ca27344cf839d135a276c089845120661d2c2e189e70b8a27822e1c3a1133e0e744d6811308a240cc3a887c9109a212422b89cb05ca27342e185d505220f822eac3a108a22134424845713964c6c4ed843d0baa2794217898506fa474c7e745d58d6a467a2e7c4370af2402a2e5c49907a9115e35b86b508ad0aa61d08849109a1adc35a82a908af15048ba42a98742267c4df898506be0b944e6839d135a276c4e589e123de0aa41488297215a279c24785c50e96152c4f1840926c211044f2842f06fa3cba154c3a105ca47bc4c285cb13ce0aa41ea85830b1e108c025805700a2115a2e5c3a105ca27341ce89ad13c247bc4e5899f137e26141af83ed05ea276c24785c50e961e3c2a58309095e278c0f4809108124d84152844113ca459c2178ef504463c622e2cfc72305170e2c1858913c6279421bc5df0af2393a172c3a1137e170c1d082e5086e278a2cfc3bb267d10fe27d8122886f0e844cf898503de0e744d682f50d6a138c21b89e722d2138c1d0899f137e0e744d6854b0ea21f240f786b505220a7458b8f8513ca0fb42bc85e10b3d10de35b86b527720fb421b865685cb1adc35886b5082e0b9415084e309850b961d089850b8a105c4ed82e514d6279433a85851dba35ec220837d087e3f444e545c5874226fc2e1c99f06be26122a5c35f1921079e133859103cd14260b890330e961d4c3ae871320620f1c7f444e19f6640ca23ec6a70a5611f435444cb959e264c0b88abc871b1adc35a838c88e3046c23844bd9eda40ca154c6b50c724a6c7bd860c81d703ac15444b581120a92243c4870b4d12c62f585ef1715125651085e9142d121e30081f90b5d1216033848511ed11fe0c987110e1a1d3c7e393e3061511f61a4847088f32dec81987530dae05ac0378a4e88e71b144f04471a4123f6a236d3e50232045c57a4385874e0e12235cde308cb3a1470e44618cee037222cc2f52371115e152916701a51146228899f06de264a228c36906c226fa225c3f5017d10fe35b86b505c23c4421cc47d098510de14e84c2886b486428d4433a2e20c3a084c10902750cd633b86730ba60cd4361440f89ee1b521a9c4530ee108de1a9823687d713249a6419d8b2a0672008c59500210f062a083ea877f0f047f7422d845a0efa18ac557062910162ae8404881b188486643fd8b12343a1f2c0351e1d0f8630b90fc87bf186485743d58c2e4382075c0eb09690f361dc92f08793185c72b43c1997a4f421dfc2dd22850c7630b911684e709cc18e43b58bd229421d9c0e721dd0ec60298fe0875f15642ba4393873e0e84792438185a618244ae433f8ce2494a16ac5790bba14bc16a433b8c46434219cc35506670e9c18b432f843645942c385a8864b187c7b742d585aa3eaa18dc487209a121218cc3a128410c5e17d8fd8862b150c28c42ff867e0d049408cf285d31a6499782fd076e4a0a173c4f51fb6153c08993a885cb))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c1ce8a9103e21b545f5438f95ce492c1c78bf284e7030420f8bd5072e315c139438f82c6314c1bb932f02da11fa161c0130d5e03041cf855b0d7e1b740ce86c515ce2ff45f98397023615e427a85070f424b6c59a869905850676009839f02c600343338669033a4fdc0b083e1019a0e3c7da46dd8026156c34b82c3a7ee21142a4857084e72fac2a4827305863a1c5488567264d1b5693783611a591a368338a328b2f2f2c5f4846517c50d0668683408ae3004c9f8423d85c608f40ce447185a20582219d063016e03a432942a994f21b1454841a9a22a165a060c01305521a44060862103522f645b2892117b62e149898bdd08e227040b88adb05ea28ac0f7835f0bc246e4814843317bd11c6009862112424c4c5ee867d04ae2b6c544854b14550e162bc82fb0d1a41441c24433874a05820d4c1a9055219f406086210ab21ae41d181b78026461c2718621102a194c31c82cf211506a615480c1002619f412b8621230e4c4c2b886d5035214ac0db8b89151a2f8c56f8bef06c207c4279868b05ea15e481141a9802615842718691230e188433e86ab0aea06a48838af1077605820dbc67d04ae06dc17a847103e210ca2a5c54b232e36fa219c4f5023610cc97a447194f20d8423841b7802613d42718621230e4c4c33e8257158e296c571857913f607b416f8dbf0bc206dc3e580910f5244940ac46d597162b841b0920b17c915c65b58b5514e22afc5b6836103e228446df811b25ad0c3e0f8811d1fb61e9c3d587c90eaa0c3c188866125a10aa615485ba892709dc73a82d10d850aa623480c10daa192441582a90dda15c2154c55909c61884249852b0aea2bc407382a90dba02c2376c27309c6188437786c5158e2e3c3768a788ddf2b9c5488bff0ddb07c412c929107da3e1442a80910912440c88688b8834f156427186210aea2bc407381a705521b7600d90088db7162444a46d5818211a400682730927124c2b846d197fe1b145c7464989c618842f8c6390c9d124e27a84cf07ae05c408e849287af0f5c4e544cf95ce1b14563400d89c6188412b80af001a01f48b490ea88d3133c5b843f98c5202bc15640c188d21a4406083f88903004c422928a83cb0b440f28eb527d9030623480c117b22d945ed8b850d962f7c240848f145615343db874f0a962b6a060c01308d2107c2f883f70d961924060892517e21b445f79087262614ac3118a8d0daa3eac5f146d58f4e1f246b781ed14591b46365864901822e245f883f7145a17848e687cd0eaa152c56f40c180260fdc27a846512562e3c0608bfb210e4c4c31e8fef0a561acc35a86230a2a1e847e3854f0ad215ac0b681710caa272416582ef0d9303a40d840c1946617841b592230f961f343d4875501820afa324cb6908ca2dba2f8c0130d3a2fb45b5892709ea19242d8908726263fbc350852b0c46126c5fb8a8f040a123c12c854d1e163c1c3db87b90be215a43d887e10fa62f9478486030efa043c8b1464980262dac5f684f5124e2fd43248bf7091e15fc3648fd50a9a1ee43f0860317ca09643458a8f218e188c40a82fb0baa507459846c98c560aea324cbf517da1aa412886490d162f92324c6390d2205841d2861716d613d43648649070615dc3b1860d0f764f6a364c2f515c11aa685681f507c111a62348b830d8a2f52350c0131fde18f434b86170b120f5458b8fa11d6a126489e9287112a176c00d82ed104a1ac482586528c97066c28f864e8c931f9c863876109120e0c12890ac8c8716241ea8fa10c861262322c5eb0bba28c2321c02f25ed170e2f28a2e88d311a42b8cbf30acb1b145c4446988d220ac2b285bb09ea15c42e18b8f11f6123c2a687b9077e1f84311917914f1170e27a8643091e1b142a689310f720efc3f0862322f22a422b8c4f507ee15c45c88b8f171a143c2e145718ae21b64321c6c517fd15962b285bb97c21b145c245658c7220ac20f83f70aca1a5c2c483d51fde3e8475a886d0bb5159641583f70aca2e445c682d5170d15962b285718d8a18ba2b2c3f70d8a2ff491187cb0f5209cc28a451f8026428c8f6446996d62d945b48b7107ee13d428f8b6f091e11a47e5451f96ca13d423485150f423f1c5b382d516da4f6c1ea44cf8d8a2d52249d3691fb5120627b8bd688cb123c232447d80564e42234cb650a5e2d9a1fccbcd16c62f241fc8ad888cb0fdc27a8fd30a563f2a1fcc11b08f90f5e36289ae87a31794750439797c229b45fc425f94f2097c0e2898a860b0c14091433f8c822d1a19ec3f717090b061dc86450d8507d62c784988337185c88541598c423e12092c215263903461b783551669032e651813c818b0f441fc4067812e0a32032c13505e64caa031c5e1243901862f092228043122425f401f8a623eaa009c0210026007c068806500c2031406582ef03f6034a011cd670a8619c4647401f80c6056403e8623113a056403e80630c460b6401180cb01a248ec00f8013024a20848be40638046032c0ac80d100fa48ec032806300c21594916917d0fee1192011c0cb02b201f491d802306920cf40e280670d6e0e8495a8e4106f9019e19e81c502b201f431180230692227495a80670a8e0df20acc62301a2008c1a48469067a019403080130042034c87290690cae056440681c5114220c20acc0c503960e842b84129912e) (ReplayFast.packedGroup 6 0x4c540e086c5143a286c507920b13f1125636284948e13188424342a38546193a37dc2fd24e20d061a08cf28da3188423480e915e119963108fcc89634fec28c44958962125228dc01d0c42138c131843487630ec428d46478e4240ca1cdc2fd076e0d1c686813d073600ac8fd42338d360b2c16682328b871b145df45bb85fa0e7c99783b70a4b34341a342558c8e0332129c25304a913862cb867a899f13d49e1903288d3188482c443589c60eba1fcd3d31e51018603089c083cb4a041a341d3838a074a05bc6390c2e0792010c0210e4602da1ebc691070b06dc168c6230c7242ac0b086a905a212021b7cf6702fe3a7c21a43558c460b62199c25924bd0c3e27b83d685530bcc10c41a78b862fd2068c1a702c502de010855706661a04415924b01a24c9c1548b91152202dc57381c5022e0c443a887530f921c4c0cc93eb012e2f54271830f07da453c2f88bfe85531b145c38a79158e14dc34381f1022e0c443aa88090d4617ac50b40d1a4960ccc0688b9115ce2dc40e281170e3e1382068c0d10c46492c41583330d8a23ec5c38b55158e14dc343811707f212f2068c82b01a200841998b710e3e2e440e28beb15221a045f984f705522ffc1eb8bd509c6058c1c6809123a90aa60108beb17e613dc5b88b910d02192439386a10d322ff41c28b3481a320ac19980210d020aa41aa835d01a20dbc34c8b8716aa1c9c29b8687171e2e240b884f707ae4f345c187af09c6058c1c680910a4a052c8ea4355866620ac3628b870d0e14dc5aa88fb05522e240b884f706aa2e3c1eb8b830c424f3440086a307f317741df8b8c87af47648bc435580422e1c5c484f716aa1a0431c86170c921c9c350866f0d322e343078b1b0af2094417d91df0cc90cce36883d700421a0441583330d0248e41aa85bb05e61bec29b8b9115224b1c3a587571fb20e947f783f90e162ff2199d23906aa0b0c23486fb099e0aa49c381f10e961d5c199831717220e947f7873086ab0d741aa8b908da30f5c010868110561b44161852b0e121a640e893f700691c2659a8537165d1b46384882b00421a0491c86990e4e1cbc7f784690da2492c15484cf03e240bc3a887390e622e445ff83c521b51cc617a86c504322e32397c3a50da100d615980348da311a492582a9099e0bd40f8902f0e961d741c182590da11c9e31c86170c9207960b081e50d5103460688b1a8e131c2458d47238a863f4a390c17127811c7e0b88bf28e371f0c3ed93a08e1713dca0a47098d8a2cd237ec1711ed11bee3858bea80cb1a3c1a780648def3fc40d945bb95ce14dc56e457197f214dc5f243f997e614dc5f140b7816e2b9a183c3a107f103061838212816f07c45484061939614bc4e140218b764b7c01040358ab615c2010c5bb0cfa00d45c28bdb124203041618a2b00c218842718559077e4c9c5eb8bdd15122f642bc8dbf0bc21f0c2288fc7012200847af4061806a2f6c4e086cb17be2f2456d8a2b03de2e145ec849b091e018454481fd012e0b7c6ba8ea901d202da030c0c1006a2f6c5e48adb170a24841ce8623077e2f74515835f03de01842f091b90f86502c3318fc7165a4cc47b446f58c46103432b45bb806a16ea108c3890d5101862f08061225607bc10840138026321a1d8c0130761083e009820e88af004c22b42638026098a117c013045d0576009815c8de3004c731460180261802377c013262d1bb600994008dbb004ca0846c780264d4235fc01321151abe00992208d57004c768468d8026363a334c01327d1165e0098e2e89d7004c4ff44d98026470223fc01322ad11b6009913c88cb004c6bf440d8026205216ac013220d0ace00988448547004c851427380263e52066c0130199097e00984ea8063004c018420380263d920cec2690d51055e31183be806b004c0ce8b8709e623ec5c580350cfa030444382c3135e046428287a70f92080c310855905c64c4c53c81571719080e009819d01822e2c01a867d110e0b0c4d78119170e13cc28287a11f8e23ec34893f70d3a107c5c183f7024e1b1c3cd8845171203346ff854d019e122c26c419d806a1a4433e80c105aa1884271819d05fa0edc0b091e5081a0a8c159419d818200d416a867d0ab20b8c2718621033a049c23282730d221aac295825f0ad6080c56e81c506c24b52101c11909e614143d58715061e080c0e28fc11b9a07c4558430f89c6056404881c503310b562328119018200d40ce812704e6107c16a8ad917961b540f78a2885ab046434883f708da0edc7f781610936165c1878dfd09e61a3416a850688db046434886ab0ad607146ec446584e6030401a819d1386265408d86d503de25fa187cbef08ca2fea16ad28900c109ce0608035033a4924570819d138a1a441b081c517ca460496982730f560bcc5e78715166218842718199076e02440b08af084e7460496987ab05e20bcc38a8b31084e064c1db9279151d067633e819d25be0b0a0cec55b0cfa0e7c89093c517ca2f3c5fb8bed091e2b8408d85310efd00d6060827317162e4401a89af033a2b1c2878b89036e0c3c53c419d97060fdc5c382d5171a3fbc1db8fc1163500d647d819d158e2e2427a8b8317221b7429e92f5171a1e9c2bc85dd00690e3e30b83be8587156c1cf923922420042139c6af01820b0c09386c513962b9c23681c504e6)) (q (ReplayFast.packedGroup 6 0xbcc9ce440581fe1a2444986a310021f143a684050c0318045108a8325e62b42300cd630bf74bf43f681ed14b1101607f868911261a8c40087dd0f461d343e285fb067610122fdc623074215ec6b191cd03d20fb405a82d90bf607bc8c9811b143517ee5668ac900da2b2a202c405175d17be3628b248b972e4c2478ba28b8f464c08b89888b4b2b4419b89b88b1b1b145d9457d85e64eb2202cba526de2b4216dc13f05b508e607f82390d461ffc3d688010f8a1b1420283ed239a2e2c5d78bbf0a5310bc294440581fe08e4351855710021d34362858d0af616942c2840515a60cdc4dd44058ffe10142be8ac68b1b2efc2c68ad08b4b03fc11c86a30aae20043a686c50af60cec00880210b4a2b4c9c38a848b4b20043af87ff080a08cc2bec42f0af916362bf84048b0b2b3419b89b48afb1eb4294c1350a511016400874d0ffe4a3496d423d8ac208f20d3c1a70c5d0386070857c824b16340924337869e46520acc4e302b1096e12d86ee82130cdc084432f89f210120e7c367039d0b26164832e81bf037c63b43e787ce311a059c61d01651606164821e8afb131c9d840b5860e02d455c43ef87de15f42cd456f8d8a2b22276cf2d1e66112479f40ad803602b402a9342893f17ec5d044958a82105416d4445873e06d216dc35d05b5105609d908109f6323a209c6c5093d0ed6208935e8763102c26142e58cf219cc8f582e4864b104c029851c838319fc91c40ff838203fc19284ed0b850c960e08623003a103435f865082df19b40b74233857e2b345608a5f1c222aca0ecc11725fd07060e0823301fe007427485410c620c6c0768ff30d7e03341d486550ce20b2c10741c1876a187c07f84e9256e08cc004869d281e0dec1d886bb03b20704362800913f22874503936f1435076630f867f03b20c949bd8414876b08cc36282ee8763007432b903f18f108e6342823885df0ed42ee85eb144508ce00e86ef00120074362869f0d2e0efc31e8fef05de1ab4119842b0ade50242ec4357812e35ca199c2fb06650bbe332863f08d2138c36882ee84731a1c3448b3e845f1b14569421787e2172a07fc0ff0e6203fc2f785e310bd03f607e8def1a42117469342159a26345c22d8f3081ff03fc24a410b8d8a2b4207fc01d0ddd03ae00e815680574a3c55b835715a10026378821700560024208801d0c3e1bbc117935f239611149bf85c7021500260158699042e19fc34e801d01d60024313842903f2472c10a85970062080c33d85a50e5e03fc65a42158b0200748e585a7266e08543a1400981d61d1c4ae82170c3e00ac34e904903b2002411c83b70261002630f86990cfe00742af837d076200241584239842e00ac30f83a305b103ae0158217003a187c2c282390676170c20680ea8473085c01587451b6a1d1c34e8239076e1cca11cc21700561d146da861f0b0a19dc33a86010e8e19fc34e801d0e5e343407f86bf05b213bc32b923b01d208e207bcd0d01ee0d1a06dc3a101b5101e343868508071b145d84325a0923fd40fd84fd03b5097e02780530369042e00e86ef0d3219fc9bd87470e92042c8eb825f12be0c92015c217003a1a6433f875b080e1694015822f080619ec08585c70b86412427e410b8cfe1a642d2801d045e19ec3a386ef0e92042c09e4749a2ba0d1a015c75b080e015c00e802b26b607ec3a382b30b85101e10b861f0b0a1b042034585803a147e327851f0ca1101e00e82170dde48943a3869d0e6500ae00e82170dde1d1c30f86990cfe16142d28057080e165c33d802b0cd21da2015c69909fa00ac39f8d108b0b1d1c378861f244a16143a4475b8d3a085c00e86ef0e8e36d430f875b0e66171c3b4c6c10c9d1cce1be87328eb7085c00e935f0c3e36d43a386f1019a13bc32b80e916763e3c7d4813d0e8e007434c80cd09de085c30f864f0dde161c39f867724551cc636287308e5f1a643974749803a19a432b903703fd1d1e1dd863f23d91d0e2048742848b19bc33b86750cfe09123a2c5810d3600749b1841d08124ce424147438b02107424144d98d3a289a20ac61f20d213a400b841526fa13621d8d1cb0cfe00742d386750cde0ec22d7c45b08a63272075c4290b5e495c0754741a2ce38e4307473f843638e499044d98c3e00742d78d9d09b11cce2c3821b00151cc686b8a168c0300742d785a9083a1802397c37d01b91c9e34c932d1f5e0e6a390cbbf174a2ebc5e08b99176e13cc38fc57f05751bd67db8102890f199431084870c5622b2378c01d0c97185c31c864a8d1b100434645c3803a1bd210bc2170b86085c2ee85eb10bd170e32285e50b8519163628a208c134bac50143b5977e179451041a7876a19141da81a68ba74c4450045d18c2e18dc32745c78776097a10bc63d092a085c34084e90caa3fbc165923b0c61120e34082030de1103e35a865086871ab432b42178c7a085a1a0c2fd068108ce1198687143a17ac5d74233846617ac5d78bc11732103c5db4233943a286450f840f1449085e24a84e90caa182412e869b0d3a00741be8233042e48ec63c83430ba2120c2c5907723c210ee09e81448687125427486090caa08cc10b923b003a31e434d843b0b8e0cd4065869d06fa19ec7c881448467125495b862303fa1a741be8a2709d2195430b90d30d36007417285d3068608cc2c68d0d18f2) (ReplayFast.packedGroup 6 0x2d644d986fd175110e673d84388e373f1435c46f38c3e41a221cc6b70d6a01cc21c45c18b8219ea111ce9719e2088c68546db981a30cc2478c3c8da7156c8d1469f8e36358a2c9c6230d821202249c1db0b2509ce311827283c7078c249468584a2122484a41ad8a8206b2316c6190c59087631c92b683c308749e981e107c119b631c8617215a183433784708cbb47bc1ef42658c82504c9b5826507790ece0e580f307660a92319c6691f1d18be980850688e30814238862e872f16341cb462f877a05822c7c58f1879184e75a86128c23496c1ed90948c1f355c6e180008c0336cc90842059ee6081436145cd8932184a0fac60f03ea18422e3c141195d170635d84990c1915c634e853f0ae10cc65dc8ba7066226ea2dac0030c2e17a42da45b78c363daa0c9c1c5032516d695b80208a8b382c650405580aa01342c2446b88d6151465043c9a23e110401783c88b4b1bcc7c085b2842f16342d285e3042d16ce27786568b1f2df412c8aa88793163c1e445a58bc617a460d458d8b1a30741f883f5181916361f983f51805161626e84778c363e121e4c617079218321e8c2a5055e187465f414b87a211dc0a5444f889e3b1a2bece8f08aa3a32235c46b02aa36da0bec17d0afa3d3c0a0858c8afb050c2be85848b1b3b6c64e44a38946211c6fe45859bb2113c6ed457d82aa05246d7844f1b61109601684248a8b3a1465c43f98c6e0f541fc8b168a7318dc36d45298ad203f222bc61705b110d62948cec82fb05f421a853882973d3c22b814b0a733d246584165888603f20a8d08501f9053e0a78ee902a2388a0a7c165029e389a299c5330b6a16dc79a45339dc616cc77645299dc61154773449f80aa109224ec5cd08850d4e6708ce50892337a07ec0fd06a511de0a7843502f9115e319817c886b117c2278e3a842b085468d8f3f08aa3cca214c3f5255a473a202cf351dda16dc7a243d1842a13b21d6c729049d0eae861910e867b0cf45d243718a6e2e5219ec52f175d0c8e342868717610c862ae868105c50c5e29781a8855b023404482ac85f7188c046885085b70fcc19e4299972614545cb42738a8a1034a0680cc84c310d47fd815884731adc35a8b4a846f08dc29c853315d908de56e852f15b504de1d68137064108ce3f9849e83ff1b4413941ad8aae02ec7f6840b09ba13e42ba81ad03fd000e00185370b1a000c29b82330d8a2c82119c6c5046621f400142338d8a08cc001853f0a6e14ac5c38411224e19d491242338d8a000c29b80ff159a2ebca058a1c8007000c90b86c5046603fc1ae86890d4620043a68003137a0cdc15f42338d8a03fc1ae86890d4620043a68003144a08cc54392f3057d08ce00180ff06ba1a2435188010e9a08cc5e08405057e15f45d442338006289407f835d0d121a8c400874d057e05160f792d880071b1407f8003046608dc4d08a0706e2299c4668aaf028a045c0f583110eaa1bbc4048b270d0a1a8a11bc2330006224c36280ff028a19fc5038a67155e07ac12d861f164e3a0c34285c5162105163628a07155e051459242338d8a000c07f8233155e281c1b889a1022e08dc58f865b0d4620043d18331164508de5038371028a2c9433f89a1022e155c9938b11268a12f2119c6c50006281c1b880ff046607045924233940e2abc0a2c1ef1ac61f343e48755100a04ee184865d0d450276313889c806f01ec17091d32731000e01b823901fe000c36281450d120d7435188010e9a027409d8ac7114a1a2435188050fa220043a685850dde2b4c2bf8232828b0d7436286890d461ffc3ab88010f461d340a28237062e2b3211bc8a5013a187c33f86890aae442455e858505f604d419186ef0755051604e8145257a4b620a2c757028a1612119c20b085e17020a2c2f3066e04d493a413ba5e6171a04ec9f9066e25f2001c0370472187c1ae869d06f603fc27486d320d240fc0938dfb116202747e1813f18f2000a04ec4e91e7e187c83484470cfe09e421482970532115c0b191531b1a00b406b809d093a3ce201bc2390c3e19fc344869d06f603fc44986a3100220143ff874d0ebe1cac3e887571d06070401b81e920924b6411b9145027603fc34488930d4620043af869d06f6152416d82328277187c2749069207e3cac83682d50276051211bc1e90cfe187c74188930d121a741bd80ff04c214a423b825b046e38441e88ac284c309d4449869d06f627e455e8a5908ee09640888ac700de33fa11bc23714ee0ce454d42378afe082c11b85c114e210bc5394037847219fc30f8e830d3a03fc1bd889303824d8401b86c504c114a64f48e1113ed125693393890ca5098607f868911261a8c3ff875710021d7c3a684950a522af41198ad305f60982294c2f325e629fc1308a84892b1a2435187ff0f5a288c50b8529143900de9b0861f256e41a4a0790a91ee600dc0748fde88ef09d407f8b411e0a49748478a6288534d8413c803708520872202c3a10abe468a01bc595088e3d049af8eb91dd639ec23b8d1b006e3cfa1d5c20b15a508e636280ff0d12224c35188010e9a10142d280ff0d12224c35188010e9a10142c287a304720c5c1149192862f264c1d58aca847303fc34488930d4620043e291cd07da15ec3a684050b0a18043ff87570d3a0dec3408557264e18bc55e8495062e46cc11c462f8e9a))) (q (q (ReplayFast.packedGroup 6 0x2d3a21dc6990c2a02da219c699076e1bea204c4ef0c424fe21d4c3d5210a14e21c1c5950bf50a6e314829b00550486054812086ef0db4500437187ea0fcc5c9436f811a12d21b4c68d0d8d0d5e7f6843f01750b6e338867505b50cfe24b8030861f48fc89c826d00610bbe017929285b711c41f0429189c6186c31b8b170ca601f41488162816702cc122c6490005087631c825c840313742ac840b0a8235ec3038575253a3fec25d418383e21712059c5950d8a02cc07f85eb0bd20bba0a3c617043902ce44980b30056051c00181fd04ca18740f486390b9e0c5c100805300ae32d40c182f304322e9c1228bb083072c7c1228b20828f000c015869d155e22940fe926106ea27e41c7819d15a649742658183233902ce4c98369132600ac0f489a105e608644dd800304ca07f2036c7a900d900ae005814700021b145cc40018d8a051c0058ad100020c3c004800b028e2ebc34389b90d322edc29b82db0d462d7c40083b70f6a05848c18bc08003002c0a389b915a22ebc001802b00022a0c19f82db01650cfe34e8382862f19d423040018016051c4dc802b04f2025c001869d1372185c31c8433164a2b445d78377022e04d400090811aa502ce0598b5e861f0d9c510414789b2051a145c3f70a0d051e1458681028e0cfc00485570d8a26c45648371172a10ec08b868714f612f49938b568517051c19f80090d8a26c45c98ac9047f14f43ad42398c7242ac20441cf83da0a2a0a3c147039e08e419f8699076e47b434082fd061e08fc1d4867b1d3e3a4211fc3b70d320bf427d8f67047e04c2187c33f0d32155c1db91ed05fa002c1b79305047f33cc169839a84730cfc0efc3b70d3205820e7c147067e0edc34c81cf0d8a47b43158fef02c2002411983230472077c5d38ba910d22e8a0efc11d062e077c5d9423993660c5c4da41cf828e0cfc1db80090d8a2b2c7f78acd06460c5a0a3c6c5028e08fc11c833f061e15ec004800b039e0bd48dc81ef12fa0d5c8e687cd0eaa103e08b903286af0fb41f980210c0e35ec08984f120661d2c73b86871439073e2bd89a7022e073c507430f801226f45b08bb305b7045c29b86870979051e362823f04720cfc004814705ea0b6c8dc81ef12fa0c3c8e687cd0eaa3e7450d430f87ee286a16dcba9137a0fdc08e84cf1775051e5b089a716b215ec1fb811d028e283a11fc6c504720afc2bd833f114a264c55e82db14b21d1c2068623159a2b3c066823f0c56175216dcabd159a2b3c265830e84731b142fc833f081e0e8c22b833f00120d5c34c848103de08e417a822504320fdc16d872b174d08e65ac83f7047112064c98a5903da025c30b8639016e10cc62643578bf20cfc1ab840f89be18e4204c74708110d5e19f83570d321a0405b435794360cfc004800b07ee08e44fc87ed044908e655e8a6f0472269a19fc8930d8a0cfc1ab8b1d11fe000c56481ef05e608641c78b9a867f1b142074265867e0992207c3570bd61a7420781ef06ea3ae2207c4e70d120d5c2f580030d3a0dd445286170c722b3418b8acb05b20e3c56981e1081e082c74a81ed09022962273c3570bd61a741ba8aaf03de3ae21abc8930be60d5c2f4800b0d8a000c177c2ef0e56285a1abc6c50d3a0dd4001800b140e1a2430b8639143a0c5c50d82d906ae103c240c2910d510d5e4be87ed13d610cc1ab443b83e20da408b8169062220043a886a30f924f3a20ec11b0da905161a6814487cf19d41f344098c461202203c6370c850ed627386d087671a642dd4107830e041a1a3c581068d0e0e00e86390c2e0efc95b81a6856315fc44042a98c2e42ac1df42458a5e1d6a059c0b3002e006c019867702fe25ba019c499006508e608e8f5a81c707bc154400ba6c2002a06ec39f2631002e26c80dd0e521a7430f84e90c9e1b041be800a81bb1ca4071874701ba14ac8d8803481bb495c07187290d3a0914397839510021d7c36982390e8e19fc30f8e830ab6036c788837d01ba009c0128f2b04360ac44fa8d0705e20e9442c887307050376204841d0d321d1c2ad80db0cfe00d415982d50b2e144c28580dd1a1a06ac81e911a848b1ca434c80e30cfe1a743a38549006a030c6da91d704890e5620386a285330bf4292839481c71ca414c80e3076a187c33f869d225208e420e834107460df47888413011a00941d981230875104e3a380cd081a13bc88d43418e8e1a641db839b06fa0d02071c7290d320a6433f920101c6160c20e84090b2e19ec101861104ce170211cc37d047109161be8244866313dc73b42998d3a289c34e84130e5e495c30f87290d8a0c8c34c87470d463b341198801100a1e8c3e883310b5636d49af92b70aee0fb431585bf0532081c1cd45ab866208cc09385ab08862e845c28ba91596172c114842f1c0916ae28185051e8604744d783f11361118675a860c844710bc74b822319c1091633a84608017187c6da8d9d0e7e002a090c55f002e048437b42398b56091411c475b823a196c93f86a28e93189c7284745823a4f0c9c247438c724542157c6b7055d170630c8583240219fc89483a324b609b410185c083cb07948fb4733a2ce4d9a398cf2720791cbe92b80fe8a73185c29c472b8c2e18dc95b4729a4ae000a2ecc637162e0f549e98fa10bb11bf66148c33187a460c60642998f461ed428182991746) (ReplayFast.packedGroup 6 0x413a1f2ce7b0797030c0638091079639cc23f8ed919da35dc213822d0186031c1e58e7308fe3b643cc80f51dce017477184c7084e31121e5c43519d9092e25084a523de3b92073c0cf1a520f2c04d409181ca039c04840df878623e406f40919ce60fc4676405d884e03d477390f11dc23bac0488d7701ca03a467688131db2438c370805d0fae3b949dd85b10bee0ff407f409198be43c4770842701ea3b9c06784a908b63b6407980ef19da092c1f28eed01221aec9bd43e589921352048cee101ea3b9c2548091084e033c62f90d508da4d54772424b9ce61e5c37283e5049511b675a84772539116e07a809118be0b7422d84750ad603e222dc4430426172432a422d8dbe08b221ac06903860fc21f2c069068a0902116c22d07c9109e07a8ee7084e3ba42318eea884f03d477384271dd611748788ee0884f111c07a8ee7086a3b8c2248f111dc1104e1a28e2281eb03c467680f51ce60fc6120815505150f2e6f4818703160dae74f8e5c85170d146f4424b9a5237a20d9c24b1b7d00e60d98251007109864c0811713f9004e23680130d85066e2b080da83333e743a58fc70eba154c3428968814313d408e92dc812f0a2c05089e5161a045c5868aab08b62f140cd8c1f161a2aac05089e506d60c443a887530f921ce43898097181e066429583f08333155c5868aab0826098428e4097812e019c1e5819888270fb420b851b245e30ea1f8c6d7178a02844f2836b0a822ff40e2816b00de29520cdcbc5161a2aac05089e50336071405089e506d60c443a987a90e26109c0cc8c0f012205641f69159186d066e586845b1555028658680a116fe0e7c2ad91a318760a2c55581f106d607f40cd81a704e9066e1b580a116fe0e7c2ad91a3161a30ec1458aab03e207f40a3837d263230ac5a8813f263d02861458a55161a0dac1f88c3b014240bc3a887390f922aac1bf8bc5052a4e9461f825107c215dc337859d02c21bc489f819a87e32aac58682f506d62f1452a8295267630fc3a586390e861d7412890911ec60e948f68b50851730ac586828b16a20bcc31183f1073a0b6460f836b25a50a2e2438639187e0fc41ce862b05160e948fc932d186e05b40db82510cbe303a1f8c48705162f144b88b7f0c7218fc61b8c3f036e10342758c0f093627940c0848f02e20f14732428b8c46120c3608623092e0a2c60f86810aae44245868b7f13ca0dac209874b081d0a2e1458bfd092e279427f8b0d023a12fc5bf83f1024e31521f8c39d023a0dac0b18c37181e13d41f8874522b22d443d0847123f23f1c9ae8c3e897f0dac7ce874b08271d742099030851712fc1458c1e897f188c4b88524851712fc61d849713ca295461b84f5161a0dac0f7811d06221d4c3d4828b036e303a25fc9710de60bb435f8486892f0dac1d08623113a0df4630436b86d62952243c623090719444b8840c88b707ac52a441382e230da1fcc9a5023a2cf21a3ca3b15d607ac54943298a263622147c28f0652116c2298cd086533a242338cce808727cc194871900862992194ca530e322aa216bcadd170e0b5c096834b165d0b5e16b8a8b06522f941a389230826000c9b88bea85af0ca45f2861f05ae2f9c1a38be90afe19fc49186c517d61a4436e862b1fa6359c2958bd702360fa45b38e8307f21f7c3a787a524f50fe613c82d717ce15fc2fe84871796123c5f143e984b23e9c819429585be0a521a3c34706522f9449186390db90f9e40081e923110d1e3628bea85330bf439982988653165401042d792461bbc010429583d61c120f3c3b70d8506962a193828177167c0664055802a131200cc5410aae1a042058fed09ba0ebc0d680bb20fe161433c805521e606941d180e705420a5410183e70032079a147c57d19a909be3378677068e472210fc65d0c3e0fa20b7c2d7043e33dc194816e836306d40d881012791057e1c187ed15a207ac54141258b2a049407f863702bd049619d826f0d3a0494001812d0b2a07f413ac37d1d7109be362838282bb022404784be824b049434086171d050496137815d07aa125c2c486370bea142c09283a10242120a137c72b07f1057e00485b482bb057c34d85d8809f075c2ad826f073e468c921801b00ae013c12f8159039205742b6888882bb023430b91210932057487f426f83ae09bc14782750c76185c32840c1818210f21dec54101750ec626e83b0835f031c1de40b1897643cc83c81af016108d6224823483b711f40ed45c18c9a1bb2212c017084916fe03d80f1250916ee1658fd48b0f377c66881431c310c061808fbc86db37dc6f884491be50a9e2c382a71af50d9e1b3836c86c739f46c3418986c6453204fc60f013e11240c48e55031235746e445878c4e161c0fb85ac854f19d4153820286ef19f412b4363a2820d8c1bb412d869204b451342c98c3e0b221b6ca5316120d7c5e143678c120db41b38ad083ab07543a045ab8cd24f622cbc6ab097d0e36271838c86d70dac5e24581873a4cba2bac9850bc2279229ec75d0c5649a4848452fa4aa0f82296c9e7023a3082292c4e904c618c2285c69b0e560ea2283c5d3262207b4530432fa6360cba279c541017601541ab4429823610a2273d3bd0515133e2ef8480899714b49b644b5883e03f2240c4f30a5a4c0a238c2fd169d118675e8ec108aa0d4a21fc2fd076e)) (q (ReplayFast.packedGroup 6 0x5d4129418b820a0afc0f592d91cde0c2414f8b8105e233cc1cd413183d6041430f867f0f6e1ee43a787391cde019c5c08e8313cd043e7868c07184a291c57e8c2d153a1c7c2bf86630bfa274499d40c9804a289c0bb814f020a126c0648f0d06fa3cea064c18f020a053c0bb802504b6025c0618a27019215fc087888117e6293c5528b050bce0a543e78b7b26f22d22087c57f17aa28ec5758a930bce0a543e78b7526f22ce2064c25b031e110c0828177004a025c5138bff085e0df479a40c3978e2ef45da82b1173d022e31f82b2804b187c0a7800b020a1a7400e800304b6056c3a3864f22ba1b0482489f4803b00740c780c304b60054013814f004a3cac0fd8198804b030c513801d031e096c0a780db020a00940cc8871055607a40984025831e096c0a780db004a0e7404540258cfe187c38d401d81860324013825b043600940a781050d8227d400e40c3818600540a7861f0cfe3f4c2b185690a86151c35c93090cae043c75b41778c5605dc9a0930882ef062c064802704b6086c082817703a20dd400188d9144e00144b8820b10f105de0c581771e56062c0bb825b0c56063c0a780db0c3e19fc513871b01170a5c005808a82630e84513808b000647b41d286c50261022e014843d0112022c4b8895b12a224c4463807111ea13dc2178d590c8d06660648027043600a421e80c3002a01dc005897112a221e41118930831718ac30f864f0c5605dc0c586dd09de416c0c7825b02b6025c2218049944e0dd4024418f8c3e4ada0c5c1050006187c28f41778c56252206ccb8116ea2ddc06c8b7a82b71d1c159414f89c6461c082861f03fd05361fc8aba81b7036c30f867f0ada159c13186570c9e08c414b8f2a826323744178909205a2292087c2972151036e06d861f0ad6446206dc56d0c3e193c06d82cd0cfe48ea06dc61f0ca2036c234800a81b718fc51381050c3e19fc087855b1d060b5406d88f5118e226c4bc891d052a21e2087c61f0b66072a082c10508d219fc082855920fe138c2c1929b021e04142c184e3063a3f0a087c10f0b060414271831d0cfe156483f8131053a40f2098c10509c60ebc0ac84170b0609ec90086390dba1522087c469020b087c082410982e20662082c63912a50126024800481f7267c4f389e3134a502c4c240f589a24232073c0e7258a04b444983651419039e962834f06ba0d6450240e588ba3262070d3a3267a107a06fc2e10361032e315869e818b13947f5409b809a04040cf812281330edc17e81308123276c21789ca807315841d080af00720c1a039c33922d6384202fc5590ab600aa00eca27003a023c1ba80031e72256c4bc848f127d01267df8404808f0e8468a403f976217845d7403da3ba064201dc4bb20f21c72002c0051dce02442b68e72801f049c09181050a2d0016002800f0122072c739400f801e024473981a31bd200ec676815b0ad63ba201dc073001f00140078ee101f60244739856b013633b2007c005001e111c22f807b19d9003e6bb80911ce6317c007803b019248ea01dc0911ce6031425480d7007a061c01d403d8122430c739400f801e33b476c8d77045a12a4373878b0f321fbc4d183eb04f209f474a8eed1daa075c1c082d304e23b942fc83d2801f35dc254803f0132005402480471d2a37a4775859900be032c76c822b134600f4373800f1f75032e254803f012239cc06280cb01be3b8c3bd847507fe140477440df8952035c91340cb812239cc21583fb0d5e14ca062c4c90d5e3bb2048c005086a33b40488e23028220446f44099800a3e2a048c43519da0014859813c80bf001403d405d895200ee9ea8d82800b039c02e80e11ce600140728d770076062c0c78e5d1bd205dc0238304807700ec77080f51dce03940488d7680bb00ec770800501c239cc084842701ea3b9c067818701ce03bc0728ed91aee12a46c186e90dd61c5c3cf83eb1dda1b0476f83c3038d00ee00280e11ce6042421380f51dce033c0878ced01de03940258ed91aee02040658ee921e211ec771805f098e05340a781b91bd206ac01d80c501321b8c06f87c11dbe0ae402e41b988f6474a0a7c0e11ce6043c676804b01ca35dc0658ee9029a11ec87880ef000a19dc3398427029e3bac2eb83f1138d053e76c8e7320ae3b7a0a6c1870316063c72e8de90a2645ba084c1bb03723b7c0848e228197038473980050cee19cc62f814d0196388a087c06901cf038400286770ce6317c065824081c3001433b867318be03b467680cb0ad6053a062c0050cee19cc33c80c718be09e413e83911da901763608eec800b0014676805d01373ba40a7815b0515001607280ed1aee39cc0028187031e062c1b58de8800b03946bb80f51dce001477080918952109c0678d830dd61e7c26d4005800a3b8c1ec846f087900160728d7700ba3ba407a8ee701223b8412580f51dce131c0768e7301ca35dc02e8ee9084e03843cc87970f021b946948de90136001421885210825026e0728d7701da039c739409181da39cc0728d77084e03d477380cf095200fc07087990f2e1e043bd86e523ea031445f809b1c4613fc6f481871f0d017607a8ee7019e0174771805f098e02446bb83cb07ca3b8425482b71dbe3bac11a87990f02043c1f8c6c10a650ade0768e7301de3b64040842701ea3b9c06782b70376) (ReplayFast.packedGroup 6 0x149c45a407f8152053c15f8853116a0b7c0f6403d825a01140418081038a045c01e4045815202740408085103e011441c882300fe209c09680bd103607ac14187370e9e046c18840bd813a20b4054881f05be206a03fc09d0152207c416882310360d2c1798081010a0b7c0f580bc808b027441180af0a86155c02280a9013a207c057807f0102021400e8249210e210441984ad220607c42ef857924d61cda05cc083010e02043d940a9815e19f404e8083010e01140b785571f0644241a480a90f7a154441f88b311d2045c09040a9808a05bc057867d0aae442404e808301021c543b281a1033202e405488228333020c04080a9105105be041808703ca1c44386874f1f8e1d742a880af0d2219f404e883f120e22cc4a080b9023a23a4902839d119e0f34174932f265a0edc21f82fd03323d9c0f1824721aa05ba0f2c09d0106020412081e5107e22cc8828940848302740418081105a228c882890083cb027404180810152208c41c811b122214c441e41a1914602e446d419b803a22d2057c9591236027442580830102092c3de8715015307140ca409d8106021c0d0855b013a1cd47e3875d0fb609044ac88f30aa60e7c4a38681003a44844b2893712ed02760d0809d1132246c040801d12ca46f443b409d834202bc49e825b00fe021c040895904a61ee43c887e1013a25dc455826903ce25940cd80a9095e0fcc1fb892f03ca251a04ec1a1030e01c449b89650cfe02720cdc081010a0972057c25b0342020404280af033625944ac82530f721f8449b897704d20976627923884b7068447981a104821d8c3dd895904a70684125c083010e44044a742478d2a0a620d0c1a10742091a0d0c933034109262a3910f09d2098a0d0c2490342228c454887b0102007445a9087095a15e42ef845110a506861248247073e039c129824b0342239c29a88de84a7020c043888d10fe02e43b187bb2202223a0d0c24b210e0e7c46f88e7010602042568443085e36640d08e6a8497020c0428fdd03e207ac00e886a849314ac2a18247073e092c12488ae8497020c043824b1152007445a83f51f9222ca125c0e70236244409088e88493020c04289011116238c1b08fdd03d62192123c0451b01073e0408085039d090605c88c48457020404287e483db020404281ed126e44341434121a0ba02e2019c1f11fb900c633a84fb09f2079c0198121006102ae2b0861b10aa130c055822a8277002409686a3027619648cc42358c02161a056c6290159079e017861d0b22079a118c08d0b99079e13385cc83c7079c0f1422d88c20d4c22f844e815b1574056422b811e0cfa111c61d21a1083e41b889f03da06ea0ecc127228a095c82441c384160d3400240d988ca083a007c00f044615542ab800f0d02007426c80d90d8a0cec3189327038626e45688bb703b22d7a06cc01d0aaa06b40fe802b045a000a007c53701b214fc1158555035a155c001852b045a0afc34e8a2701fe00ac4ec81e9064a045c007831107da3d4a06cc80f00061b142aa85570a5606b4116823101b20eac19642318a6e2b32116c6c50a561d1c01a85371209036600186990b2a1554340869d144e14ac07f802b03d20c948dc800f05e20fb4200930d09263d9c0fe85810a6e045c06c422b8a6e0b5a111c01d0ae105760ae86bb04b9087618582be82bb088c26e85590d6a057410f821d0769088e0b1821d0ab21374356815d076a1ab410fc6bf019a1b0c165865284370b342dd42178c02119c22e85c71931050e70a8ccd028637620ffc2bf01fe358a0f2c54106d1075e03492648367178416f81ed0365003e007851c838f16540f781fd1d9506ee1308119023625ea011c1130045053e31b814e83730d7c14a41b188220a9a090c3a10241068e30b85f0833f111c10b41998d320e6a0c7c3a104e504de3478136831b047427a864683170074010414f8b12185c2e8814f0ca105de24a8004808307c42bd82f504b240bc7ee93b90ea21d2c02087390fc21d7488190db0bfe180c84880d5031a129c16284cd037e1c920bac259025a40cc1f4853d0e9505ce707845f1c05053e79392b8828b07bc16f8169075905061f985ed03de3d4c0a240d788a6376a02ec0d700b904c61888247025a2c62087cc2900c6291a082ca6b00150006250800081ef493c944843681b7156417140a18d1e028206cc9d7132e26ac22c89d881931a442a440c3828232c204acc190a762fca045c2f30995019e78185a8804b0bf40f2401d804a007430f840d0ca2022c32b4025803a187c1df861f003a009436e863f1fa615a432b903d029e151c2a183dd059219fc2b186b90d821a4406d8067276e03dc1d181ab04920d1413785a680cf009400e81050c3e1b747e986910c7e15a49db865705920e6a012c025003a05dc0a781050c3e19fc513825b012e030c064863f0d7e1aec36080cf012a293c5528c09160a30e414a81eb05be2dec74189e100ce1cdc3a78130812b096c04b8105029e043c345861f0cfe13dc04a8a3b15d6304454983470afe0a5416f8b751d06273406c8131822e0c4206cc7510e961ce47e386cf050a153c1788251259d0256082814f04b6025c08784f70c3e19fc38f82bf12ee25cc52b8aad03d60b7c0988f5f0a9e122c246816d03161d4439c8067050a0a344f384a5094e025474180d902e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2cfa070c6c5012d02763628037943600745d2803703de2b2a01bc0371756038458f804110021f1400e8ba5013a3cf45d340e1806e2eac073801d174a02745d380e3159500de50d801d174a2b2c0f78933174200745d2809d174e178401b8623170a110c037842f1d961694695403781ce00745d28a7d159607c40cb8bab013a2e9c50d81fd1b7e066c3e68b850eaa39bc1888b59045201bc1cf855b2746038401b837119bd066e073801d032e2eac53e8ba5013a2e9c44b854709d22c7c0eb831a832f2e9404e8ba70bba1a7453e8acb06c605a497481759002010204ec197175600745d28acb013a1cac5d4800301fe010440087c502ea358a04ec1971756240c0cd8a7d1fde164c1dd809c8337065c5d5801d174a2e142f483631596240c0b4880100820e3c0014197a35a1a4c56592c3170a06645d48349003a2e9450d806f0bda07bc6b187cd0e5a093c12682dd040e065a0bac1ef143500ce0198174833316241ea8637210e49dc65485d0832f205c5d48acb210e14ac33e80e7170a00745d28d630f9a1d548178b5908d20b0c1b88229261906560888ec88313033435f865105961b0a061c23508d60a3c23384530186326a0c3cb730eb626a20c2c1111e2216b20b7c1f90836002a020c6c5001204b400e874702ae1a8c1ca86871fde24145d78acd0b26010453f4157801e04ee855864a808307c409d4033806601020a7c03311a5053601986cc82633044549825916e903b608b8508813316540578447026207f40768507013103b67f791ad01da0cac9b8409982ae292c098815713da287c0a78f2b0b8202bc0a6818505ba111c34885950cfa15e40b7912b14121f3409687470e7a1d5463c8285205e0944509844303be0264116842509f60c020abc14f02623cac057814d030a061c2e0844702ae071a0c3c0af088e110a0c2c14f05ba02bc5808acf0bbe44ac3e6872d14023d7455a812d2769053e09880af0b2a061c2ef814f159e29840fe8507031228020a7c70106921a44353852b0d9602bc0c385df030a04c4283814f0f9a1d54817819516ba00441888117136d06560988507015e061c2ef81850b2a07f4755844708863b2c2178a4305be2a620c3c1851602061c098859517722a840f881fd1496062616f8eaa830f02bc0a681858d221a9c31e85690ca905be0f891992591055e767876708aa339a0a7cd63186a2a8c6df8a4c826306dc098414d8bda177c5254131a6821c0405784470b2a0dcc0908fef065603b2090c623088e1a4422184470cae359c3b384b481db1a4431e934e81b332fc23e8276817b039c18640af815e007406c86cb1866185c85583bf0d96293c04b8b05177a02f411c81df154a152c5bd40bd83c202f206cc0af003a008409089330c461884359895b160a30e46198aa503e213a40a685410c6204c406c86550c7a1afc076831a829b302460c8e9d0236139a098cb050ce21a6428b851916920fb408982f325650486057801d004224cc4ad8c330a4a256c1df8c19012e30945828a4f008a1f2c3d4926e817b2c1404b8a4f06ea070c5a440af815e02f42b280b98172040636280f1803a2eda05cc69d031203c43628acf16ba0bd405c8a81273607c45dd82190d422ee205cc909159e1a740c48157017103c60a380fe817b02bc00e80bd01e21b145ae40f18c421a740c482f50d8a24245db83bf01732ee410c81ef143d02be057869d01720d0400140b983be0912057c0af003a02e4001869d031242ac30b83bf03fa0dd40f0802b01e2141c62e8e8281e32bfc5a28c2f0386292205cc0b901971b145db40b9817202f63628ace8173077c004869d03121b1454081691002003c0c240af8d3a02e421f80ae8173067400140af80061a641db843f06fa1bea054c5b1041607541bc8004813b09940014087873e360203dc11b24f901768f8807b01da03c479f82e11b1a3ccc26391d31e2237ec79684ed09a60172042d2d9029a04c2041cce71d9e11547654081819a10342d9407f89de188c16740478e8e1c9a022c5e1255100e60898038807b1ad425b9403036a04041944033807a1b1404e803d0106021c022882d0ab6007448588a30066000c465824511fa01fc4418047067601f4480890720f64bec274850e80ff0204042910320fa4e1a019c07f1146027400e890b010602140ef823911b600cc441407f914600744858045105a020c0438915045624dc44187e306761eec03f8900813b00f409688cb06b62172022c083010a228c04e80af017a3f7446d804503be2452022c0451106228c11580a8808b01144518085013a020c05e8fdd11b6241c05c8321120102f6451801d121607bc42e40af830e00f405980a9803a242a04ec03d025a0d444654045914600f40c3801d121602cc004812d005607a404180851fba236c1db81df0d321b0c0658914807b02bc01e80451202150c42e80a911060074843890b095a073c9cf8dbe808b00f40228083010204640cb870d010e3f1c03fc553120d00f6054803d10f600f4054801d112201140418081038a039c08b81910e221d3c9368310807b01140e28045010602040ca87110e9e01fc01e8857008a0cdc429407f8102021416f809d00fe0a2204ec1c5008901fe022873b0e26020c0408194807b007401e807f03e207ac435403d807a01fc2ca819a80ff214c040807f095a) (ReplayFast.packedGroup 6 0x5ac0378a4280b3150c05c852b00d20164037806b0152039c50f8983013a28f41bf926f25a601ec32d87ab05ee0be437f87af0e2a059c0c9813302f61c1c0a6842d0a4501a601380e70a86049c05c80a900d21a94295844702d61bfc3a6830b05e201d46498573042601b203ac44721b2335c8f88de301ae377a034c4471baa15cc0348c971f1201d4721836c80d3111c034915520a6348a05cc999159e071457b80f30a862bbc8da87ab0e0602e407740f3a3a22bdc29a8acf1332071455a813501e6150c20a801d210e2bfc58085df1c8903ce0738aef020e4b2c8da40ef81ce2bbc083853b02d5038e17e82fe81b7009c06d40c9803a2de205cc06f140102a608b811b139d02765218a01147a482c509409183de02f2012c69d004a023e0ef8340804b0094042c3130006023c0158011010a07f2047c4e30626068c00140858c7218741aa829303e9009e04280270d5a1942042c08f010a19fc33e8681012213a4271818b18d6107c631819f0b1a18dc07f4091804e0d0a047c67d06f9022e177843c811300441cb40278116022400a808d004e43b4795408b811e033407980ef0cfa289c33e837d18b620d40aa808b068a210a045c08b18b1023e33382cb2181022e620814918b5021633e8a2680fb05bc33f80110d3204140fb820323961382036c5450b5e381a030c08d011e42d200fc3030731004600f8007003a01b402088050fc201f43628011230e074426f88dd121a221447f917912110046003801f00da0104400807d0d8a00dc40387a90ffe3f1c40287e10e8e002400e855b05aa03340ab823302b6140c282805f00c2044c008808505ce153c35a816d035603a42ea862b0c7a1c8488a8b5714f646145ce408581724d62008c011073e0b9c5db407d8e8e00742ad83a1031e48e417d807d05aa033412f80a3039901b62ad80030c72058430b864903ea44bc00981c9035e17541cf86c880c3077c83d843b01d21ac48ed405f8346102200fc09d003a017c02088010012136400f80610d8a26e44c4816913250186362805f008220043d18157046609aa02fc01d016613643628037164a2b444dc8bb7023a0cf49bb4025816617ba010c59f0c5202ec33480a721d618ca00fc01d003e461c288802a803f188c00f8747000e08e400e804110021d343e28009025a103406685d500fe18ac31e802b03d24574360802502ae1b1401b80210e4240bc88a8186804307fc568401f800e0e1400140078cce1a6400f800700da008445380b30d8a00745684021803a01b40038697045e01b4030801f0cde199c31c83e10c2e183401084e920f607f402f802b0932448401783928043007c003806d010a01840d08683004208dc085856f01ee38dc0d440858bc6051c010406d8d22001c036801d161101b6003869100c22bac57e8697012e068434c80f715ce025c0bb8a6515ae038c5028a2703650186324801e800f001c34c824500c1019e7f28a2080c30074003801f03421a6434b866700ce229c01581e900c1019e00e800703421a6434b86c502be0186362806100ce2c745908635164d019e362835105e64b0410c8753173601b40704061964a4dbc5d740078d22001c00f808b0c323a7434b809703421a6433786730c5a02a422183df24ae019c1f6861103d241040e081dd01ce02143a987a90c5e140c08e83f900c2024416389848153007c0459257088e02bc003801f01161864337867307be019c308904101f607740738667003e022c30c889d03d21a440d08699010a1d4c3d480a924de2dda054c6670c3222743488697012e1a643378109134a02a44c24007811619bc13d808b003e1a4434c866f0cce032409f861924ae06141bc81d9000d03ee14990408117007c31c8665003e051c3488697003e185c33786390c1a4eec34c83e11ec203ec74e8097034200841cb841f085e3bcc7d68f4d0b721e8496d808b01ee2ce207dc6911d3a1a5c04b8699021e2d0a045cb4d011630a200fc6670d221a5c34c81a100063a7400e801f01f6025c0cd868302ba00840cb83f50bbe505c179829f09022d0a0cbcb4d277e30a20aec15d003d03ee001809715762bf458482bf15ae133c573817714ca03ec7e0899e81f74f140398ac4803f1a4434c80030d2e025c00e819b1d3a068434180fb15762bf45848b0528360afc57584cf091e2b9c0bb8a6506662b1400f85310f4e1e8400887912576065a0bbc4e9012e188c1ba8a2701c605da07dc1c30d221a64001801d01f62d340da81ef141903ee33392390d221a640018697012e00740cd8e9d03424b6c3a58a27270a278c2ba80fa83871a4434c80030d2e025c00e819b1d3a010c51381b525b61d2c96c41b58d221a6400181a11686107459541a1803a1a4434c8697013a025c74e8af5167a30740318a40833715e42bf8c3c832f278c4cf89db0e1626920a2d0410b990506438851105360ab202ec05d042904a696c902f1625048632882a30d85038e55d820b14090386070801d184d03865d880e102521654071894b112e06dc0ad812105ad04a60718129036e3012094c1290166025c3488b3f15f24b0c16b8141148904a6071855b0632065a071c01d184e2a6c57c81f11762038c0cb8a4503fa066c0a2812900de0b5a094cbb115f2038c0948eb88337065c00e8c270bda24cc16b41978806025a071c12d0696)) (q (ReplayFast.packedGroup 6 0x114878806d106e06ec10785ed010501160fe8127008a20dc0dd820f0bda3b3c673845f1d85013673d8079087200ec00d80cb201100fe09380c280733af41408d90802b4ffc7f8844502fd004e7e980130a8e04442b48547002a110c82990df0026151c0458015802600542b1804c802b004c348854301e6151c0c5801d01fa107c02b84250ab218a42cb401380260bb47e980130a8e062c2a18039002a00a402a843d230e1084294403984360332009c691007e0a940098fd30ad600e401f856901f100e62a180c7007e00e415286910126019c1eb80d88127151c03c801b007e00e486c91d311c2005c0bf854309fa031c34886b501924cbc9db40519e2e114c7894045808a05e40728c9c808b05cc650403f836e0dbc7e9809b0a8e0b842a18569012600fc028841f0c4e3ada01fc18b0d2203f484d8443008a167c01f80c0808b062c07e84430d2202ac0228335017d0116093818b008a1d2440e80d308d608340dd82171bb1026e2a382e10a8607040518377083e15a4031c54703161a4402280bb04aa03342b5813f1faa0ee41b980c1029501160b2818a807f0e741e640398d660aba01bc1ab1fe2491418a8424804713e42c5809a80172b3400e8baf0046002c0cc8693210e1af45d98d670a56062c01f8429006d002e0058bb4801f40bc81981e90071002e008801d175e1a74007800b0a7e00640c5400b8d3a002c007cacd176a03ec0738125015e02e4070832314fe2d6c2ee818280172b3429f818b120a03ec295800f00162ebc092802380462872005c55f0362002c30c85831fea0c940a2403f831617b450e4023975e07bc07380e100462ed410c82f31642010440087c50089008e0008baf00c600dc0118baf007e07bc073824301c1018e07081ef01ce13d40318b210d2a4b94961818a81f71a7451389b5003a2b340428025022e2c845ad8fe70081009e01388a681b3009c06c40f7804e1bd2079c02703b503c6013937a8183009c06040ef804e0c0206bc02708750346013909e8197009c2db40b7804e02da064c02707a102fe01382e4817b009c06840b9804e0b0a057c027247102ae01382128153009c0b1409d804e448204dc0270bb502660139406812b009c7414091804e040a03dc027113901d6013932680df009c91d406b804e12ca026c0270541007e013867a80330064314861b040100661de855d076201342a08357003e102c2ae83c10c36130400c401f80d60e7c20583c1077a13742c2811f0156026c00f406b89e606b2033c027221101963628b6080b71ca40274059803a013e362818b000a009c9a280b30bd2000c34e88a7144e14fc12286a310021f143a6805907e6013a02ccb1d15924e1c53d404f8706168a002c6c5164a2b44179818b000a2a0c0338bae800b009c3628b25010a229c0014001803a00140008099176d0006000804f003a2bfa027c0990009000600280990002016400e804f000a026400081a50009013e0028099015e305c08d853b18464a840324001803a013c54f80050002156c18c404f800a1b2c002801d149209e40008c3103724ccc064400580b6007406580af00b6013c2f180050002004419d80e700d62a045678b2302d205d2027c00100b60044027806e800b01bc002800100b60044027c12502550016013800100b600442af8313000644841cf8639067602bc22380e70b620f240378245016e19bc1bd83e11ec2013c00284ab0d8a000402d801106764e02037c10100b501ae362805b804e016c91c800080b72c140358b7b05ea00746198aa503e2016c60480af07e645349dc82251872177c154809680d7009c000801d186602bc6128535058501a601393c480b7016c5bd802701ce000412b8aa5184a2c14057895b003a138c61981f1177a40bc3a8874b0f921d5c9c68339012e2d2402f80ba80b7009c000823d266a30ca02cc01d16890006057802701ce0164034806b0aae01bc08b8001177a071402d8c250a6a4c9c23c405b80b2000400e8c3300d22ef40e2806f022e01ac0738aa503e20c443a887530f921c4c9c6809700b60cbc27187090ba2402202dd2ed18110006080853f02a601a4037811701ce02cc2f48041097a200440387c50e1e1d340b48d690dae0454a0281e903e60004015805b038a2d7406d8a8080b7016c0b5816700ea0fbc0a640758dce1c1c3f78191037a05ea037c05900dd01ae02c806b00df2b3c3628b0480d7004403783ed00d2041c0938059088e039c5de8095183207148b9807b017e0af417982f90dfe1eac0b38715032606f40bd87070df2479c2a4806a80df0164008806f003a30ca037c06900b200440838447012a306409383f50a923802034c05908e626da02cc07500d2016403a89d50a6a111c048844313be10bc05c85df130601bc0f781951a55024602c908680eb1c8c03a406b8a7601ec37f811702d601ac0b3805b088e46d490592d3025e04cc3d582f70e2a0ad40bd8707029a0f3c216843d1c1101d609380b9022e0164223801d012201bc03a853b0132305a048c01d024e02e408b8059088e039c51e8a490a760fd405e844b1c02141c50980db083d01d664f82e100f243642df8327002e4ffa02cc0b90a56150c02c8075038a00dc50f809101e101d62a1852b0172260c4e7809100d300744ee40598172150c054852b01ce0164609807b0dfe) (ReplayFast.packedGroup 6 0x7e02380030d36003c2c4801f003a00842ac861b0b12018431b84e3247e250c18e84fd0e6210942d5402180061a6c055861b0b120184007801f09f618dc271853912860c3c3988038801f000c1488011000618742c4869b003e184c16c8293074200aa006c01900b1000e004801d0022003419d8003008220043a680e70d3a0df406e86c515a2057c8178b5e801b0074001869900221d1c0128557001a00ac0fe85110c460202006c62101a2138c8c3838d0746029c10f400b803a1914004c02d001204b40064009805a002c008800f004219d427c802f0012010440087c5006200ac0f485a307da0fcc0c5803b0c3a079c2e6808d0406014c303403b805e002402088010f8a002c018802b03d21674330874d061207fa018c02d0c4600b48688010805f004401084f90cea002c0168003016618741188030804300b4006804110021d343e280090022002c01f802b008a0134089802f20360fb48e680210b3500be022869d06fa10cc008800b007e00ac026811f0652044c022803b008220043a687c5001e014415f850d005d01460f790330d8a283a026c04500760044005803f0056010440087c500124fd41f691cd057e07bc3628a24808b0044005803f008a00aa01fc04110021f14004803f001d00ee0078009008220043e2803a807f07a401dc5a307da00441f9802f9af6062a010c6610439003e3628011001600b4564833b0042003c5ab4021805a165419d8024801f002c059802b07ce0102006c003004e02ca005c011005a0c84026803b048a010440087b50ebe1d343ff802d00020034007800b005e15ec36293251379002e362800a801b014401f804d048a00b400886290aba002402088010f8a47341f684c1015a00342ca81230d32008407b4051807609140208801007e044c6b481ef009a285201fc24500120104400803b009a1f1402a81ef00a200447aa802d007e19aa02ac24500120104400804d0f8a358c032405187da473450a404d80221a741be8047048a0024022832f009a138c02e818a809b110484283d4808f0064008403b8076091411c802c808b088c016403f82b20a74234403b805a0914004804110021f1415f91cd07da07fc0f487dd0af602d401d86990c5201fc0c4403b805a18a42ca81410d6e130201cc55d083100be3438330805b00e40169187007500b6016802f007700b4004812d008a1b1401d8a7b02d22b22016c02d0b2a00fa022c02d0b2a2004020803f809e000c122803d802219b416d91ef1af500ee016869d0fba00440928a270002002c19184f700762af452c8ad322f215e415f823b01ae2aba01dc02d007629bc54282f5274d00ee3a6816903e24e1c00485dd205e2c5201cc0390ab200b41d180d0807300b41d180b3008220043a687c5001204b401581e91ac616743308309057e115c008402d80720e7c03d802d0c2e000a01cc595004900de03d802da65a0edc1d98faf0c0a47b2014c0b3010a2c9200bc0291612005c4f18117178607141b3800125fe023c5be40299612005c4f18bc3038a0d9c5a6837b05e60cdc3a58757185204d40148fd903a6307429585350aae04fc0c583c5075638aa00bc02d16fa005c057839f006e011c1bd4037805a2df400b8069093630a436d836708662d3409f84d6805b02bc4b3802d005e2d345548bc3185201cc3248c3c805f138c3a3805f019900b65548b0905ea0dfc5e18967005a1a6406b8747040a126c61e858f0db60b5437e8e790f7a0f1c3b28f22805b2d346148bc3074e2aa41bf8b0900e60ce461e8759016e1d7c337852e80371464278867100360002014c119236a14c4966401b9fde1b0c04b862b0e3d005e30b8094802b010402d40139fa6151c0c593410076005c07e8015002e00ec01b8fd30ad64d042a385430026110c21e909b005e006c1f192950e021a440fd93630052127404c8fd48053062c23580d3041a085c0a14015802e00ec9a08fd30a8e062c07e8015005210f200ac21b019a03a400b803b1fa615ac9a085470316150c00980fd088610f4017802d00364a5400a81ab008a07ec9b140179fa6151c02a8017043631e200bcfd30a8e0b8401d80370ad64d040c585430026044401e803900f2474c00b801b002a12640d5809f113e128c4c6403d9fa6151c8f84039807a00e422e84491b363b2c1408f1c8073014401c84531b2a0a04761403d807a00fc2268f151d820a046c9403f9e3e3b3c1408d9e807b365c78d82811d8d00ee7e985470a8600dc00e841e806f3f4c2b1856b2682151c2a18013006e031c01e803b21e248a49ef804d1f1e1894212813d007e062a026c03b007a00dc0098691027201ac16083a2807700f401b8fd30a864d042a385630ad6062c009803b1f0a12e438e81508077031c0c586910d6a186c1e6818100764214804801b00ee03f201dc127031600ec0588017003604f421e817c807b00dc0638fd30a864d042a38ded0ac615ac01e804d0d6a037c031404d807a3f4c9a08547031621547c2908505c203f201ec6911fa600dc06385432682151c6f685630ad600f410f40379fa6150c9a085471bda158c2b58691019a01340528057007a021c8d08af107b6019c0d58037226e49142c1801e80cf127c19485830121015e05284bb0c16031494a861b2011013600e8fd30a86049c2b193410a8e062c00981fd009a))) (q (q (ReplayFast.packedGroup 5 0xdf401f40478076011600e80030087062c957908c8083128400e80030c2e18e4021823904ca0b44020803b0cde001c2a0860d06aa062c24480f52535010e31c84a1003a035c02180070d8602dc35483b9071609b4203822101e200ec51381fd00720dd42de40438c72185c25082d900861b0c10880b68087185c25080d70c7219bc34b83e10c1a00ec7b08fa10091010630b8639062e0b4433780070c1a47bc8934035806a0d5201fd0b71ccd005e00b82eb00dd005e057810d09de072a001c003002d006e001801a807b000c098403b8006025a01cc003008500de0018e9c806b000c038403180062542017c003180500b60018b388057000c549402980062baa012c003180d00860018b9e803f000c49d40198006273200ac00315e900460018a96801f000c5ba400d80062902002c003000a2f1a004c699076e3fbc17e91f7003a3d9c077817e800b0afc9398009001a0edc34c800506fa038a006c003057e49cc004800513ce2d4c0068c210a5a4e143a987a900023f6c8ac852b0006001400e801707ee304406d80bc801b000c15f8b5305e649cc004897312f2155c0008c2d09ee1a3c00e8075002e2ab40f893af258e066c3a580971f8e1d5c34b8fef0c7a04dc9fb83a5019a295c1ba81fd0a9a0c7c0678ebb04122352004c003057e2e0400289e701da0002002c01d0006003c6088009000a2e0415f8a27015e2ab400b81f1205e1d2c3ab875508120032007c003001200145c082bf144e02bc556801703e240bc3a587570eaa00340018009000a2e0415f8a27015e2ab400b81f1205e1d443e481c9185a10746108631031625d452b400d8006000415f8b8105ea25e461684f70672089c5a980bb012d00260018bc6800b156c03a800312f200141dc801d002e02e42958034800b00740018001185a13dc5568bc7057e005c7f7809703364ebc5a9839f006d000e001813b0022003402c8009000a00f40014005800a0044111800280130014001839f0022157c04e4005801e000c00485832402001430e807d00b1003e0018009240200140d88010801718e485581208013001400186c5047200a2002c01d03fa00ac1228009003a001445b864b00050016005801d03fa003c00281eb01ce002434e8127106e0c446f2875506f220240204005801e0074002800b01ce00245538991152a179411f400f803a07f401580e70012006400a88010e9a003c4c8801f081e29d200fc1fd0056006402781df0005003e00e81fd0056006434e8005034e002c07381eb04e900160018009003a003c3958004801f000c00786410669003e00f800f0d36007400186170e560ea40fe80950055) (ReplayFast.packedGroup 4 0x3a003c007036e004c00e8003000e08e4132803b0af2009c0068001005200940ce8021003200b427b800f05e64eac0b883a7235d001e31c8617001a0004009801d0006001c16c86490052009406b802b09ee00b40f8800b02c202dc1c481f48017004c34b803b282a1d2c98740078c2e001c005400d8026010400b8013003a000c00084a1000a15ec24780370a9a1edc3dc87c70f4a1e443f09177001a062c04484371c9e12bc9c5914f0076118c13f80eb0a2a0042006c001002600142478017006e15343db87c70942126c00e800300361b646b1800d0029006e2748013003a170c011400d83de003200bc001002600740018557002e18ac31f863d0c7200ec0028579091e4b9c3ef87c7086e062c31885410d821aec15d8881003613c401880f709620b540914017802e004c00e84a10c2e126c0008005091e188c011ca2703fa00e41be8eb2802f004c00b80410009005e2fc80170002123c009801d0006008c34b803b256e010a011c00100261b0c01180350c62431424240358076123c02240238d8612842fc849b0002004c00e91b70006062c1f9848f094207f401c8ebf229e414c3e580231d8a1e4c211938b0096115467140178002004c002848f0aae128400e8003067600d403a849b0302005c318818b008e0fcc07591c3144e)) (q (ReplayFast.packedGroup 2 0x1d2c248828522063c8c1c3812901aa06fc0a7400b8002004c006802509ee00240158029003a000c00380050af600849d7834100590026009801d0006001c002857b001a000405781b7005223440108019004a002c017818d0142003c004802c8017000400981b7001a02bc00c802111a200a42ab807501da) (q (ReplayFast.packedGroup 1 0x740018007000a15ec0068001003e00a401580250016003c01e8011025a00ca008c00f05ea13dc0f8801f0af600b434793ab0b4239dc19987370ec2) (ReplayFast.packedGroup 0 0x40549187000e11a4332838d01d21afa000c0090026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28683 : (runProg 6 (evenMask 217) (s28683,get4 s28683 0) p28683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h96 h111 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28683 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5080 u84 84) u90 90) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1740,Z5712,Z1740,Z1740⟩,⟨(R (R Z2743 u54 54) u61 61),Z7148,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4200,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R (R Z5239 u96 96) u109 109),Z1088,Z1088⟩,⟨Z1866,Z6716,Z1866,Z1866⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7451 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4431 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5392 u90 90) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z6820,Z2151,Z2151⟩,⟨Z3437,Z7646,Z3437,Z3437⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4911 u84 84),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1461,Z5582,Z1461,Z1461⟩,⟨(R u121 Z2535 121),Z6983,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4058 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5121 u84 84) u96 96),Z969,Z969⟩,⟨Z1760,Z5784,Z1760,Z1760⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7205,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z284,(R (R Z4262 u90 90) u96 96),Z284,Z284⟩,⟨Z1119,(R Z5287 u109 109),Z1119,Z1119⟩,⟨Z1924,(R Z6746 u116 116),Z1924,Z1924⟩,⟨(R u64 Z3089 64),Z7508,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z484,Z4476,Z484,Z484⟩,⟨Z1364,(R (R Z5434 u96 96) u107 107),Z1364,Z1364⟩,⟨Z2198,Z6856,Z2198,Z2198⟩,⟨Z3501,Z7734,Z3501,Z3501⟩⟩,⟨⟨Z686,(R Z4953 u96 96),Z686,Z686⟩,⟨(R u126 Z1546 126),(R (R Z5608 u96 96) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7037,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R Z5155 u84 84),Z986,Z986⟩,⟨(R Z1815 u107 107),Z5990,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u127 Z2862 127),Z7282,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4300 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1975,Z6770,Z1975,Z1975⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7541,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4559 u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1390,(R Z5477 u107 107),Z1390,Z1390⟩,⟨(R u112 Z2279 112),Z6891,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3546,(R Z7764 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),Z4992,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1612,(R Z5639 u96 96),Z1612,Z1612⟩,⟨Z2637,Z7059,Z2637,Z2637⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R (R Z5200 u90 90) u109 109),Z1046,Z1046⟩,⟨Z1834,Z6534,Z1834,Z1834⟩,⟨(R u57 Z2946 57),Z7326,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4376,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1194,(R Z5357 u90 90),Z1194,Z1194⟩,⟨Z2069,Z6799,Z2069,Z2069⟩,⟨Z3357,Z7589,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z564 12),Z4679,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u12 Z1406 12),(R Z5517 u96 96),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u126 Z2394 126),Z6932,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3593⟩,⟨⟨(R u65 Z853 65),(R Z5034 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z5670,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,Z7078,Z2670,Z2670⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3864,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z922,(R (R Z5094 u84 84) u109 109),Z922,Z922⟩,⟨Z1746,(R Z5730 u109 109),Z1746,Z1746⟩,⟨Z2761,Z7154,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4211,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5248,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1871,Z6720,Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z7469,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4440 u96 96) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5406 u90 90),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6830,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3446,Z7673,Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z4924 u96 96),Z653,Z653⟩,⟨Z1475,(R (R Z5590 u96 96) u109 109),Z1475,Z1475⟩,⟨(R u121 Z2544 121),Z6995,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4067,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z974,(R Z5127 u84 84),Z974,Z974⟩,⟨Z1764,(R Z5805 u107 107),Z1764,Z1764⟩,⟨(R u126 Z2818 126),Z7232,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,(R Z4267 u90 90),Z290,Z290⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨Z1937,Z6753,Z1937,Z1937⟩,⟨(R (R Z3119 u116 116) u128 128),Z7516,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4496,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1369,(R Z5439 u96 96),Z1369,Z1369⟩,⟨(R Z2214 u47 47),Z6865,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3509,Z7743,Z3509,Z3509⟩⟩,⟨⟨Z693,Z4968,Z693,Z693⟩,⟨Z1555,(R Z5613 u96 96),Z1555,Z1555⟩,⟨(R Z2608 u116 116),Z7042,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R (R Z5166 u84 84) u109 109),Z990,Z990⟩,⟨Z1819,(R Z6022 u116 116),Z1819,Z1819⟩,⟨(R u120 Z2907 120),Z7294,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4318 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z5341 u90 90) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z6782,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3318,Z7548,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z551 12),(R Z4600 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1394,(R Z5486 u109 109),Z1394,Z1394⟩,⟨(R (R Z2292 u76 76) u107 107),Z6895,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3551,Z7798,Z3551,Z3551⟩⟩,⟨⟨(R u112 Z799 112),Z4998,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1623,Z5653,Z1623,Z1623⟩,⟨Z2656,Z7063,Z2656,Z2656⟩,Z3780⟩⟩,⟨⟨⟨Z141,(R (R Z4156 u84 84) u107 107),Z141,Z141⟩,⟨Z1058,Z5210,Z1058,Z1058⟩,⟨Z1838,Z6554,Z1838,Z1838⟩,⟨(R u121 Z2951 121),Z7358,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4391 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u56 56),(R Z5369 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6806,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨Z3376,Z7593,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z571 12),Z4695,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u12 Z1410 12),(R Z5524 u109 109),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6939,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3609⟩,⟨⟨Z864,(R (R Z5057 u84 84) u90 90),Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5676 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,Z7097,Z2680,Z2680⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R Z5103 u84 84),Z942,Z942⟩,⟨Z1752,Z5748,Z1752,Z1752⟩,⟨(R Z2769 u125 125),(R Z7168 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z247,Z4231,Z247,Z247⟩,⟨Z1104,Z5256,Z1104,Z1104⟩,⟨Z1885,Z6732,Z1885,Z1885⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7484 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z436,(R Z4451 u96 96),Z436,Z436⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5418 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2173,Z6840,Z2173,Z2173⟩,⟨Z3454,Z7696,Z3454,Z3454⟩⟩,⟨⟨(R Z673 u30 30),Z4931,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1490,(R Z5596 u96 96),Z1490,Z1490⟩,⟨(R u121 Z2551 121),Z7009,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4074,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z978,(R Z5133 u84 84),Z978,Z978⟩,⟨Z1787,(R Z5824 u109 109),Z1787,Z1787⟩,⟨(R (R Z2849 u56 56) u63 63),Z7252,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z294,(R Z4276 u90 90),Z294,Z294⟩,⟨Z1129,(R Z5315 u90 90),Z1129,Z1129⟩,⟨Z1951,Z6757,Z1951,Z1951⟩,⟨(R u126 Z3206 126),Z7524,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4508,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1376,Z5448,Z1376,Z1376⟩,⟨(R u12 Z2246 12),(R Z6879 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3521,Z7749,Z3521,Z3521⟩⟩,⟨⟨Z702,(R Z4980 u96 96),Z702,Z702⟩,⟨(R Z1577 u63 63),(R (R Z5620 u96 96) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2613,Z7046,Z2613,Z2613⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5178 u84 84),Z1023,Z1023⟩,⟨Z1823,Z6062,Z1823,Z1823⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7300,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4352,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R Z5346 u90 90) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z6788,Z2030,Z2030⟩,⟨Z3326,Z7563,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z555 12),(R Z4616 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1398,Z5501,Z1398,Z1398⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6900,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3568,(R Z7810 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),Z5015,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),Z5658,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z7070,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3789⟩⟩,⟨⟨⟨Z164,(R Z4172 u84 84),Z164,Z164⟩,⟨Z1072,Z5223,Z1072,Z1072⟩,⟨Z1849,Z6614,Z1849,Z1849⟩,⟨(R u121 Z2956 121),Z7412,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4414,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5376 u90 90),Z1235,Z1235⟩,⟨Z2083,Z6811,Z2083,Z2083⟩,⟨Z3385,Z7599,Z3385,Z3385⟩⟩,⟨⟨Z609,Z4704,Z609,Z609⟩,⟨(R u12 Z1414 12),Z5530,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u112 Z2495 112),Z6948,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3615⟩,⟨⟨Z882,(R Z5068 u84 84),Z882,Z882⟩,⟨Z1723,(R Z5683 u109 109),Z1723,Z1723⟩,⟨(R Z2687 u56 56),Z7129,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z5116 u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1756,(R Z5766 u109 109),Z1756,Z1756⟩,⟨(R u126 Z2803 126),Z7197,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z268,Z4247,Z268,Z268⟩,⟨Z1114,(R (R Z5277 u107 107) u109 109),Z1114,Z1114⟩,⟨(R (R Z1919 u103 103) u109 109),Z6740,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7499 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4462 u96 96),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1358,Z5429,Z1358,Z1358⟩,⟨Z2185,Z6844,Z2185,Z2185⟩,⟨Z3491,Z7712,Z3491,Z3491⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4944 u90 90) u109 109),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),(R Z5602 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2576,Z7018,Z2576,Z2576⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R Z5142 u84 84),Z982,Z982⟩,⟨Z1791,(R Z5833 u109 109),Z1791,Z1791⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7267,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z298,(R Z4295 u90 90),Z298,Z298⟩,⟨(R u7 Z1139 7),(R Z5323 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1971,(R Z6762 u116 116),Z1971,Z1971⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7529 u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z519,Z4539,Z519,Z519⟩,⟨Z1384,Z5462,Z1384,Z1384⟩,⟨Z2256,Z6887,Z2256,Z2256⟩,⟨Z3531,(R Z7757 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),(R Z4985 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1594 127),(R (R Z5627 u96 96) u109 109),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2626,Z7053,Z2626,Z2626⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4136 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R (R Z5195 u90 90) u96 96),Z1032,Z1032⟩,⟨Z1827,Z6194,Z1827,Z1827⟩,⟨(R u57 Z2939 57),Z7309,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4364,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R Z5352 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6794,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3341,Z7578,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z560 12),(R Z4643 u109 109),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1402 12),(R Z5511 u96 96),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6925,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3574,(R Z7828 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),(R Z5025 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5664 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2664 u116 116),Z7074,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4184 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1076,(R Z5235 u96 96),Z1076,Z1076⟩,⟨Z1857,(R Z6682 u116 116),Z1857,Z1857⟩,⟨(R u121 Z2963 121),Z7428,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z386,(R Z4423 u96 96),Z386,Z386⟩,⟨(R u57 Z1245 57),(R (R Z5385 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2117 121),(R Z6816 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3425,Z7633,Z3425,Z3425⟩⟩,⟨⟨Z621,Z4716,Z621,Z621⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5560 u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z6962,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3633⟩,⟨⟨Z909,(R (R (R Z5075 u84 84) u90 90) u96 96),Z909,Z909⟩,⟨Z1734,Z5696,Z1734,Z1734⟩,⟨Z2719,Z7133,Z2719,Z2719⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R (R Z5082 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1741,Z5715,Z1741,Z1741⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7150 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4203 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5241 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1867 u116 116),Z6717,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3018,Z7452,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),(R Z4432 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5393 u90 90) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6822,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3439,Z7648,Z3439,Z3439⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4913 u84 84) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5587 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z6986,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4059 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R (R Z5122 u84 84) u96 96),Z971,Z971⟩,⟨Z1761,(R (R Z5790 u107 107) u109 109),Z1761,Z1761⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7217,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z287,(R (R Z4263 u90 90) u96 96),Z287,Z287⟩,⟨Z1121,(R Z5288 u109 109),Z1121,Z1121⟩,⟨Z1925,Z6749,Z1925,Z1925⟩,⟨(R Z3095 u58 58),Z7512,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4480 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1365,(R (R Z5435 u96 96) u109 109),Z1365,Z1365⟩,⟨(R Z2210 u47 47),Z6858,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3503,Z7735,Z3503,Z3503⟩⟩,⟨⟨Z689,Z4962,Z689,Z689⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5609 u96 96) u109 109),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7038,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4100,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z987,(R (R (R Z5157 u84 84) u107 107) u109 109),Z987,Z987⟩,⟨(R (R Z1816 u103 103) u107 107),Z5998,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2864,(R Z7285 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z318 71),(R Z4306 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5335 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1976,Z6772,Z1976,Z1976⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7544 u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),Z4572,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1391,(R Z5479 u107 107),Z1391,Z1391⟩,⟨(R u112 Z2280 112),Z6892,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3547,Z7765,Z3547,Z3547⟩⟩,⟨⟨Z758,(R Z4993 u107 107),Z758,Z758⟩,⟨Z1614,(R Z5641 u96 96),Z1614,Z1614⟩,⟨Z2651,Z7060,Z2651,Z2651⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5203 u90 90),Z1049,Z1049⟩,⟨Z1835,Z6538,Z1835,Z1835⟩,⟨(R u57 Z2947 57),Z7337,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4383,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,(R Z5358 u90 90),Z1203,Z1203⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6800,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z3372,Z7590,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z565 12),Z4686,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1407,Z5521,Z1407,Z1407⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6934,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3595⟩,⟨⟨(R u65 Z854 65),Z5045,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R Z5672 u107 107) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R Z7080 u116 116),Z2674,Z2674⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,(R Z5098 u84 84),Z926,Z926⟩,⟨Z1749,Z5738,Z1749,Z1749⟩,⟨Z2764,(R Z7156 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4215,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5249 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1873,Z6722,Z1873,Z1873⟩,⟨(R u57 Z3032 57),Z7470,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4447 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5408 u90 90),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2164,Z6832,Z2164,Z2164⟩,⟨Z3449,(R Z7676 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z654,Z4925,Z654,Z654⟩,⟨Z1484,(R Z5592 u96 96),Z1484,Z1484⟩,⟨(R u121 Z2547 121),Z6997,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,(R Z5128 u84 84),Z975,Z975⟩,⟨Z1765,(R Z5809 u107 107),Z1765,Z1765⟩,⟨Z2825,Z7238,Z2825,Z2825⟩⟩,⟨⟨Z291,(R Z4271 u90 90),Z291,Z291⟩,⟨Z1126,Z5305,Z1126,Z1126⟩,⟨(R (R Z1945 u46 46) u54 54),Z6754,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z3120 u128 128),(R Z7520 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z491 u90 90),Z4500,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1372,(R Z5441 u96 96),Z1372,Z1372⟩,⟨Z2242,(R Z6867 u116 116),Z2242,Z2242⟩,⟨Z3512,Z7744,Z3512,Z3512⟩⟩,⟨⟨Z699,(R Z4970 u107 107),Z699,Z699⟩,⟨Z1556,(R Z5615 u96 96),Z1556,Z1556⟩,⟨(R Z2610 u116 116),Z7043,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R (R Z5167 u84 84) u109 109),Z992,Z992⟩,⟨Z1820,Z6030,Z1820,Z1820⟩,⟨(R u120 Z2908 120),Z7295,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4319 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R Z5342 u90 90) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),Z6783,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,(R Z7550 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z552 12),(R Z4604 u107 107),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1395,Z5495,Z1395,Z1395⟩,⟨Z2313,Z6896,Z2313,Z2313⟩,⟨Z3563,(R Z7801 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5000,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u64 Z1626 64),(R Z5654 u107 107),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2657,Z7064,Z2657,Z2657⟩,Z3782⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4167 u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1060,Z5218,Z1060,Z1060⟩,⟨Z1845,(R Z6562 u116 116),Z1845,Z1845⟩,⟨(R u121 Z2952 121),Z7379,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4403,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1212 120),(R Z5371 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u112 Z2074 112),Z6807,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3380,(R Z7595 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z572 12),Z4696,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u12 Z1411 12),Z5526,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6940,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3610⟩,⟨⟨Z875,(R (R Z5060 u84 84) u96 96),Z875,Z875⟩,⟨Z1706,(R Z5678 u107 107),Z1706,Z1706⟩,⟨Z2681,Z7098,Z2681,Z2681⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3890,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z5107 u84 84) u109 109),Z943,Z943⟩,⟨Z1753,(R (R Z5753 u107 107) u109 109),Z1753,Z1753⟩,⟨(R Z2770 u125 125),Z7192,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z265,Z4235,Z265,Z265⟩,⟨Z1107,Z5266,Z1107,Z1107⟩,⟨Z1893,Z6733,Z1893,Z1893⟩,⟨(R u121 Z3046 121),Z7490,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R Z4452 u96 96),Z440,Z440⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨Z2177,Z6841,Z2177,Z2177⟩,⟨Z3456,Z7705,Z3456,Z3456⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4939 u90 90) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1495 u125 125),(R Z5598 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2556,Z7011,Z2556,Z2556⟩,Z3677⟩⟩,⟨⟨⟨Z35,Z4075,Z35,Z35⟩,⟨Z979,(R Z5134 u84 84),Z979,Z979⟩,⟨Z1788,(R Z5826 u109 109),Z1788,Z1788⟩,⟨(R (R Z2850 u56 56) u63 63),Z7253,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z295,(R (R Z4283 u90 90) u109 109),Z295,Z295⟩,⟨(R u7 Z1132 7),(R (R Z5318 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1956,Z6758,Z1956,Z1956⟩,⟨(R u126 Z3207 126),Z7525,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z500 12),Z4531,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1377,Z5450,Z1377,Z1377⟩,⟨Z2250,Z6884,Z2250,Z2250⟩,⟨Z3525,(R Z7752 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z703,(R Z4981 u96 96),Z703,Z703⟩,⟨(R Z1578 u63 63),(R (R Z5621 u96 96) u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2619,Z7048,Z2619,Z2619⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4127 u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z5181 u84 84),Z1025,Z1025⟩,⟨Z1824,Z6130,Z1824,Z1824⟩,⟨(R (R u120 Z2928 120) u128 128),Z7301,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4354,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z5347 u90 90) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u48 48),Z6789,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3328,Z7567,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z556 12),(R Z4631 u109 109),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1399,Z5504,Z1399,Z1399⟩,⟨(R (R Z2320 u46 46) u61 61),Z6907,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,(R Z7813 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),Z5019,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5659,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),Z7071,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4176 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1073,(R Z5226 u107 107),Z1073,Z1073⟩,⟨Z1851,(R Z6622 u116 116),Z1851,Z1851⟩,⟨(R u121 Z2957 121),Z7413,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4415,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R Z5378 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),Z6812,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3386,Z7605,Z3386,Z3386⟩⟩,⟨⟨Z615,Z4713,Z615,Z615⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z5532,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u112 Z2498 112),Z6949,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3619⟩,⟨⟨Z884,(R Z5071 u84 84),Z884,Z884⟩,⟨Z1724,(R Z5685 u109 109),Z1724,Z1724⟩,⟨(R Z2689 u56 56),Z7130,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4051 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z5117 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1757,Z5774,Z1757,Z1757⟩,⟨(R u126 Z2806 126),Z7198,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z269,Z4248,Z269,Z269⟩,⟨Z1115,(R Z5280 u107 107),Z1115,Z1115⟩,⟨(R (R Z1921 u103 103) u109 109),Z6741,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R u121 Z3059 121),Z7501,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4463 u96 96),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1359,(R Z5431 u96 96),Z1359,Z1359⟩,⟨Z2187,(R Z6846 u116 116),Z2187,Z2187⟩,⟨Z3495,Z7713,Z3495,Z3495⟩⟩,⟨⟨Z679,(R Z4946 u90 90),Z679,Z679⟩,⟨(R Z1499 u125 125),(R Z5603 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7020 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,(R Z5146 u84 84),Z983,Z983⟩,⟨Z1794,Z5855,Z1794,Z1794⟩,⟨(R u120 Z2855 120),Z7273,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4296 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5325 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1972,Z6763,Z1972,Z1972⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7530,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4545,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1387,Z5469,Z1387,Z1387⟩,⟨(R u12 Z2257 12),Z6888,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3533,Z7758,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z713 7),(R Z4986 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1597 127),(R (R Z5628 u96 96) u109 109),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2629,Z7054,Z2629,Z2629⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4138 u84 84) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5196 u90 90),Z1038,Z1038⟩,⟨Z1828,Z6310,Z1828,Z1828⟩,⟨(R u57 Z2940 57),Z7314,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4371 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,(R Z5353 u90 90),Z1177,Z1177⟩,⟨(R (R Z2056 u48 48) u56 56),Z6795,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3351,Z7581,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z561 12),(R Z4644 u109 109),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1403,(R (R Z5512 u96 96) u107 107),Z1403,Z1403⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6926,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3575,(R Z7844 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),(R Z5027 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5666,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z7075,Z2665,Z2665⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4191 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1077,(R Z5236 u96 96),Z1077,Z1077⟩,⟨Z1859,Z6713,Z1859,Z1859⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7442 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z387,(R Z4424 u96 96),Z387,Z387⟩,⟨(R u57 Z1248 57),(R (R Z5386 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z6817,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3427,Z7634,Z3427,Z3427⟩⟩,⟨⟨Z625,(R (R Z4905 u84 84) u90 90),Z625,Z625⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5564 u109 109),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u57 Z2512 57),Z6965,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3635⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5076 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1735,Z5698,Z1735,Z1735⟩,⟨Z2735,(R Z7135 u116 116),Z2735,Z2735⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1743,(R Z5720 u107 107),Z1743,Z1743⟩,⟨Z2749,Z7152,Z2749,Z2749⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4204 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5242 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1869 u116 116),Z6718,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z3020 57),Z7463,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4436 u96 96) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5395 u90 90) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6823,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3443,(R Z7650 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4919 u84 84),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5588 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6992,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4060 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z972,(R (R Z5123 u84 84) u96 96),Z972,Z972⟩,⟨Z1762,(R (R Z5794 u107 107) u109 109),Z1762,Z1762⟩,⟨(R u126 Z2815 126),Z7218,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z288,(R (R Z4264 u90 90) u96 96),Z288,Z288⟩,⟨Z1123,(R Z5290 u109 109),Z1123,Z1123⟩,⟨Z1928,Z6751,Z1928,Z1928⟩,⟨Z3107,Z7513,Z3107,Z3107⟩⟩,⟨⟨(R Z488 u76 76),(R Z4484 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1366,(R Z5437 u96 96),Z1366,Z1366⟩,⟨(R Z2212 u47 47),(R Z6861 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3505,Z7740,Z3505,Z3505⟩⟩,⟨⟨Z690,Z4964,Z690,Z690⟩,⟨Z1553,(R Z5611 u96 96),Z1553,Z1553⟩,⟨Z2596,Z7040,Z2596,Z2596⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4103,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R (R Z5160 u84 84) u107 107),Z988,Z988⟩,⟨(R (R Z1817 u103 103) u107 107),Z6002,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u127 Z2866 127),(R Z7288 u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4307 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5338 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z6779,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7546,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z549 12),Z4582,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1392,(R Z5482 u109 109),Z1392,Z1392⟩,⟨Z2282,Z6893,Z2282,Z2282⟩,⟨Z3548,(R Z7768 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u12 Z770 12),Z4996,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u64 Z1615 64),(R Z5645 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2652,Z7061,Z2652,Z2652⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R Z5206 u90 90),Z1053,Z1053⟩,⟨Z1836,Z6542,Z1836,Z1836⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7347,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4384,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u56 56),(R Z5359 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u112 Z2071 112),Z6801,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3373,Z7591,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z566 12),Z4687,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1408 12),Z5522,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6935,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3596⟩,⟨⟨(R u65 Z856 65),Z5049,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5674 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2675,Z7085,Z2675,Z2675⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R Z5100 u84 84),Z938,Z938⟩,⟨Z1750,Z5741,Z1750,Z1750⟩,⟨(R Z2766 u125 125),Z7158,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4219 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5250 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1876,Z6724,Z1876,Z1876⟩,⟨(R u57 Z3033 57),(R Z7472 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4448 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u58 58),(R Z5410 u90 90),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2166,Z6833,Z2166,Z2166⟩,⟨Z3451,Z7691,Z3451,Z3451⟩⟩,⟨⟨Z657,Z4926,Z657,Z657⟩,⟨Z1485,(R Z5593 u96 96),Z1485,Z1485⟩,⟨(R u121 Z2548 121),(R Z6999 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4071 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R (R Z5130 u84 84) u109 109),Z976,Z976⟩,⟨Z1767,(R Z5812 u107 107),Z1767,Z1767⟩,⟨(R (R Z2847 u56 56) u63 63),Z7250,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z292,(R Z4274 u90 90),Z292,Z292⟩,⟨Z1127,Z5308,Z1127,Z1127⟩,⟨(R (R Z1948 u46 46) u54 54),Z6755,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z3204 126),Z7522,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4506,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1373,Z5444,Z1373,Z1373⟩,⟨Z2244,Z6874,Z2244,Z2244⟩,⟨Z3515,(R Z7746 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z700,Z4977,Z700,Z700⟩,⟨Z1559,(R (R (R Z5617 u96 96) u107 107) u109 109),Z1559,Z1559⟩,⟨Z2611,Z7044,Z2611,Z2611⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z994,(R (R Z5168 u84 84) u109 109),Z994,Z994⟩,⟨Z1821,Z6046,Z1821,Z1821⟩,⟨(R u120 Z2914 120),Z7296,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4320 u96 96),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u71 Z1165 71),(R (R (R Z5343 u90 90) u96 96) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),Z6785,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,Z7553,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z553 12),(R Z4614 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1396,Z5497,Z1396,Z1396⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6897,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3564,Z7802,Z3564,Z3564⟩⟩,⟨⟨Z811,Z5010,Z811,Z811⟩,⟨(R Z1627 u30 30),(R Z5655 u109 109),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2658,Z7068,Z2658,Z2658⟩,Z3783⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4168 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1067,Z5220,Z1067,Z1067⟩,⟨Z1846,Z6602,Z1846,Z1846⟩,⟨(R u121 Z2953 121),Z7398,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4404,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1224 120),(R (R Z5373 u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2075 120),Z6808,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3382,Z7596,Z3382,Z3382⟩⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨Z1412,Z5527,Z1412,Z1412⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6941,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3611⟩,⟨⟨Z877,(R (R Z5065 u84 84) u109 109),Z877,Z877⟩,⟨Z1712,(R Z5681 u109 109),Z1712,Z1712⟩,⟨Z2682,Z7101,Z2682,Z2682⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3955,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R Z5111 u84 84),Z958,Z958⟩,⟨Z1754,(R Z5759 u107 107),Z1754,Z1754⟩,⟨(R Z2771 u125 125),Z7194,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z266,Z4239,Z266,Z266⟩,⟨Z1110,Z5271,Z1110,Z1110⟩,⟨Z1894,Z6735,Z1894,Z1894⟩,⟨(R u121 Z3048 121),Z7491,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z446,(R Z4455 u96 96),Z446,Z446⟩,⟨Z1346,Z5426,Z1346,Z1346⟩,⟨Z2180,Z6842,Z2180,Z2180⟩,⟨Z3458,Z7707,Z3458,Z3458⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4940 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1496 u125 125),(R (R Z5599 u96 96) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2560,(R Z7014 u116 116),Z2560,Z2560⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4076,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R Z5136 u84 84),Z980,Z980⟩,⟨Z1789,(R Z5828 u109 109),Z1789,Z1789⟩,⟨(R Z2851 u63 63),Z7256,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z296,(R Z4291 u90 90),Z296,Z296⟩,⟨(R u7 Z1135 7),(R (R Z5319 u90 90) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z6759,Z1963,Z1963⟩,⟨(R u126 Z3208 126),Z7526,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4532,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1378,Z5452,Z1378,Z1378⟩,⟨(R u12 Z2251 12),Z6885,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3527,Z7753,Z3527,Z3527⟩⟩,⟨⟨Z704,(R (R Z4982 u96 96) u107 107),Z704,Z704⟩,⟨(R Z1579 u63 63),(R (R Z5623 u96 96) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2620,Z7049,Z2620,Z2620⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4128 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,(R Z5185 u84 84),Z1028,Z1028⟩,⟨Z1825,Z6134,Z1825,Z1825⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7302,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4356,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R Z5348 u90 90) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),(R Z6791 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3333,Z7568,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z557 12),(R Z4635 u109 109),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u12 Z1400 12),(R Z5509 u96 96),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6920,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3570,Z7823,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5021 u107 107) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z5661,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2662 u116 116),Z7072,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3795⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4182 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1074,Z5229,Z1074,Z1074⟩,⟨Z1853,Z6634,Z1853,Z1853⟩,⟨(R u121 Z2961 121),Z7417,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4416,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),(R Z5380 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z6813,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,Z7612,Z3388,Z3388⟩⟩,⟨⟨Z618,Z4714,Z618,Z618⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5540,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R u112 Z2506 112) u128 128),Z6953,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3620⟩,⟨⟨Z887,(R (R Z5073 u84 84) u90 90),Z887,Z887⟩,⟨Z1726,Z5693,Z1726,Z1726⟩,⟨Z2690,Z7131,Z2690,Z2690⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4052 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5118 u84 84) u96 96) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨(R u126 Z2807 126),(R Z7200 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z270,(R Z4254 u90 90),Z270,Z270⟩,⟨Z1116,(R Z5283 u107 107),Z1116,Z1116⟩,⟨(R Z1922 u109 109),Z6743,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z3071,Z7502,Z3071,Z3071⟩⟩,⟨⟨Z459,(R Z4464 u96 96),Z459,Z459⟩,⟨Z1362,(R Z5432 u96 96),Z1362,Z1362⟩,⟨Z2188,Z6849,Z2188,Z2188⟩,⟨Z3498,(R Z7716 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z680,(R Z4948 u90 90),Z680,Z680⟩,⟨(R u126 Z1535 126),(R Z5604 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7025 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4087 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,(R (R Z5149 u84 84) u109 109),Z984,Z984⟩,⟨(R (R Z1813 u103 103) u107 107),Z5858,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7274,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4298 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5327 u90 90) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1973,Z6764,Z1973,Z1973⟩,⟨(R u127 Z3255 127),Z7539,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4547,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1388,Z5471,Z1388,Z1388⟩,⟨(R u12 Z2258 12),Z6889,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3534,Z7759,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),(R Z4987 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5630 u96 96) u109 109),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2632,Z7055,Z2632,Z2632⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4139 u84 84) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R Z5198 u90 90),Z1041,Z1041⟩,⟨Z1830,Z6362,Z1830,Z1830⟩,⟨(R u57 Z2941 57),Z7322,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4372 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z5354 u90 90) u107 107),Z1182,Z1182⟩,⟨(R u112 Z2067 112),Z6796,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3352,(R Z7586 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z562 12),Z4675,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u12 Z1404 12),(R (R Z5513 u96 96) u109 109),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u126 Z2391 126),Z6927,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3589⟩,⟨⟨(R u65 Z849 65),(R Z5030 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5667,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z7076,Z2668,Z2668⟩,Z3803⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4192 u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1079,(R Z5237 u96 96),Z1079,Z1079⟩,⟨Z1862,Z6714,Z1862,Z1862⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7447,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4427 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5388 u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6818,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3428,Z7636,Z3428,Z3428⟩⟩,⟨⟨Z631,(R (R Z4908 u84 84) u96 96),Z631,Z631⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z5575,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2515 57),Z6971,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3642⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1736,Z5700,Z1736,Z1736⟩,⟨(R (R Z2740 u54 54) u61 61),Z7146,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z5089 u84 84) u96 96),Z917,Z917⟩,⟨Z1744,(R Z5723 u107 107),Z1744,Z1744⟩,⟨Z2758,Z7153,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4206,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1099 u54 54),(R Z5243 u96 96),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1870 u116 116),Z6719,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z3021 57),Z7464,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4439 u96 96) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u90 90),(R Z5404 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6829,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3445,Z7661,Z3445,Z3445⟩⟩,⟨⟨Z652,(R Z4921 u90 90),Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5589 u96 96) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6994,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R (R Z5125 u84 84) u96 96),Z973,Z973⟩,⟨Z1763,(R Z5802 u107 107),Z1763,Z1763⟩,⟨(R u126 Z2816 126),Z7223,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z289,(R Z4266 u90 90),Z289,Z289⟩,⟨Z1124,Z5298,Z1124,Z1124⟩,⟨Z1931,Z6752,Z1931,Z1931⟩,⟨(R (R Z3118 u116 116) u128 128),Z7515,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4492,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1368,(R Z5438 u96 96),Z1368,Z1368⟩,⟨Z2213,Z6864,Z2213,Z2213⟩,⟨Z3506,Z7742,Z3506,Z3506⟩⟩,⟨⟨Z692,(R Z4966 u96 96),Z692,Z692⟩,⟨Z1554,(R Z5612 u96 96),Z1554,Z1554⟩,⟨(R Z2607 u116 116),Z7041,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4104,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R (R Z5163 u84 84) u107 107),Z989,Z989⟩,⟨Z1818,Z6010,Z1818,Z1818⟩,⟨(R u127 Z2869 127),Z7293,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4308 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5340 u90 90) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z6780,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64),Z7547,(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64),(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4583,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1393,(R Z5484 u109 109),Z1393,Z1393⟩,⟨(R u112 Z2285 112),Z6894,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3550,Z7797,Z3550,Z3550⟩⟩,⟨⟨(R Z782 u48 48),Z4997,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u64 Z1616 64),(R Z5648 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2655,Z7062,Z2655,Z2655⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4152 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R Z5209 u96 96),Z1056,Z1056⟩,⟨Z1837,Z6550,Z1837,Z1837⟩,⟨(R u121 Z2949 121),Z7356,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4387 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1206 u56 56),(R Z5361 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2072 120),(R Z6804 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3375,Z7592,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z569 12),Z4688,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1409,(R Z5523 u107 107),Z1409,Z1409⟩,⟨(R u112 (R u111 Z2484 111) 112),Z6938,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3608⟩,⟨⟨Z859,Z5052,Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5675 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2676,Z7095,Z2676,Z2676⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R (R Z5102 u84 84) u96 96),Z940,Z940⟩,⟨Z1751,Z5745,Z1751,Z1751⟩,⟨(R Z2767 u125 125),(R Z7165 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4223 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z5252,Z1103,Z1103⟩,⟨Z1879,Z6731,Z1879,Z1879⟩,⟨(R u57 Z3034 57),(R Z7481 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4450 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5413 u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2171,(R Z6837 u116 116),Z2171,Z2171⟩,⟨Z3452,(R Z7695 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z663,Z4927,Z663,Z663⟩,⟨Z1487,(R Z5594 u96 96),Z1487,Z1487⟩,⟨(R u121 Z2550 121),Z7000,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4072 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,(R Z5132 u84 84),Z977,Z977⟩,⟨Z1773,(R Z5823 u109 109),Z1773,Z1773⟩,⟨(R Z2848 u56 56),Z7251,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z293,(R Z4275 u90 90),Z293,Z293⟩,⟨Z1128,(R (R Z5314 u90 90) u96 96),Z1128,Z1128⟩,⟨(R (R Z1949 u46 46) u54 54),Z6756,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3205 126),Z7523,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z497 12),Z4507,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1375,(R Z5445 u107 107),Z1375,Z1375⟩,⟨Z2245,(R Z6876 u116 116),Z2245,Z2245⟩,⟨Z3519,Z7748,Z3519,Z3519⟩⟩,⟨⟨Z701,(R Z4979 u96 96),Z701,Z701⟩,⟨Z1574,(R (R Z5619 u96 96) u107 107),Z1574,Z1574⟩,⟨(R Z2612 u116 116),Z7045,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4123 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z996,(R (R Z5170 u84 84) u109 109),Z996,Z996⟩,⟨Z1822,Z6054,Z1822,Z1822⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7299,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z334,(R Z4339 u109 109),Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R (R Z5344 u90 90) u96 96) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z6786,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,(R Z7559 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u12 Z554 12),(R Z4615 u107 107),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u12 Z1397 12),Z5499,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6899 u116 116),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3566,Z7808,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R Z5013 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5657,Z1659,Z1659⟩,⟨Z2659,Z7069,Z2659,Z2659⟩,Z3784⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4170 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1070,(R Z5222 u96 96),Z1070,Z1070⟩,⟨Z1848,Z6610,Z1848,Z1848⟩,⟨(R u121 Z2955 121),Z7401,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4408,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5374 u90 90) u109 109),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6809,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3384,Z7598,Z3384,Z3384⟩⟩,⟨⟨Z602,Z4703,Z602,Z602⟩,⟨(R u12 Z1413 12),Z5528,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u112 Z2491 112),Z6942,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3613⟩,⟨⟨Z879,(R Z5067 u84 84),Z879,Z879⟩,⟨Z1715,(R Z5682 u109 109),Z1715,Z1715⟩,⟨Z2686,Z7112,Z2686,Z2686⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R (R Z5115 u84 84) u96 96),Z961,Z961⟩,⟨Z1755,(R Z5762 u109 109),Z1755,Z1755⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7195,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z267,Z4246,Z267,Z267⟩,⟨Z1113,Z5275,Z1113,Z1113⟩,⟨Z1903,Z6738,Z1903,Z1903⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7494,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4456 u96 96),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1352,Z5427,Z1352,Z1352⟩,⟨Z2183,Z6843,Z2183,Z2183⟩,⟨Z3472,(R Z7710 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4943 u90 90) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),(R (R Z5600 u96 96) u109 109),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2563,Z7017,Z2563,Z2563⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z981,(R Z5138 u84 84),Z981,Z981⟩,⟨Z1790,(R Z5830 u109 109),Z1790,Z1790⟩,⟨(R u120 Z2852 120),Z7265,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z297,(R Z4292 u90 90),Z297,Z297⟩,⟨(R u7 Z1137 7),(R Z5321 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1969,Z6760,Z1969,Z1969⟩,⟨(R u126 Z3209 126),Z7527,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z512,Z4535,Z512,Z512⟩,⟨Z1379,Z5460,Z1379,Z1379⟩,⟨(R u12 Z2252 12),Z6886,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3530,Z7755,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4983 u96 96) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1592 127),(R (R Z5626 u96 96) u109 109),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2623,(R Z7051 u116 116),Z2623,Z2623⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4131 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,(R Z5188 u84 84),Z1030,Z1030⟩,⟨Z1826,Z6138,Z1826,Z1826⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7303,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4362,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R (R Z5350 u90 90) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6793,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3337,Z7569,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z558 12),(R Z4642 u109 109),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1401,(R Z5510 u96 96),Z1401,Z1401⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6924,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3572,(R Z7825 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),(R Z5023 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),(R Z5663 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2663 u116 116),Z7073,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3799⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4183 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1075,Z5230,Z1075,Z1075⟩,⟨Z1855,(R Z6646 u116 116),Z1855,Z1855⟩,⟨(R u121 Z2962 121),(R Z7421 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4422 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),Z6814,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3390,(R Z7616 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z620,Z4715,Z620,Z620⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5557 u107 107),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2507,Z6961,Z2507,Z2507⟩,Z3632⟩,⟨⟨Z897,(R (R Z5074 u84 84) u90 90),Z897,Z897⟩,⟨Z1729,Z5694,Z1729,Z1729⟩,⟨(R Z2691 u56 56),Z7132,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5119 u84 84) u96 96) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1759,Z5781,Z1759,Z1759⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7204,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z271,(R Z4260 u90 90),Z271,Z271⟩,⟨Z1118,(R Z5286 u109 109),Z1118,Z1118⟩,⟨(R (R Z1923 u103 103) u109 109),Z6744,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u64 Z3088 64),Z7506,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z473,Z4472,Z473,Z473⟩,⟨Z1363,(R Z5433 u96 96),Z1363,Z1363⟩,⟨Z2191,Z6850,Z2191,Z2191⟩,⟨Z3500,(R Z7725 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z683,(R Z4950 u90 90),Z683,Z683⟩,⟨(R u126 Z1536 126),(R Z5606 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2584 u58 58),(R Z7029 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4091 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,(R Z5151 u84 84),Z985,Z985⟩,⟨(R Z1814 u103 103),Z5864,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7276 u116 116),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4299 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5328 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1974,Z6766,Z1974,Z1974⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7540,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4548,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1389,(R Z5476 u107 107),Z1389,Z1389⟩,⟨(R u12 Z2262 12),Z6890,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3545,(R Z7761 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R Z4989 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1611,(R Z5638 u96 96),Z1611,Z1611⟩,⟨Z2635,Z7056,Z2635,Z2635⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4140 u84 84) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5199 u90 90) u107 107),Z1044,Z1044⟩,⟨Z1831,Z6410,Z1831,Z1831⟩,⟨(R u57 Z2945 57),Z7323,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4375,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R (R Z5355 u90 90) u109 109),Z1193,Z1193⟩,⟨(R u120 Z2068 120),Z6798,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3353,Z7588,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z563 12),Z4676,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1405,(R Z5515 u96 96),Z1405,Z1405⟩,⟨(R u126 Z2393 126),Z6928,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3591⟩,⟨⟨(R u65 Z851 65),(R Z5031 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z5668,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,Z7077,Z2669,Z2669⟩,Z3805⟩⟩,⟨⟨⟨Z194,Z4199,Z194,Z194⟩,⟨Z1082,(R (R Z5238 u96 96) u107 107),Z1082,Z1082⟩,⟨(R Z1865 u116 116),Z6715,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7449,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4428 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5391 u90 90) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z6819,Z2136,Z2136⟩,⟨Z3433,Z7637,Z3433,Z3433⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4909 u84 84),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1447,Z5579,Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z6976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1738,Z5703,Z1738,Z1738⟩,⟨(R (R Z2741 u54 54) u61 61),Z7147,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28683 ok28683)
