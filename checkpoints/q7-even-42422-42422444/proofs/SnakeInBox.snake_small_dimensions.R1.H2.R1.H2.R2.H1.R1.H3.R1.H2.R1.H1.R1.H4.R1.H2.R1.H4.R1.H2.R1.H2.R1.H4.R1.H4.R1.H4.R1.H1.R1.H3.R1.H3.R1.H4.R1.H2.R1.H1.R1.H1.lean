import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s39372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 8560145016600784257046) (lf 57349)) (node (lf 55528088969251) (lf 963864884028997672) (lf 55528088969251) (lf 55528088969251)) (node (lf 125908377182341) (lf 1008926171754922074) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041039229124) (lf 1103503966308384816) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1138699) (lf 3309935) (lf 8781532974780047196196) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 128651317035048) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980237) (lf 1103492968507588616) (lf 13758980237) (lf 13758980237)) (node (lf 15906676941) (lf 6493920521460625080328) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 837768496066019380) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 1026919679543509044) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1130494776001740822) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 8560199052099731406856) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008792731) (lf 9060728944) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548475) (lf 9150611983537613340730) (lf 1548475) (lf 1548475)) (node (lf 14832853205) (lf 1130504672546062372) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 7453367388276404027404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335429) (lf 3342661) (lf 6789140494130157486106) (lf 1335429)) (node (lf 1026919682161262724) (lf 963870381587218472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630405) (lf 1053965465624068192) (lf 1630405) (lf 1630405)) (node (lf 131407277777095) (lf 1130511271360757822) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293082253) (lf 3441023) (lf 8191183122324250886182) (lf 95118293082253)) (node (lf 846773498580074636) (lf 8043744281021662281772) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1827023) (lf 137998104789004) (lf 1827023) (lf 1827023)) (node (lf 69826438291535) (lf 6789095448238279049224) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12147990677) (lf 100064887291958) (lf 12147990677) (lf 12147990677)) (node (lf 93696104703966975552176150) (lf 9150503894947532996662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 1130534358420930582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521933528) (lf 7969660049559096819724) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86322065875085) (lf 7895981168451274506268) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251522628260181950494) (lf 1008918475173527628) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424664121374) (lf 1103478676869480486) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227927) (lf 8781343814799604269076) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 7305766421785276301338) (lf 2483101701)) (node (lf 126456052375686) (lf 112158642372648) (lf 126456052375686) (lf 126456052375686)) (node (lf 1044953874094915720) (lf 9150639029324633423974) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9076870067985174806694) (lf 1103512763743715396) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 94560953106443) (lf 8781650069469870669862) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1116987274044571692) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1103509461450686476) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 8560027915313891016712) (lf 679987) (lf 679987))) (node (node (lf 12282224791) (lf 1053959969877868630) (lf 12282224791) (lf 12282224791)) (node (lf 135801968320663) (lf 1008906379606097974) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 1130531060154433562) (lf 136904298930391) (lf 136904298930391)) (node (lf 1810621) (lf 738667307118886924) (lf 1810621) (lf 1810621))) (node (node (lf 6375612447) (lf 8633913981795782049820) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1008922873220038740) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1130531060959739942) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 8781695095570539806740) (lf 3195173) (lf 3195173)))) (node (node (node (lf 73735) (lf 3391845) (lf 1044931877552914464) (lf 73735)) (node (lf 57728185999397) (lf 1117012562409111592) (lf 57728185999397) (lf 57728185999397)) (node (lf 129207314784459) (lf 134699301470216) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712016101) (lf 1130534361910591562) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288473609) (lf 136348770959400) (lf 8560181064089500958776) (lf 3288473609)) (node (lf 12148170915) (lf 954862084565925940) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 1103489670777962516) (lf 48933972369429) (lf 48933972369429)) (node (lf 1728691) (lf 7010591485112017682440) (lf 1728691) (lf 1728691))) (node (node (lf 101165137297544) (lf 1117015862219309152) (lf 101165137297544) (lf 101165137297544)) (node (lf 16711622839) (lf 8486421110491804434490) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 134703462531104) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 8191102043237306908684) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164884652048) (lf 1008892085954936860) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953940565911115702338) (lf 8634085150467459645526) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15772475619) (lf 134705073340458) (lf 15772475619) (lf 15772475619)) (node (lf 3375405) (lf 7969741119849947774998) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548869) (lf 3359035) (lf 8560199059796312801302) (lf 548869)) (node (lf 55528894341157) (lf 1035922479140667432) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 1035947769519194202) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041038983332) (lf 1130534360165761072) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 614411) (lf 3424627) (lf 8781695104366632828964) (lf 614411)) (node (lf 24741897609229) (lf 8264952087519248678956) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738445) (lf 1103503963624030216) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 1116991672963498036) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1053941276368257076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 1130500273559961622) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 5534689831825006821388) (lf 16577781975) (lf 16577781975))) (node (node (lf 6862900449933387776138) (lf 136348502573176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548469) (lf 1035930177333149754) (lf 1548469) (lf 1548469)) (node (lf 15101305037) (lf 1103490771363348516) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 8560199054298754662412) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3260743) (lf 7305658335394219212826) (lf 1335431)) (node (lf 30239321546787) (lf 100063074762792) (lf 30239321546787) (lf 30239321546787)) (node (lf 1908935) (lf 123153758945376) (lf 1908935) (lf 1908935)) (node (lf 131407143526599) (lf 1103500668712976446) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6346382602072256233604) (lf 774704907143184412) (lf 7453340380972290916390) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 981879285223211052) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714443) (lf 134699569987596) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994831) (lf 7453178234893030866952) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14295670933) (lf 1053944576715079738) (lf 14295670933) (lf 14295670933)) (node (lf 101717107957911) (lf 8043744286519220420662) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 1130493676758532122) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121530463204868280) (lf 5682272791614206427148) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 103914386137229) (lf 9150359765465805717532) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309471) (lf 9150621000632472748108) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195727) (lf 1130507971215212582) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 828743699054985236) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3227993) (lf 7969903251635556663322) (lf 4630618117)) (node (lf 22542605918217) (lf 1035944469373550632) (lf 22542605918217) (lf 22542605918217)) (node (lf 50032947060803) (lf 1117021358502314090) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731273498665) (lf 1103500669249847366) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695889) (lf 100064886702120) (lf 909828284765110314) (lf 1695889)) (node (lf 62125695639569) (lf 819754095744565300) (lf 62125695639569) (lf 62125695639569)) (node (lf 6107586579) (lf 1130485979774369812) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 7010510420318724866056) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 117656804900950) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 9150611981338590085174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885015) (lf 134701314785312) (lf 16711885015) (lf 16711885015)) (node (lf 8523735103) (lf 855760899175350284) (lf 8523735103) (lf 8523735103))) (node (node (lf 4228112407) (lf 918820094346887196) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1035944470044786772) (lf 14161584323) (lf 14161584323)) (node (lf 15101321433) (lf 138000520839210) (lf 15101321433) (lf 15101321433)) (node (lf 3227943) (lf 7010456384819777716246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122439) (lf 3359079) (lf 6494001601647080685604) (lf 1122439)) (node (lf 57727649128457) (lf 1053965465221333032) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 1103473177297993736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098570) (lf 1130534362850115672) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187981) (lf 819749699509993516) (lf 8560262128882793775160) (lf 1187981)) (node (lf 12282388627) (lf 8634040095779488186420) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 1103500665894404116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007253) (lf 8560117987306438590472) (lf 2007253) (lf 2007253))) (node (node (lf 118759605059720) (lf 1117018061242564708) (lf 118759605059720) (lf 118759605059720)) (node (lf 2039993) (lf 954865383100809274) (lf 2039993) (lf 2039993)) (node (lf 1558295504352788506) (lf 134704670638112) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 972854491231895564) (lf 3260675) (lf 3260675))) (node (node (lf 1297089471455658000) (lf 1026906485403975708) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 13758931139) (lf 1026938370301657174) (lf 13758931139) (lf 13758931139)) (node (lf 15772442787) (lf 134706147213354) (lf 15772442787) (lf 15772442787)) (node (lf 3506477) (lf 891795194289405974) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548875) (lf 3244351) (lf 738675003700281370) (lf 548875)) (node (lf 125906229436579) (lf 94566456066088) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893165251) (lf 119855224062042) (lf 13893165251) (lf 13893165251)) (node (lf 61029942616103) (lf 1130514569493037112) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 3375481) (lf 1071947978161602598) (lf 1155085)) (node (lf 1351104630041640972) (lf 810742499382820908) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1103512759717183496) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929839) (lf 7231799291609604079624) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801122309) (lf 918834388870463542) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424645268) (lf 98964503134260) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 1103489670912180246) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 6124985642184786214924) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 810733698323644444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685058205) (lf 1116994970223247418) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1103500666968145956) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 8781695091172493295628) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3195211) (lf 855768595756826650) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1008908577555300392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1908933) (lf 1035953267077333092) (lf 1908933) (lf 1908933)) (node (lf 135805726941351) (lf 1130534361105285182) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046286980775231620) (lf 1035913685531148316) (lf 8781505954281794551846) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 9150611975841031946284) (lf 4228259887) (lf 4228259887)) (node (lf 1695949) (lf 1130504670935449612) (lf 1695949) (lf 1695949)) (node (lf 16040902862) (lf 792708304429383688) (lf 16040902862) (lf 16040902862))) (node (node (lf 1237015) (lf 112159515082828) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 9150548930943806783542) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248486510676) (lf 1130504671874973722) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056429) (lf 6051225687487578062860) (lf 2056429) (lf 2056429))) (node (node (lf 990895282651873428) (lf 810733702350274588) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819308721) (lf 8412679184486756958292) (lf 12819308721) (lf 12819308721)) (node (lf 122610245099727) (lf 1130512369261789222) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440925) (lf 1071938082556870676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 882795691481792544) (lf 10000343173)) (node (lf 57727649128487) (lf 1008923970718318632) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979607107) (lf 1103458883646619656) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642341) (lf 1130531063107223622) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 123154631229480) (lf 8560145030894435418160) (lf 1695879)) (node (lf 11216124826914795094032) (lf 837768494254080052) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295916691) (lf 1130493676355878932) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 8560036922513145774088) (lf 2023651) (lf 2023651))) (node (node (lf 14563860629) (lf 1035947770391609434) (lf 14563860629) (lf 14563860629)) (node (lf 31339772813353) (lf 1035927978309894198) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885013) (lf 134701985955872) (lf 16711885013) (lf 16711885013)) (node (lf 1040505) (lf 6493992581253686394892) (lf 1040505) (lf 1040505))) (node (node (lf 12819095707) (lf 9150539909450900865052) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1117009263874408532) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 134703328297002) (lf 6913040483) (lf 6913040483)) (node (lf 3408169) (lf 8559982887014198624278) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1122313) (lf 3309929) (lf 1044925280483098660) (lf 1122313)) (node (lf 32438747504683) (lf 1035953265466703912) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 1130500272620437512) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498250) (lf 1103512766159634536) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1204243) (lf 981879286095626284) (lf 8781650082664010203198) (lf 1204243)) (node (lf 1482805) (lf 8634058110177997701172) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 1103512760522489876) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 7305793433487435923464) (lf 8121147495) (lf 8121147495))) (node (node (lf 50029725442067) (lf 126452293746699) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414164371814629402) (lf 963872583295090746) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245001371) (lf 138004682096672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 7010591487311040937996) (lf 3416479) (lf 3416479))) (node (node (lf 2886000675) (lf 1035913684658733084) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 9150639020528540401750) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339076) (lf 1103489672657010736) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260721) (lf 8191147084731138834454) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 855768595756744730) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1035926877187244072) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503843527) (lf 1026943868799320160) (lf 15503843527) (lf 15503843527)) (node (lf 108203214755541699262988326) (lf 1103509464403476536) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 42334217805837) (lf 3187075) (lf 7231952430489609371686) (lf 42334217805837)) (node (lf 130304007577765) (lf 9150503889449974857772) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 1130485979237498892) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 8559964864919107715080) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12147925139) (lf 1008906381418037302) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 8633913996089433210934) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 1103500666028621846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 7010429357724455305228) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944730714125) (lf 85769423487004) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 954875279644983372) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 1103512761596231716) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 6789095454835348815892) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7010591495007622332442) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1116994970222805032) (lf 127005875298467) (lf 127005875298467)) (node (lf 1908953) (lf 1117018059967430756) (lf 1908953) (lf 1908953)) (node (lf 9076870068535266394278) (lf 1103503967650562116) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253963) (lf 1116978478555529244) (lf 8781559997477323096102) (lf 253963)) (node (lf 7449468971) (lf 9150638997438796218412) (lf 7449468971) (lf 7449468971)) (node (lf 1679505) (lf 1103492968776024076) (lf 1679505) (lf 1679505)) (node (lf 974931) (lf 738665108498317320) (lf 974931) (lf 974931))) (node (node (lf 10256777044239291965446) (lf 1117009265149542484) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 981884781841825846) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384981) (lf 1130514567479771162) (lf 14564384981) (lf 14564384981)) (node (lf 2007261) (lf 7010456379322219577356) (lf 2007261) (lf 2007261))) (node (node (lf 1302559) (lf 8633895967397272535068) (lf 1302559) (lf 1302559)) (node (lf 12752191664) (lf 9150566961834990714964) (lf 12752191664) (lf 12752191664)) (node (lf 1008928926708908190) (lf 1130522264866586662) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 8560081965106489327636) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3277151) (lf 1044926379994693664) (lf 13221601413)) (node (lf 31339370061861) (lf 117656200593448) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291233317385788735498) (lf 1103464381204840456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196222757368004648) (lf 1130525565817438282) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1140957193) (lf 128652189450280) (lf 8560145035292481929272) (lf 1140957193)) (node (lf 3959857203) (lf 9150503893848021368884) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 137998641741844) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 7305703361494888349704) (lf 2056403) (lf 2056403))) (node (node (lf 12416360585) (lf 119855828156506) (lf 12416360585) (lf 12416360585)) (node (lf 12416639157) (lf 1116992771199991862) (lf 12416639157) (lf 12416639157)) (node (lf 1843417) (lf 134702925594656) (lf 1843417) (lf 1843417)) (node (lf 991329) (lf 8781388846397831544844) (lf 991329) (lf 991329))) (node (node (lf 14966841503) (lf 8634058096983858167836) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 8634058128869695373398) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 134703730999338) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 8560027923010472411158) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188972292462395396) (lf 3457387) (lf 8560118002699601379364) (lf 1188972292462395396)) (node (lf 58827831861283) (lf 126451354222632) (lf 58827831861283) (lf 58827831861283)) (node (lf 182524098150412) (lf 1103489669972656136) (lf 182524098150412) (lf 182524098150412)) (node (lf 1126030764498763978) (lf 6124949611188743929864) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 8560199086184591867974) (lf 10134659219)) (node (lf 11363446580124630417428) (lf 9150593965840568942644) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9003002018649834291348) (lf 137998775877654) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800663) (lf 8191246156226359771144) (lf 8523800663) (lf 8523800663))) (node (node (lf 85231410240267290920763402) (lf 128652189614186) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029082) (lf 981886981804605498) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 137999715483684) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 8191183108030599725068) (lf 3211529) (lf 3211529))) (node (node (lf 12013854883) (lf 85770363600924) (lf 12013854883) (lf 12013854883)) (node (lf 15369674949) (lf 1117010363788755030) (lf 15369674949) (lf 15369674949)) (node (lf 128108474425509) (lf 1103492971191943216) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424565) (lf 8560117995003019984918) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 8781505945485701529622) (lf 90117)) (node (lf 29140078370853) (lf 981879282806915112) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 9150612001129799385178) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041039229092) (lf 1130525564072607792) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 106507) (lf 3482023) (lf 8781541981979301953572) (lf 106507)) (node (lf 1417261) (lf 136347495825448) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1130514566271811592) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 8559955857719852957704) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 1008905281906409524) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 1035926877858742324) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 134700241076246) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 8191327221019652587528) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194837147) (lf 8456634379) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 1026922978078392378) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 1103486373316771876) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 8560172032700990390284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597573) (lf 3162439) (lf 7231862351899992031258) (lf 1597573)) (node (lf 8412526040113556504708) (lf 981884780365135912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564253893) (lf 9150639026026098540640) (lf 14564253893) (lf 14564253893)) (node (lf 131407277777063) (lf 1103490773108179006) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 3473791) (lf 8560118003799113007142) (lf 95118293049477)) (node (lf 1062952877965025444) (lf 9150548925446248644652) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1958095) (lf 1103472078054785036) (lf 1958095) (lf 1958095)) (node (lf 110620845065368920025317422) (lf 7010456377123196321800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295474325) (lf 981886982677020730) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730988573316399126) (lf 918834387998048310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 134700509429786) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933496) (lf 8191020978444014092300) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914386186389) (lf 8043555121041219354652) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325111) (lf 9150611993433217990732) (lf 12819325111) (lf 12819325111)) (node (lf 105785658228184424395685918) (lf 1130500274633703462) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277079) (lf 738671705165398036) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 7969849208440028119066) (lf 4630585349)) (node (lf 1035927981061849222) (lf 963886874261880872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1117019159479058534) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1130534361507938372) (lf 1908841) (lf 1908841))) (node (node (lf 1187979) (lf 94567328481320) (lf 8781695105466144456742) (lf 1187979)) (node (lf 26941189365801) (lf 7896026217641687826484) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 1103512759985618956) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 8781388844198808289288) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429708439) (lf 117656804786262) (lf 14429708439) (lf 14429708439)) (node (lf 7010591510958326464662) (lf 9150593966940080570422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 1130534358689366042) (lf 15101272279) (lf 15101272279)) (node (lf 1126034063100707004) (lf 747674506507845644) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2080595991) (lf 837755300114546716) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1026937270790029396) (lf 5033746499) (lf 5033746499)) (node (lf 6510338081) (lf 1103512761730449446) (lf 6510338081) (lf 6510338081)) (node (lf 3227941) (lf 6051225692985136201750) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3457381) (lf 855785088431357984) (lf 188423)) (node (lf 57727112224777) (lf 119855223881768) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 137997836353544) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080093924) (lf 1103503968992739416) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288604689) (lf 9060728872) (lf 8781541992974418231352) (lf 3288604689)) (node (lf 12148170899) (lf 9150539922645040398388) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1103490770289606676) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 7305739390291907379208) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118757323341960) (lf 123154631475296) (lf 118757323341960) (lf 118757323341960)) (node (lf 1515701) (lf 8633995063081749282874) (lf 1515701) (lf 1515701)) (node (lf 1558297154224275530) (lf 138001997414432) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3219847) (lf 8560036924712169029644) (lf 3219847) (lf 3219847))) (node (node (lf 1297089471455674396) (lf 9150593952646429409308) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 11953868503918561476612) (lf 1008923971792142422) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504007363) (lf 138003608223786) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 8191102048734865047574) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 8560262110191096102934) (lf 548871)) (node (lf 88255274378863047984037892) (lf 1053936877918584872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 9150639022727563657306) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1130507972423172152) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3506547) (lf 828753594659717158) (lf 1155211)) (node (lf 26941055082509) (lf 8633886968994110799916) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 1130525561388253192) (lf 15906480269) (lf 15906480269)) (node (lf 62129856929895) (lf 675614713715015688) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 98965375664180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 9150639001836842729524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 1103483073842315286) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 5682263784414951669772) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 136347898544139) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548461) (lf 1053944574903140410) (lf 1548461) (lf 1548461)) (node (lf 15101304989) (lf 1130512369127571492) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 8781559983183671934988) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3293511) (lf 8191102050933888303130) (lf 1597575)) (node (lf 30239724216359) (lf 1116992771199516712) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630345) (lf 1117015861346893920) (lf 1630345) (lf 1630345)) (node (lf 131407143526567) (lf 1130525565012131902) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7526974222789667537028) (lf 819740903416971292) (lf 7969849215037097885734) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 1008900882047959084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 137998104870924) (lf 14966972615) (lf 14966972615)) (node (lf 16040935654) (lf 7969687068957837836296) (lf 16040935654) (lf 16040935654))) (node (node (lf 117110136348821) (lf 102263910432826) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 8486466144289054965814) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 1130494776270176282) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056427) (lf 675616912738271244) (lf 2056427) (lf 2056427))) (node (node (lf 121506572181645) (lf 774704906270769180) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015844192414) (lf 1117004865827897420) (lf 105015844192414) (lf 105015844192414)) (node (lf 123710025195679) (lf 1103489671985922086) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 855765297221861396) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 8560262112390119358490) (lf 4630683653)) (node (lf 57727112241189) (lf 116555749425192) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829040083011) (lf 128651317084266) (lf 58829040083011) (lf 58829040083011)) (node (lf 66528037642343) (lf 1103503967784779846) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302667) (lf 102263909990440) (lf 1044936275599491114) (lf 1302667)) (node (lf 11215841098488869093392) (lf 9150404814656219037748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 1130488178797658132) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 7305658325498614562824) (lf 2007251) (lf 2007251))) (node (node (lf 7896026205551422750854) (lf 117657073336406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 1026920779055136822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 137999849668640) (lf 15101272277) (lf 15101272277)) (node (lf 8523604031) (lf 882782497342226444) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375596055) (lf 7896161312436369653788) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 9150621005030519259220) (lf 15235326147) (lf 15235326147)) (node (lf 15101305049) (lf 138001057775658) (lf 15101305049) (lf 15101305049)) (node (lf 3260711) (lf 7305604289999667413014) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3408231) (lf 6789149506826970382372) (lf 1237127)) (node (lf 57728185999369) (lf 123152819290152) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478226456714) (lf 1130494775062216712) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545429098538) (lf 1103509466953613406) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456905) (lf 837764098019508268) (lf 8560289150480558047288) (lf 11879456905)) (node (lf 12550824099) (lf 963869283820683316) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1130525562193559572) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007221) (lf 7305766411889671651336) (lf 2007221) (lf 2007221))) (node (node (lf 118759605043336) (lf 126451354222603) (lf 118759605043336) (lf 118759605043336)) (node (lf 1531963) (lf 954865384040333370) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 138003608223776) (lf 122610379350171) (lf 122610379350171)) (node (lf 3285391) (lf 1044912086343565324) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 8634112140179386712092) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 9150611998930776129622) (lf 14295802051) (lf 14295802051)) (node (lf 8634112179769926238370) (lf 138004682096682) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522861) (lf 999881586956910614) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 747682203089240090) (lf 286739)) (node (lf 99517413499013) (lf 963869282075574312) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036163) (lf 1117012562812010586) (lf 14430036163) (lf 14430036163)) (node (lf 57731273252903) (lf 1103500668310323256) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 24740152582149) (lf 3408249) (lf 6789194543922755797030) (lf 24740152582149)) (node (lf 1351106279510409228) (lf 819749698637578284) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 1130534357481406472) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 7305586267904576503816) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182836931262867980292) (lf 963870384875814966) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 1116991672091082804) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1103490770423824406) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121032793) (lf 666609713483513868) (lf 8121032793) (lf 8121032793))) (node (node (lf 1286173) (lf 981870486713860124) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 102263038017594) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1103503965503078436) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 6051225691885624573972) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3244363) (lf 972862187813290010) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1035930175722176552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613961) (lf 1053967664647323748) (lf 1613961) (lf 1613961)) (node (lf 131407143297191) (lf 1103490773510832196) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 1053928084040663068) (lf 7453376409769309945894) (lf 253969)) (node (lf 7449485359) (lf 1026915281496997932) (lf 7449485359) (lf 7449485359)) (node (lf 15101190349) (lf 1130507969470382092) (lf 15101190349) (lf 15101190349)) (node (lf 131407344877774) (lf 882780298318970888) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 47832446984211) (lf 1117004867103031372) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669463) (lf 963870384271835190) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549304248956297302) (lf 1130507970409906202) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056413) (lf 6125012663782550487052) (lf 2056413) (lf 2056413))) (node (node (lf 990895282651873420) (lf 9150395794262824747036) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685090993) (lf 963886876006727764) (lf 12685090993) (lf 12685090993)) (node (lf 1008928926708973774) (lf 1103492970520854566) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490077) (lf 6494001592850987663380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 1044925280483049504) (lf 11074084997)) (node (lf 31338833174537) (lf 1026938369496236072) (lf 31338833174537) (lf 31338833174537)) (node (lf 99739700883462732043010058) (lf 1130480481410842632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227497) (lf 1103512763877933126) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695903) (lf 125353654517800) (lf 8781695110963702595632) (lf 1695903)) (node (lf 11879686289) (lf 9150422829054728552500) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 1103473178103300116) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 8781397851398063046664) (lf 2023635) (lf 2023635))) (node (node (lf 12416376969) (lf 1053962168901124186) (lf 12416376969) (lf 12416376969)) (node (lf 66524279136309) (lf 1053942375879884854) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777877) (lf 138000520839200) (lf 1777877) (lf 1777877)) (node (lf 1040497) (lf 6789140486433576091660) (lf 1040497) (lf 1040497))) (node (node (lf 14966579355) (lf 8265105201110486532124) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 116556689178708) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 138001863180330) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 999881586956828694) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740061023700435124228) (lf 3359083) (lf 6789194542823244169252) (lf 9740061023700435124228)) (node (lf 58827026571307) (lf 125351842578472) (lf 58827026571307) (lf 58827026571307)) (node (lf 42336231399437) (lf 1130504670667014152) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126030764565946594) (lf 1130534363923857512) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1543675923) (lf 1008900883859898412) (lf 8560181070686570725444) (lf 1543675923)) (node (lf 31339638464533) (lf 8412724202890844700724) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 1130534358286712852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147479) (lf 7453367386077380771848) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 126453166358630) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 8486484160886587736122) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 1103473179177041956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 7231952416195958210572) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 9150638988642703196188) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 1053959969005453398) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339044) (lf 1130511270421233712) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309873) (lf 8560081966206000955414) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 882790193923620890) (lf 1106053)) (node (lf 810742502000967812) (lf 98963563118632) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909063) (lf 1035951067114553440) (lf 15503909063) (lf 15503909063)) (node (lf 131407277777123) (lf 1130531062167699512) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 7305739406784581795878) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 918828890439909420) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 1103466580496564236) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833871) (lf 6125012661583527231496) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295408787) (lf 1053942377691824182) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 837769593765707830) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 1130525562327777302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543862660726840) (lf 7231790286609372577804) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18143888187405) (lf 1116978477548240924) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 9150548943038434689100) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825364451415) (lf 1130534359360454692) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 7010456383720266088468) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3539277) (lf 7969822186842263846938) (lf 1089541)) (node (lf 100066766635142) (lf 102263037575208) (lf 100066766635142) (lf 100066766635142)) (node (lf 1777801) (lf 125352782200932) (lf 1777801) (lf 1777801)) (node (lf 8781695141208057757862) (lf 1130525565414785092) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385055) (lf 1116978478823964700) (lf 8191327237512327004198) (lf 385055)) (node (lf 4228243495) (lf 1053936879261270060) (lf 4228243495) (lf 4228243495)) (node (lf 15101173905) (lf 1130514566540247052) (lf 15101173905) (lf 15101173905)) (node (lf 974899) (lf 6493992579054663139336) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279781031942) (lf 981902375571374166) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 9150566945342316298294) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 1130522264061280282) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007229) (lf 7231817308207136849932) (lf 2007229) (lf 2007229))) (node (node (lf 2214846491) (lf 819740901605031964) (lf 2214846491) (lf 2214846491)) (node (lf 12617973936) (lf 8412724220483030745172) (lf 12617973936) (lf 12617973936)) (node (lf 1008928926440472734) (lf 1103503965637296166) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244321) (lf 7969822183543728963604) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 107756703268896) (lf 11074183301)) (node (lf 26940786647049) (lf 1035947767908483112) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 1130485978969063432) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835916005) (lf 1103509465611436106) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731789) (lf 9060614184) (lf 8781505964177399201848) (lf 2214731789)) (node (lf 3959873587) (lf 918833288486420532) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1103478675661520916) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 7969786148149640167432) (lf 2056371) (lf 2056371))) (node (node (lf 14563844233) (lf 119856096591962) (lf 14563844233) (lf 14563844233)) (node (lf 12416639157) (lf 100064014762038) (lf 12416639157) (lf 12416639157)) (node (lf 16711950553) (lf 138001460477984) (lf 16711950553) (lf 16711950553)) (node (lf 925793) (lf 6494001588452941152268) (lf 925793) (lf 925793))) (node (node (lf 999903581552459926) (lf 8412724189696705167388) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042086981) (lf 9150566962934502342742) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 138002265882666) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 6789149499130388987926) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188972292932182022) (lf 3539307) (lf 7305793448880598712356) (lf 1188972292932182022)) (node (lf 90067113590792198824411146) (lf 1117019159478976552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980293) (lf 1130511267736879112) (lf 13758980293) (lf 13758980293)) (node (lf 15906726117) (lf 6493884492663606050824) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403094675) (lf 94567060717612) (lf 8781560015069509140550) (lf 10403094675)) (node (lf 1387137825643986964) (lf 1008905281033994292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 1103472078725873686) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 8560181037701221892104) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590831888008332066826) (lf 136348502524016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004373065261210) (lf 8634085135074296856634) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224362949183415074970) (lf 1103478676735262756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 8560117989505461846028) (lf 3227913) (lf 3227913))) (node (node (lf 15235080355) (lf 1116978477951549468) (lf 15235080355) (lf 15235080355)) (node (lf 14295801989) (lf 8412724223781565628506) (lf 14295801989) (lf 14295801989)) (node (lf 130307766132901) (lf 1130514568956166192) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473717) (lf 7305766419586253045782) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 8560172038198548529174) (lf 155653)) (node (lf 55528357437477) (lf 1008900880973791272) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 1026940570264436826) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 1103509463866605616) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 221195) (lf 3359091) (lf 8781623046772594769956) (lf 221195)) (node (lf 26941055131685) (lf 8456634408) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480325) (lf 1103500665089097736) (lf 15906480325) (lf 15906480325)) (node (lf 15906480301) (lf 5682272789415183171592) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 1026919680415924276) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 9150620987438333214772) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 137998775959574) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 8560262102494514708488) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073885339) (lf 9329164400) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 8634112156672061128762) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 1130507971080994852) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 8781532961585907662860) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138823) (lf 3211591) (lf 747682203357724698) (lf 1138823)) (node (lf 1026919682631049348) (lf 1026920777309929512) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13356277897) (lf 1053965466563592288) (lf 13356277897) (lf 13356277897)) (node (lf 135805324288167) (lf 1130512370872401982) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112710479093893) (lf 85771235328007) (lf 8781478932684030279718) (lf 112710479093893)) (node (lf 1062946280693858444) (lf 963864886713696300) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 1130493675819008012) (lf 13893198023) (lf 13893198023)) (node (lf 110621361578709332299202606) (lf 7231817306008113594376) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12147925125) (lf 1008908580441292858) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091763) (lf 954863184077553718) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 137999044313114) (lf 1777753) (lf 1777753)) (node (lf 1121531563521802424) (lf 8559955859918876213260) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506572230805) (lf 8264916049926136627228) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325087) (lf 1026932873683042380) (lf 12819325087) (lf 12819325087)) (node (lf 105785658223678075989245982) (lf 1103483074916057126) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293463) (lf 747678904554356756) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 8560145018799807512602) (lf 1409392645)) (node (lf 26940786663461) (lf 1008922871206674472) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 126452293828710) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454243941) (lf 1103492972668338246) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187975) (lf 98965375057960) (lf 1044931877552914474) (lf 1187975)) (node (lf 26941055115281) (lf 8412535051706494795828) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107619411) (lf 1130534357749841932) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 6494001586253917896712) (lf 2023669) (lf 2023669))) (node (node (lf 14429905047) (lf 117657073221718) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 1008906380545622070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 134701180551200) (lf 16711885015) (lf 16711885015)) (node (lf 8523800671) (lf 76968632778764) (lf 8523800671) (lf 8523800671))) (node (node (lf 4228112411) (lf 837755301054070812) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 9150611997831264501844) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 1130534359494672422) (lf 6510288929) (lf 6510288929)) (node (lf 3162407) (lf 6125012669280108625942) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3506533) (lf 972878680487821344) (lf 319495)) (node (lf 31339370061833) (lf 1026943867054456872) (lf 31339370061833) (lf 31339370061833)) (node (lf 129207314768067) (lf 1103472077786349576) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 1103509466550960216) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 9329164328) (lf 8560199078488010473528) (lf 9731940489)) (node (lf 12550856883) (lf 954862085505450036) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 1130512368053829652) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2040053) (lf 7453313342881852227592) (lf 2040053) (lf 2040053))) (node (node (lf 118759605059732) (lf 1035953267949748324) (lf 118759605059732) (lf 118759605059732)) (node (lf 16711622837) (lf 9150503897146556252218) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275482) (lf 134703730999328) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 828739301008556044) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164884652048) (lf 1026906484464451612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953940561512599404548) (lf 9150593984532266614870) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007331) (lf 134705744511018) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 8560036930209727168534) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 8560289131788860375062) (lf 155659)) (node (lf 99517413499043) (lf 94565516541992) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504854511622) (lf 1053962168028708954) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731273482311) (lf 1103490772705525816) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1269899) (lf 3539315) (lf 855775192826593318) (lf 1269899)) (node (lf 1351106279510458404) (lf 810742498443296812) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854107422429315212) (lf 1103509461182251016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574827) (lf 6493929528659879837704) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220629) (lf 837769590141796359) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1053941277307781172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 1130504671606538262) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 666609712812425228) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618172539944263818) (lf 136348771008632) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548445) (lf 9150639005135377612858) (lf 1548445) (lf 1548445)) (node (lf 14832804045) (lf 1103492970386636836) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 8781623033578455236620) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3342663) (lf 8560036932408750424090) (lf 1204363)) (node (lf 56628540153895) (lf 100064014286888) (lf 56628540153895) (lf 56628540153895)) (node (lf 15637995657) (lf 1035953266137808996) (lf 15637995657) (lf 15637995657)) (node (lf 127008828350631) (lf 1103509464806129726) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046280383705464964) (lf 837755301926486044) (lf 8191210143922015158310) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 9150593961442522431532) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1103478675124649996) (lf 16040714439) (lf 16040714439)) (node (lf 131407344877774) (lf 8559982879317617229832) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117110136283269) (lf 1116994971498381370) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 8634040096878999814198) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 137999044395034) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056411) (lf 8191029985643268849676) (lf 2056411) (lf 2056411))) (node (node (lf 846763051944411276) (lf 8264952078723155656732) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819341497) (lf 112158642667596) (lf 12819341497) (lf 12819341497)) (node (lf 123710025162959) (lf 1130511269750145062) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244315) (lf 882786895388737556) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 8781623041275036631066) (lf 4630814725)) (node (lf 31339370061863) (lf 1117009263874179112) (lf 31339370061863) (lf 31339370061863)) (node (lf 58829979623499) (lf 1117021358905032810) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243881) (lf 1130525565549002822) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1695883) (lf 117656804573224) (lf 1071984262045827114) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 819754096684089396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698586323) (lf 137998641659924) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 7969741112153366380552) (lf 2007219) (lf 2007219))) (node (node (lf 10134659209) (lf 1008926172627337306) (lf 10134659209) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 8634112154473037873206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930389) (lf 16442015776) (lf 136904298930389) (lf 136904298930389)) (node (lf 69826438225983) (lf 972854491231813644) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375858207) (lf 8265096193911231774748) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1035944470984310868) (lf 13624729795) (lf 13624729795)) (node (lf 123709958095064) (lf 134702925594666) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 7969687076654419230742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3424615) (lf 8560036937906308562980) (lf 1368199)) (node (lf 89464347826477860678582308) (lf 1117015860944044072) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8634058123378647646346) (lf 137997836435464) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407546245347) (lf 1130531064717836382) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1187977) (lf 954857688331354156) (lf 8781650079365475319864) (lf 1187977)) (node (lf 12550824083) (lf 9150548929844295155764) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 1103509461987557396) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 7969849198544423469064) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 126453166243942) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 8634040099078023069754) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 134705744511008) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 8560081960708442816524) (lf 3293443) (lf 3293443))) (node (node (lf 2617548835) (lf 1035913683719208988) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 1026938371241181270) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 1103486374122078256) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 1044917583901704214) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 84665214173210) (lf 548883)) (node (lf 125906229502117) (lf 1008905279020367912) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777987) (lf 1026943867859796064) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 1130522266074546232) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42333143965709) (lf 3449251) (lf 8560081975002093977638) (lf 42333143965709)) (node (lf 103915728511141) (lf 8633913990591875072044) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 1103463281961631756) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897103) (lf 7969669054559328321544) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10182981046450943836164) (lf 963870385144250422) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638441930791) (lf 8043618185729653817398) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 1130512368188047382) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121032761) (lf 6493920523659648335884) (lf 8121032761) (lf 8121032761))) (node (node (lf 18143888236565) (lf 1008892084880736284) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1116994970625966138) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1130525563267301412) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 6125012668180596998164) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3260747) (lf 1071941381091835930) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1053944574500093992) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564237449) (lf 9150639028225121796196) (lf 14564237449) (lf 14564237449)) (node (lf 135805189808295) (lf 1130514570298343492) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385041) (lf 85770967580700) (lf 8191246172719034187814) (lf 385041)) (node (lf 3154468903) (lf 9150620983040286703660) (lf 3154468903) (lf 3154468903)) (node (lf 1843407) (lf 1103490769752735756) (lf 1843407) (lf 1843407)) (node (lf 62129856913457) (lf 1044909887320227848) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256632915856606773254) (lf 112159515197516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 8265123229802647207990) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248956297300) (lf 1130511268944838682) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2056381) (lf 693631311247785996) (lf 2056381) (lf 2056381))) (node (node (lf 8117414155484147122316) (lf 810733703289798684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12752224440) (lf 9150548947436481200212) (lf 12752224440) (lf 12752224440)) (node (lf 8265145767599913156766) (lf 1130514568285077542) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522845) (lf 6789149498030877360148) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 792724797103849504) (lf 10000375941)) (node (lf 57728185999399) (lf 117655261069352) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 1103463281693196296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738601) (lf 1130534361642156102) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 927828394321723526) (lf 126452897726504) (lf 7453340390867895566392) (lf 927828394321723526)) (node (lf 11879678096) (lf 837768495193604148) (lf 11879678096) (lf 11879678096)) (node (lf 14430134467) (lf 1130494775867523092) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 972852292208640008) (lf 2023603) (lf 2023603))) (node (node (lf 14563860617) (lf 119856096477274) (lf 14563860617) (lf 14563860617)) (node (lf 66524279136297) (lf 9150639002936354357302) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885013) (lf 134702522892320) (lf 16711885013) (lf 16711885013)) (node (lf 1040481) (lf 7305649320498383061004) (lf 1040481) (lf 1040481))) (node (node (lf 12819095703) (lf 963856089681149980) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1117009264277127252) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 134703462531114) (lf 6778806307) (lf 6778806307)) (node (lf 3522857) (lf 1044917583901622294) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1188959098322862084) (lf 3391851) (lf 8560081973902582349860) (lf 1188959098322862084)) (node (lf 58827831877675) (lf 1117018059967332392) (lf 58827831877675) (lf 58827831877675)) (node (lf 182524098199620) (lf 1103486371437723656) (lf 182524098199620) (lf 182524098199620)) (node (lf 1126030764565946570) (lf 5460866824533992112136) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 1812111379) (lf 1035922481624170540) (lf 8560262135479863541828) (lf 1812111379)) (node (lf 1387139475112869924) (lf 8634085131775761973300) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9003002018649834406036) (lf 1130488178931875862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 8560172030501967134728) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 128652189499498) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 8634058113476532584506) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 1130494776941264932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 7453313345080875483148) (lf 3383707) (lf 3383707))) (node (node (lf 12013838499) (lf 1053928083168247836) (lf 12013838499) (lf 12013838499)) (node (lf 14295867589) (lf 1117010363386036310) (lf 14295867589) (lf 14295867589)) (node (lf 1603336999258325028) (lf 1103490772168654896) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375413) (lf 7453313350578433622038) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 972862187813208090) (lf 1138821)) (node (lf 1026919682631049378) (lf 1116991671687872552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044291) (lf 9150621011627589025888) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608643239) (lf 1103512762938409016) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 7453313359374526644262) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 9150539918246993887276) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695947) (lf 1130488178260787212) (lf 1695947) (lf 1695947)) (node (lf 69826438324303) (lf 693629112224530440) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136283283) (lf 100064887177270) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 9150422830154240180278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 1103509462121775126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456473) (lf 7305577262904345001996) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1279039888305635348) (lf 85770363011100) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732696719070832476190) (lf 963882478899740748) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451359) (lf 134701314818086) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 7231817312605183361044) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3375445) (lf 8191183115727181119514) (lf 872488965)) (node (lf 126455045701766) (lf 112157702848552) (lf 126455045701766) (lf 126455045701766)) (node (lf 1908873) (lf 1117018060370149476) (lf 1908873) (lf 1908873)) (node (lf 9076843046387410583718) (lf 1103509465208782916) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647199) (lf 85771236130844) (lf 8560262118987189125158) (lf 647199)) (node (lf 7449468967) (lf 1116987273641852972) (lf 7449468967) (lf 7449468967)) (node (lf 1843345) (lf 1103500665357533196) (lf 1843345) (lf 1843345)) (node (lf 811091) (lf 6789140484234552836104) (lf 811091) (lf 811091))) (node (node (lf 12282159251) (lf 1008923973604081750) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 981884782781349942) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 1130525562596212762) (lf 14564384981) (lf 14564384981)) (node (lf 1941725) (lf 7969687071156861091852) (lf 1941725) (lf 1941725))) (node (node (lf 2214846487) (lf 9150404801462079504412) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 1008922872280514644) (lf 1597507) (lf 1597507)) (node (lf 1004422578034032798) (lf 1130525563401519142) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277089) (lf 8560172037099036901396) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 127550328487968) (lf 13221666949)) (node (lf 57727649128485) (lf 1053962166686400552) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410282221763) (lf 1103466580228128776) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638257893) (lf 1130531063375659082) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473613) (lf 9329049640) (lf 8560172056890246201400) (lf 3288473613)) (node (lf 12282405043) (lf 7896161325630509187124) (lf 12282405043) (lf 12282405043)) (node (lf 8043744303020015894674) (lf 1130500273425743892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 8560081958509419560968) (lf 1859795) (lf 1859795))) (node (node (lf 14564139157) (lf 123154631360608) (lf 14564139157) (lf 14564139157)) (node (lf 1515703) (lf 1116992771602710582) (lf 1515703) (lf 1515703)) (node (lf 2040025) (lf 134703328296992) (lf 2040025) (lf 2040025)) (node (lf 3162371) (lf 6789149493632830849036) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777233) (lf 8486511165991677591580) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412128261) (lf 981902374967394390) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369789635) (lf 134704670638122) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 7010510428015306260502) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122437) (lf 3162479) (lf 7453367401470543560740) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 128650377510952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738507) (lf 1103490769484300296) (lf 14832738507) (lf 14832738507)) (node (lf 15906726093) (lf 8559919828922833928200) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013707411) (lf 94567329153068) (lf 8781695125257353756746) (lf 12013707411)) (node (lf 1387139475112755220) (lf 1026919678603984948) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232775721031) (lf 1130493676490096662) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 8781541966586139164680) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897477251082) (lf 136347495825419) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126003273486450842) (lf 1008908578629353530) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956382669815962) (lf 1130500274499485732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 7231979437793722482700) (lf 3260681) (lf 3260681))) (node (node (lf 1017911383462019235) (lf 810742494416699432) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15369543813) (lf 1008926170815397978) (lf 15369543813) (lf 15369543813)) (node (lf 128108474179749) (lf 1103500667773452336) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506485) (lf 7453340372176197894166) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 8560181045397803286550) (lf 286725)) (node (lf 55528894308389) (lf 1026915279751708712) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027664488512300269574) (lf 8634112174264247173210) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074083391570215076) (lf 1130531061630828592) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 352267) (lf 3391859) (lf 8781650068370359042084) (lf 352267)) (node (lf 26941055131661) (lf 136347898544168) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 1130522262853320712) (lf 13758931085) (lf 13758931085)) (node (lf 1067481769849749676) (lf 6051207670890045292552) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013756563) (lf 98965375549492) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 1035926878798266420) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 1103478675795738646) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130743) (lf 8781695088973470040072) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073901723) (lf 136347898544135) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 1035930176393625658) (lf 12685107357) (lf 12685107357)) (node (lf 15101305045) (lf 1103489671851704356) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 8781541968785162420236) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3227975) (lf 6789149501329412243482) (lf 1204359)) (node (lf 1368103) (lf 1053942375476805672) (lf 1368103) (lf 1368103)) (node (lf 1777863) (lf 1117015860944175200) (lf 1777863) (lf 1777863)) (node (lf 128108608413863) (lf 1130514569895690302) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552966797) (lf 128652189450247) (lf 7305766428382346068006) (lf 112711552966797)) (node (lf 1062952877965025420) (lf 8634058105779951190060) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972619) (lf 1130494775330652172) (lf 14966972619) (lf 14966972619)) (node (lf 110621361574202983892762670) (lf 7305604282303086018568) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14295408773) (lf 1053944576446644282) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 954863185017077814) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 1103472078994309146) (lf 53332287348821) (lf 53332287348821)) (node (lf 9187586568371679461560) (lf 8781316788803793485836) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103914386186381) (lf 8412490002516081475612) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292319) (lf 1035940071998275660) (lf 12819292319) (lf 12819292319)) (node (lf 123710025195735) (lf 1130504672680280102) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326231) (lf 81366679289876) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 7969885237237047148570) (lf 2483134469)) (node (lf 31338833174565) (lf 1026937269984591912) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829174317131) (lf 1117019159881777254) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500755045) (lf 1130514570432561222) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 100064618266664) (lf 855785088431357994) (lf 1302673)) (node (lf 62125695672361) (lf 8633895980591412068404) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586627) (lf 1103464382010146836) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 6789149491433807593480) (lf 2056437) (lf 2056437))) (node (node (lf 100615985488019) (lf 1117010364661170262) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 1026920778115612726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777879) (lf 137999715434528) (lf 1777879) (lf 1777879)) (node (lf 8523735135) (lf 828739301008474124) (lf 8523735135) (lf 8523735135))) (node (node (lf 6375596059) (lf 9150503880653881835548) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1026937271729553492) (lf 13624713411) (lf 13624713411)) (node (lf 15101321437) (lf 134701985955882) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 6789095455934860443670) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3539301) (lf 1044942872669356064) (lf 581639)) (node (lf 57728186064937) (lf 1035951066443415592) (lf 57728186064937) (lf 57728186064937)) (node (lf 8043708269824413548682) (lf 1130493675550572552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 1103512765085892696) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 819749693805658123) (lf 8191327247407931654200) (lf 11879456909)) (node (lf 12282388643) (lf 8265105214304626065460) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 1130514567077117972) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007269) (lf 8191183105831576469512) (lf 2007269) (lf 2007269))) (node (node (lf 972878684649324680) (lf 125353654616164) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711622837) (lf 8634031091878768312378) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224209946) (lf 138002265882656) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3252619) (lf 855760899175432204) (lf 3252619) (lf 3252619))) (node (node (lf 1297089471455674384) (lf 9150611967044938924060) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 11953940565910645915652) (lf 1008923972731666518) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772442819) (lf 138004279394346) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 855766396733571094) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 8781695096670051434518) (lf 286731)) (node (lf 125905692565667) (lf 1116987273641295912) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 1117012562409291866) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 1130512370469748792) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1663115) (lf 3252619) (lf 1044926379994726438) (lf 1663115)) (node (lf 1351106279510458380) (lf 9150395803058917769260) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 1130531058946473992) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 7010438362724686807048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46732801187861) (lf 837769595577647158) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 1116991671688364084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 1130507970141470742) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117028512710705334) (lf 6051198665889813790732) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8043618171440365453450) (lf 774704900767809564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685058221) (lf 1053944575842664506) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1130514568150859812) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 8781650055176219508748) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3162443) (lf 828746997589950490) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 963872580610506792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777861) (lf 9150621013826612281444) (lf 1777861) (lf 1777861)) (node (lf 135805726941383) (lf 1130531062570352702) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980976582794) (lf 981870490002604060) (lf 8560145025396877279270) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 1008900882987483180) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 1130500272888872972) (lf 16040845519) (lf 16040845519)) (node (lf 16040935630) (lf 747672307484590088) (lf 16040935630) (lf 16040935630))) (node (node (lf 7822230220957683957892) (lf 102263910547514) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 963870383332311094) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346977364) (lf 1130500273828397082) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056379) (lf 8559964867118130970636) (lf 2056379) (lf 2056379))) (node (node (lf 990878240020267148) (lf 8412526031313100505116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819341489) (lf 1117004866230616140) (lf 12819341489) (lf 12819341489)) (node (lf 123710025162911) (lf 1103490771497566246) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277083) (lf 972858889278324756) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 828752495148040224) (lf 9463472261)) (node (lf 26940786663433) (lf 116556688949288) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979639883) (lf 136347898544240) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500754985) (lf 1103509465343000646) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1302663) (lf 117657073008680) (lf 8560118009296671146032) (lf 1302663)) (node (lf 11216124826914795126800) (lf 8633913994989921583156) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 1103472078591655956) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 8191102041038283653128) (lf 2056439) (lf 2056439))) (node (node (lf 12416376981) (lf 1035947770123173978) (lf 12416376981) (lf 12416376981)) (node (lf 1515577) (lf 1035927977370370102) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 16844668960) (lf 15101272277) (lf 15101272277)) (node (lf 14093884494345342271550) (lf 1044912086343483404) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10671579287) (lf 8412670146501176623132) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 9150639019429028773972) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 138001460477994) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 8191048005539336503318) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3457383) (lf 8781397866791225835556) (lf 1630343)) (node (lf 89464347826474012186542088) (lf 123153758814248) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8634058124478159274122) (lf 1103478674856214536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 1130534363252768862) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1450129) (lf 981879282806915079) (lf 8781695115361749106744) (lf 1450129)) (node (lf 6863008549520194945170) (lf 963869284760207412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307415701) (lf 1130531059751780372) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 8560145008904202862600) (lf 8523817079) (lf 8523817079))) (node (node (lf 32437539397651) (lf 1117019160754192486) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814629418) (lf 9150548933142830039098) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066907) (lf 138004279394336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 8781442889593360089100) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 9150620974244193681436) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 9150621006130030886998) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 1130507971886301232) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 7305703369191469744150) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 828746997589868570) (lf 548899)) (node (lf 125905692565637) (lf 1026919677798285352) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430101703) (lf 9150612004428334268512) (lf 14430101703) (lf 14430101703)) (node (lf 108203214782563847118798886) (lf 1130525564609478712) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42333143932933) (lf 3539321) (lf 7010591501604692099110) (lf 42333143932933)) (node (lf 97318390243469) (lf 837764097147093036) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1130484879725854732) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574799) (lf 8191029983444245594120) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10537312403) (lf 981884783653765174) (lf 10537312403) (lf 10537312403)) (node (lf 34638441930775) (lf 8486340043499488362550) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 1130514567211335702) (lf 135804116066455) (lf 135804116066455)) (node (lf 8120901689) (lf 6789068428839538032652) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143888236557) (lf 1026906483658653724) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148527) (lf 9150539935839179931724) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 1103509463061299236) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 693635709294297108) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3457357) (lf 7969786158045244817434) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 102262098051112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637979273) (lf 1053967665586847844) (lf 15637979273) (lf 15637979273)) (node (lf 9076870068535266394310) (lf 1103500669115629636) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647185) (lf 85771236016156) (lf 8560199068592405823526) (lf 647185)) (node (lf 4228243499) (lf 1035922480751755308) (lf 4228243499) (lf 4228243499)) (node (lf 1843405) (lf 1130512367516958732) (lf 1843405) (lf 1843405)) (node (lf 974947) (lf 6125057697579801018376) (lf 974947) (lf 974947))) (node (node (lf 10256777031044682629126) (lf 116557561593940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841239) (lf 8634058111277509328950) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 1130512368456482842) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007277) (lf 6789095450437302304780) (lf 2007277) (lf 2007277))) (node (node (lf 990895282651824268) (lf 7896026204447548293148) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12752224432) (lf 963886876946251860) (lf 12752224432) (lf 12752224432)) (node (lf 1008928926708973726) (lf 1103500667102363686) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178785) (lf 8560036929110215540756) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 828753594659684384) (lf 11074117765)) (node (lf 57727112241161) (lf 1117010363385823272) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385855918090) (lf 1130484879457419272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642281) (lf 1103500669518282826) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 126453166161960) (lf 8191210153817619808312) (lf 1187857)) (node (lf 3691421747) (lf 918833287546896436) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 134700106858516) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 6789194527430081380360) (lf 2056419) (lf 2056419))) (node (node (lf 14564139159) (lf 1117012563684425818) (lf 14564139159) (lf 14564139159)) (node (lf 66524279119913) (lf 1053942376819408950) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711950553) (lf 138001057775648) (lf 16711950553) (lf 16711950553)) (node (lf 991345) (lf 8560027917512914272268) (lf 991345) (lf 991345))) (node (node (lf 14966579351) (lf 9150548916650155622428) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 8412697199984778100822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 138001997414442) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 7305649325995941199894) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061023700435124228) (lf 3441003) (lf 8781442902787499622436) (lf 9740061023700435124228)) (node (lf 58827831894059) (lf 125352782102568) (lf 58827831894059) (lf 58827831894059)) (node (lf 182524098199564) (lf 1130507969201946632) (lf 182524098199564) (lf 182524098199564)) (node (lf 1126029664987136202) (lf 6051162634893771505672) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 1812127763) (lf 1053936880133685292) (lf 8781695121958818873412) (lf 1812127763)) (node (lf 1387139475112869908) (lf 1008905280094470196) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9002984002601856041108) (lf 134700240994326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 7969885227341442498568) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707987) (lf 1117021359777448042) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004373065261234) (lf 981886980865081402) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9224371956933029675162) (lf 134701180600356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 7969822179145682452492) (lf 3178761) (lf 3178761))) (node (node (lf 15235063971) (lf 1116978477548830748) (lf 15235063971) (lf 15235063971)) (node (lf 15369609413) (lf 117656200806486) (lf 15369609413) (lf 15369609413)) (node (lf 1603338648727093284) (lf 1130512369932877872) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391797) (lf 8191183113528157863958) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 6125057707475405668378) (lf 1204357)) (node (lf 1026915284114751620) (lf 98964502642728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489704943750) (lf 1035951068054077536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726957799) (lf 1130534360702631992) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 7969822193439333613606) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 954857687458938924) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695943) (lf 134699569905676) (lf 1695943) (lf 1695943)) (node (lf 69826438324271) (lf 6493947543058389352456) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10537312389) (lf 1116992772475125814) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 837769594705231926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1130531059885998102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136904835801273) (lf 7453151215494289850380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279038238836817932) (lf 6641602571436743295004) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732696719070564040734) (lf 1008918474234003532) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105784551419033653416149022) (lf 137999849701414) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 7969687075554907602964) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 8560117997202043240474) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1117004865827602472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143113) (lf 1053968764158951526) (lf 15638143113) (lf 15638143113)) (node (lf 9076870068535266164902) (lf 1130531062973005892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647215) (lf 94560953106439) (lf 8560289140584953397286) (lf 647215)) (node (lf 7449600047) (lf 94566456623148) (lf 7449600047) (lf 7449600047)) (node (lf 123159128408208) (lf 1130525561656688652) (lf 123159128408208) (lf 123159128408208)) (node (lf 811059) (lf 7969732104954111623176) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 1035945571099918422) (lf 14429642899) (lf 14429642899)) (node (lf 135802505322647) (lf 8634085132875273601078) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272279) (lf 1103509462390210586) (lf 15101272279) (lf 15101272279)) (node (lf 1941693) (lf 8191048000041778364428) (lf 1941693) (lf 1941693))) (node (node (lf 4228128799) (lf 819740902544556060) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 9150593983432754987092) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1103509463195516966) (lf 1843297) (lf 1843297)) (node (lf 3293473) (lf 8781559987581718446100) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221798021) (lf 3375461) (lf 882802288551657504) (lf 13221798021)) (node (lf 31338833158153) (lf 119854284357672) (lf 31338833158153) (lf 31338833158153)) (node (lf 129206375243971) (lf 1130488177992351752) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016103) (lf 1103512764146368586) (lf 16712016103) (lf 16712016103))) (node (node (lf 2214731785) (lf 136348502523944) (lf 8191246182614638837816) (lf 2214731785)) (node (lf 12550840499) (lf 8265096207105371308084) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 1130507970007253012) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 8781442887394336833544) (lf 1859763) (lf 1859763))) (node (node (lf 14564139145) (lf 1117015860944044043) (lf 14564139145) (lf 14564139145)) (node (lf 16711622839) (lf 8043699252721969889338) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 138001863180320) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 1297054836638056464) (lf 8634085118581622439964) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55530505150469) (lf 8412724221582542372950) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789603) (lf 138003205521450) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 7453232285785140805654) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1187977) (lf 3285391) (lf 8560172045895129923620) (lf 1187977)) (node (lf 90068884532267570048622602) (lf 1117021358502264872) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480331) (lf 1130512367248523272) (lf 15906480331) (lf 15906480331)) (node (lf 15906726061) (lf 6124985639985762959368) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 819754097556504628) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 9150611980239078457396) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 1103473178237517846) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 7969903241739952013320) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 136348770959472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126004372998078618) (lf 1008908579568877626) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305051) (lf 1103483074781839396) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 837764092583575592) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 9150593986731289870426) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 1130522265537675312) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522869) (lf 8191210135125922136086) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p39372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x387c39a91bb01ae0eec0ef80eb0f6e324c3af82530f8a08ba8ddcdeb0e3e470c8ca91b114060cec6e282b500ca35c48cf91a5010e46ec8e051c38e6a1ccc397872b011602340d988b304ea22b28e0c0d5091e46fe0ef80c1237b465c3db51bb940635c439a873301b6037c6628c930116013c8ce80a9237305340d84a03a32a46c41898d71233e1cd469080630776280c09a879d0ebe1edc8db81df01ae0b528dbc193236a350c8c8819701ce33128dac72f0e5a46ce046818ca32346440cb808b198946c639783aaa34b1b6c367806b00da0d248c15195a32a0ec470451959bd61c7c1428d9b050e331402b808b055a0d8c397872d1ae2467c8d58c93234a064c05480c7230e0634189832d0656350c6908dc501ee07c48ca51a580c2038c8cf82ad010e46940ec81d503a239bc6908d43231a46be07b80c1235b1e2c3c6878f0ebe1d8c3b387b70f561e840f0817b0b2a04da8d2c72f07560cac8d28dc4a357015c04587350e66039410d80a9006605640d891a983a245b28d2c24f01c6467c03281df0f761d9c3bd807aa32b01941279193826a08bc8b9c7a310fe1f2a8b2c13500e62a863ce89a191321dda461c89b0f311c7e39789a115421c7c1ac83aa8e3f2a841d88e091342230c38f872f043a366c1228dc506560eaa550c8c30e3e387c550821d1b36097c12c91729543387c4d088c30e3e1cd439786db0d9e1b1c184830b00b6087c0f98dc507560d24129814d1925268655089a122c92a8639688f123421cac36c86cf018e07640ea81d11cde34846a180f72326398489e8e550a46140c5505177913e22128b2c72d0e561b6436781d903aa07447378d211a861584730913d1caa148c2818aa4a24312042354a0381e203dc8bb4a01811e44824ffc22f13fb1dbc3e649a18e6a1ccc396872b0db21b3c06380cb01a607640ea81d11cde350c6b8859b0ac24644730913d08d6148c4d084810365230e396872b0db21b3c5088a032352230c0ec81d11cde350c2cd85611402398489e852290eb227443a48c393fe1cbc461871f0e6a1cb436d86c7232a387c1dd91650322007c01980fb043e33cc1858d9b05e627f28b2c7350e6646940d949ff91861cbc4ff872d1406263c0c69164a32b1cac505872f13fe230c6f58277117e23043968a0323420ec46b88e0901c6466c247918d089e46547378e610b7212ec23551a98e5e27fc461872d14061cd439981d5233a350c0b9898f036606c48d291a7829e0eea8d2c0e705a9468e3e680c10ede1e4a8cec72f0e5a467210ec21d004208928d0cd71233f06e4397872d037606f46a18d21011a46724d2c1f1045d1c7e38f9183134946760808190a3370b2c8ccc0c10fda465e44c878aa32b1cbc39680e305961fb43f8875f0ed61e2c3de80c1231a39bc2dc85bf03ca064c8c8818d1a85464e6a18d712322463404287350e661cb42b089a302f606cc0d887af00aa02b43b58471106a114c1e084871c8546460c98195032e33cc662918f80aa02a28c6c72d0e56125c249918b9caa44f473051838e5e033c1d54a05941e1d4450849a58e3e461c39783ab03b207540e88e6f134a324c50291831c3e0ec4704824f04b637148c4d1571b35281639686d90d9e2844501859b0b2e28045028e698a8614724d2d1891ae2350c73787350e66057c0ac8e690b9a33cc0d885c1032a26928c4c73505aa0eea8c3c72f230b031c1d5518384be094c6cd8dc5230301b48abc1f3047528362108e548e3f1cc436b86c722ae1c7c649843f086a180238fd1790d9e1b1c38f83610e451c7e8bc91570e3e196c70f9181141a1d4c508518184a6097c6e28d9b22ff01b40f9823ca2fb10cc6495157a2f21b3c3639156a2f7008c01b821aa2f345a48ba5177a2da350a8bacac10ea62af28b9ce09192645c607582d4a2df1ccc36c86c707f213ca8b6c72f0e5a45ae0468190a2d31d448b3c757157d45960b98d42900f1ba41fa858d09e51dce3b98806a29f453c404516383f207ec3715161828a0d220cec1730339457e449915d913a1fda8adc6eb05ba0c2a8acc7070dca455e1af8724a2ab449401c5153870e04848a94801913e20028a9c6e505be0d9c18551518dd2132c29e858f024613d28a7c89f0fe9453637482df02520c2a444c4c309cd213e44486c28eeb1dd4427856290af0dc4407c85710ba203a8a5c89f109d452639f83b686f71cbc1bd47b18f621fe644a87f8a28f13142b25145871a1d0a8a1c4c109c945060fa9134a27f144c285810a8a430f34290513d811e12941e6846e974f2e9c322865117512e9e5d58647174d44ee16691398f8a44de44c87ec86fb1cbc1c2837ca26b1cbc1be5133818e03242dc51318956075c28985b4a25f0e2c3a1512d905244ae43f87a2a2530e0c16f8308a24f03340688038a24b07d40fb86e2a247023c3958c8b2243129c237511f895e035288ec7030e4d446e3978b948e53155c39451198d0a1d0a88bc6e50e514456395872f171d444e08c820d0071148604784a508cd146e29086d30a3544462e38742a21b320c2b08c8a8b6f023c1e3910c8b6716dc06985b2a21f12842dc510d88f61274233510b8432084401c4861913a2182884c5890e85441e2268568a20b12d425e80d4a20704240c551018dba1b4c11d863ca1ff43fc5de852917c543fe295852d1765134626784d10071) (ReplayFast.packedGroup 6 0x158422c519d811a46728eed13d1c99466e03191e084e303c407b91a91a59002e000800b04e2282270fc073000a04d26bed1dd018122fe3958a0b142222fc34e919a994b03dc8f04a2780c604d24d1c08f093a0352138d1c300da1cd4399872f0e5a1cac19583ab0476032c06981b903b2074401b81eb03e606cc2378271144e354c6978caf1afa37247018dfb032e158414489a2944f018c8d68a2723d6387c1428287194947ae1598d67197634e472c80e3032e126c8cf4a278e6a1ccc0d9872d195635e46968d4f1bb6378c14581970ac2268a138c1d50196289c682400b80da002c0f98271141147a68f280c0a3c3478406051e7911e1e828f2c7a123c7223c3c751e18ed61e428efc50317b147763c982cf0fe71dbc3f951d9a3b234f40e58cf4a3b3070c0e38d1aa397002420451af8cce345a8d6c085010e34b28d0c8990f39467e03191aea32f018c02080df22fb01cc51dc0c1232e1dda005c00b14753426281813a94771cd41dd877180da09c6195823a80171cd4398808b05460004399872d0e560084019803723521dc468480c701a606e40ec80ad015211bc0d884710326002c0ea8270801700cc8d481eb0e6a1cc41518087057228ec031800b22fa34bc7018dfb01ee126c2b0866708ae46b40bd47af90fe1eba8bec25b04b20a1470f8e1102b2320a70fc2b9010e1cb439584950cce2a9c13e87d90ec61e3406080e31a4a15846b5400b9afa34a46a38d951b1e03dc071800a9a131cd43978a0d941a0eaa51dc7350e620a8c3978a2707560cac19d8d0d1a12096467e4a27806646a401b872d0e56034c0ec81d508de342467e8cf51a2e346c14286670ac22a9a138c2711a091dc639a80010ee2283619583ba94131cd41dd48ef8e5e09d451d86991465202e3958a0b14221a645044771806646a401b80210e6a1cc404582a3044e1cbc396872b072a461c1d580ad0152034c0dc81d903aa11c40c9846f07760d3c3b88d091a0a33e468d8cfd19ea345c159808701c6126c2b0828511de466a3b8c7350e620a8c395806304e2202c3338771144d202e15c80871bf6363c6b38e59050a038c24d919a8ee31cbc396872b0cce282c51a8a5d15020b6c37d831d10061dc440583710ac236541428e0284e3353c6e48d2d1bc6376c07182b3010a03dc005c49b0ac2002a000c7350e6209c48e582a3232601b4000808b0e5e1cb43958e1f141a0eac06981d903a208ec7378d43006e11bc730856114be1d4c5314a0d8002472c6cd8deb03de464c189833b1a42018c6b8919f234204d43cf87630ec2021c04591d7141a0134020917d1c852836396872b00320ef42368e6107820f0c5068e42a3af07bc04384870902390c730804d078200628d0c0f101ee46a46a14e1fa3960ec470f8d9b04c2097c8d051bba36e1eda8c9d1cb1b3637148c9824904964686649843d1ce5464e8d091cb1b3637140f680650002022c8dd872f23ae38246f58087056a464c8ec83ab06260ec411787c9111e46943c780d5091e03028eccdeb056a021c03281d903aa39bc690918d01821e3c3b387c9134a0c641d88e1ea327371400091d71c1237ac15a91cb0dae1b6c0fe8d711b3607b404591bb0e621b1c06f8c93009e47640ea81d11a42350c07b9193076210cc70f8e430c0e10f418c8a250bde39ca8c9c0650626464a8edc7cb0ed71dac3d18134a3b301a439786db0db21b5c36783ab01aa0ec424e849f08660d241eb813d224d475e8e582710e6a1cc416082a2a3a70abc032919aa39700041388283052e37ac7048087055a472c0dc81d903aa07447378d211a8635c48c6806301c603048eb8dc52336038c127824d1926387c8e99194a3af472c0dc800104e237ac04382971c120ab40ec8e6f231a075469080631ae2038c060878f0ece1e840e88d4301ee033c0f991d584760c4c09a49a193421f128e9c1591ae2065467951d1838604d28e7c03f00e5473644c87c4a3970004138829723931cd439783ab14070d741dd40019406032c0004a03998a35c406d80830e6a1ccc6f58a030002033c0ec81d503a239bc6908d430366065c07b8063231a467c395919501820ad46e2823b062604d43ce879f0ebe1d8c3db87ab03c205ec0bc859704ee27d2000c2711ae23314141872f07560c4c0008193032e46d46a1400181b6467c04181df0f6e1ee43af87630f3a1e1404d8001000a011401e813519e6324c0a68d2094071cd43988271055237ac6628d7101b6467c04191bb005200cc0f991a91b8a350c03282b5032e470466282711ae200cc8d48d43032e37ac39a8731055207cc6e282b500ca00dc06d919f01061cb439580d303b207542378e6f1a4239848c680f70ac2280a8e3c89b0f5547163b187b903bd470e39a8731054d46ee13887350e620b4c07482a6a36f22644114a0382f603043d5871f91361e32005c17b0f561ebc3b1876b0f1a20d4060800b08a509c638f8deb010e35c48cf8a03018e032c0ec81d503a239bc6908d43231a464407b827101b6037c6628c93009e02b42388481090e39847218561078205ec22991ad8f5e21fc41a427181ee018c043872f0e5a1cac8ca80c104e209cc5c7817916ea1ea42cb875f0f6e07828cac0f700c646b2501cd71232a1cd450191b7077527fe4ff8792940737ac8ca91b114060cec6e282b503e201941898d71233e)) (q (ReplayFast.packedGroup 6 0x3ec703821aa4af1cd416083b6a4ab170427f85930a3a17345f04e07852e06da404c7350d8e1b6c4048363061130fe08c8121031d2026611880915eb29a436386cf0e560d3c1aa835116161c942ad875515e9214644e88509013308c37d82db14d21cac3a8925506e22024406889f112a1fd440282f5063a081c1258245045a30fc3a98c48987f1b1c367872b0ea630fc3918e2f0762381a61fcc3f0cb630ca92acc230e561d4c5844c238e56308c919d2331899308e39589790e5a303453487350d8e1b6c367872f18460d3c1a88725161a15242ad830b17e616cc6128119024216540c78d3c98471cbc1b48e0b241a34c2605c72b189a1cb460586cf0db2164c2cd859717e239a461152538f260302927cd33233a343a8d5c5b3235529a63958a8114d20da492752519a1a4674698483f913a20fa534c72b150229a4927c75114fd29a63958a810d8e1b3c392855b0eaa29a2924c2d905ed48f616c8370a26f11bc71347d78fae44dc16552338eae312a916c2d905e9486e71384951c6148360e883aaa3a7010c03b51ab8b2e34f28cec1cf23394666046872d0e5e46628d4c08d0e5a1cbc01e803f1966337c8ccc0fb0342063a8c7c2db07320dc289dc4870159448e395910d89461aba3ccc79911361de26b7cd2d0cce34e2684d10d18bd16760ba859d1a79282605c82c11411334625180d498af0ab41578d9e957712bc2dc4aa780c6378c6eb82710396342254ac497092648b2545c0e524050b3e07d91a881730b0405c82cf246523be06380cb231d239e47388ef192e065464e48ef8336065c66548e7999a34940cc8ca0817302e4167c72f059e230639580d30d5d1dae182821a859f0d741d540b9859e02e447381b922da00d4046872d233a2304000872b0ed6199c4778a0b893a11ba477cd67037a345a460c0b9059e06e4396872b0e5e2a9c5058a95048a05d446088e782a622fa460c72f0e562a541a783950e6a1b1c36d916d0066007c07d8763061e2a2c405c2d924511d8e1b1821a81730b3c05c81b9055e0194396872b0e5e1d8c5538a0b152a2aec127825118ce05d42ce8c6d191e317c0f8916d04fa00cc00f803501e203ec3ed821f2246315c44785fd19061d9463d83c1009600623b1c2cf03720004157822700ca1cb436b86cf0e561cbc3b58667101622fc8b68033003e0eac1ac821b18ce1d8a45fd21b19ea06ec67c480b859e06e4397923c8ed706e46a781bb037a34b48ce8d048ec7202c508860b0c821a3489e913a859f2304128824f0002089c6b782cf18da23bc3b142cf918209141288d6f117e474c000923f055e01940ac82cf1af233f4668808703e203cc3b586a0859f22fc16780870106239c655835b23550b3e46082511ade22fc000923f055e01941678d0504e204d43d1887f0f22030424a84990ecd0b3e46082511ade474c16780008d4301943c887cb01821a8411b42cf83e20b3a6b7d21d01c610f46b748c1a3a60004157822700ca1cb436b86cf0e56202c50588c10c821a3434e913d23324834071924c917f474c00082af044e1cb436b86cf0e560d8c924880b1416230445f8641241a038c89e924d8cce359a924c245049e09441149249059e31b434bc43d1bcd0b3e1578065010e0b3c34686971afb09f4060871f0fb10b3e04382af00ca35f4167869d0fda09f4925c8990fad492606e921d01c632848d58d46a3a70da455bd167158123be24a849924691d8e03280010566021c060878d0ec61f640f8872d0e561b5c367827d0cce320c91a913d0c2a190455b868d1af91d9e396872b1bb644f46eb475f80ca0acc060878f0ece1f243c5875f0fda1cac8f991d30c1623bc540869305a1491e396872b08d6487c238803d0139491603289a5046a18546eb5243911e1f22920c1351a09319e122824f18cd48fe39781d5247b0cb41d5523b8f7648e6447877aa46b1cb43958c83227a31fa8e7c065049e473a919c0010566002c9179235246e48cc0ea919d1a56352c0dd8153029e31ac66a8061032a46fa919c00b246e48d46809233037a352a91bc0871b3d48d60718d4aa467002c6808063000248bc15980c10f161e3c3af87670f6e1e846cf8d4b2447488c031872d0e5604dc27d81e70b7e16cc6de85030b2a16646d88c0d227a199c6da52318326077a917c72d0e56125424c922d9b6a44f46d8522b80c603048f2813aa44703c407b9222a4530bd48a78370a44f227c40452258c2218547285223a35234aa910c0d30755487e396872b011e44f42358481196d487607180e118c5486e0de81c31a492d4e3958b5716a61a4c5a647f78fee0bd290ccdb50c2a391a90bc89b0f0946668cc82cca42b1cb43958d2b1a72185489e8d36971b1d445c652138be645de361917710bd48463a38c0ca41f015c054520d81c6353a905c89b0fb1478e8f187c8a41301948f951ed895647b289dcdb5190647cc070913aa40f06ec0cb80c1013a48163c588990f05480e045804f01514806397872b17121a345c25121893a44828ffc4950932391a3b7c7c50f9a1d7c3b787771056472a8fec76723f71e3c06051f981821e2c3c7875f0ece1ddc41391cba39601da8fbc0c108121e3c8fac88f104d47ce0f88230a243022c396872b224147c61e191ef8a06103a8f6c72d0a2616f28f5c72d0e56125424c8dfb227a37da8f0c6670786) (q (ReplayFast.packedGroup 6 0x476c4d25257a4622cf415d87850372034c030872b24ce21fc3c887cb045e08d40079256a4d3126c8c65267a4622cf43c2919d03a21b6c3678227069a49a493792671459478e8f18234a4cf034c3959266a4d348c43c2919d03a21b6c3678227069a1cb45114b3d8f0a46740e886db0d9e089c1a681d30372032c030872d0e5e46a46ad8e2b01be01cc3bb877b0efa2264447887f0f3a1eec937813502722cf4078859924d149ce6b3913d1ac549be3de87a30372032c030872d0e5e04d409c80f10b2a49a60c7819303c148c6124926b0f0a018491882bb24d249bc6bc52718e9a0e7a937c1d31bc606e406980c70e560b5435782971bd632ac24d874d010603041cf879124db21fc409526b818e037c06c8d47171a3282934c2bb0f0a05b457881d30372034c030872b0d3621fc3d187bd10260e7c8f78d6b24cf1d34930c6af1ae147be0dc80cb00c21cb439791eea4631e140b68af103a607440dc80d301960184396872f1ab6037c6e7869b10fe1e8c3de91ef826a077c07892608f0b05b457881d303a206e406980cb00c21cb4395923106361e146ad8e2b045608b406f8dcf010e1abc718849b0cce0304713878f227a11bc4478e25077a209c8f751bd818246f40f3523183a21cd41db919d24ba326401e81d31a36498c0e88d0f057633e406f81b900c24994060878d11361d843c588990f6e1ddc3c1816d15e2032c396872f00e608a42259231031d112e8ce8cf901a6032c396872b006a03c407d846f0032332468b844b0336027292ed19d03a6346c93181d11a1e0aec67c80df0372018493280c10f1622643db87772332332401f8073049233f492e8808a4cb021c68252638e5a1cac24984971a2e44f468a478583a2018418d91a91ab6037c03987770ef2226444d878b0f3a1e1492f82b51b9d49860c9818ea4bf07446ad80df03a638ac0dc80610e5a1cac92f8cdf01e604dc2818e25227a389c04484930181497e0e88d5b01be074c71581b901a6032c030872d0e5e466407d8cb3031e020c0c980c10926125c9238e26a4bb064c8ce81b903be33e292dc1b903be351a34dc2b503e2021c39587910f96030411b860b0d361acc8c68e6ea41b1cbc9065259a3ce1eb238fc01901821c7c3b052578182182c24d86b3231949566a1836d1bd548a62378dfa903f223c40f482d902e20b28afd15f2459481690280c0a41f1e3406051b181be352a8d5c193032e20246585183a476077a88ac32b076d1dc60f98770a21f1d4461d4e6980b607cc10d4e0786da05e2694c06101b234a26a0c0df01b2354c6a38809194134a604d8075187f48e43c34c2381ee04d2605c36d04f52f862ca8c18979f021c13d47f7913a1fda5bdd16d01f606da585c08d0e6a1ccc396872f003e016c02b8b5695e302e40c6807106ba29a68ce86db0d9e058416783468fbf018406f81bd03be04d4179d1e70f750636179818d19961cd453487df18bd29a653480b905e634bc132835d1a611f7e0ac83ba85e7063466580b90db61b3c36c82f302b2056c0a68d3b1a4a33d41a383a70fbe34f4574842b0a3d2ba639689df8b6612d42de47df8e661b3c39586d924a90bce05c831314d21cb4367872b0db2317c03082f3074e0ec469891a51a4a097c129826b01be34a46958d4103e60cec11e8cf5117e189c69b81690fbe34f4291850302722f643ce88990f6e2fcc2cb81e68fbf1cb43ef8543221d1f7e39685c90b650bce05c86db0d9e0bcc1ae834685e7063457a8cca831b02e41ae873507761cd4399810d14d2063469883570fbe06c41798d290e5a1cac57485490ab616cc69e880911ce27d44ec859713bd2026045880895d31cd439981b10e5625dc4f988e71013039c14b920e8fbf043439a87330d8e1b3c39586d909ea1c945e7810f036227ca0c6c10d0db61cd4363830b0e560634585875116190636396872b15e22c3436386cf0e4a15242ad8ae90b66166c69e40b9817206345bd88088edb1f7c00c885b0ed92e3614b82d496f70e6439a8395076a1cac1b4923296cf09b43fd87d391061f4a5abc1b7031d202639a80b9072a0ed43958808965b1ccc2e686cf0db214743958d011a9636f46dc84ff0b822f8257ac735159f053c1da49c18d5e34820c6c72b0e5e445405c839516ae1cd41da40b98e561cbc0c6911516322cb457a80b916ce382a05cc72b031a1cbc5968acf1632445457a892714d202e490689c096cf1cac397911516af0da45c649c18e5a1cac3978b75222a1cd439986c70db2332c0d889c1021e2d9c27a854f0a7a46ac5bd40b98e6a1cc41678d31076234bc5ab8d2904060a8c05c4b57859e0ec469791571a56093c0ac8c5e965b1cac397818d16321cd436386db06c60c241858b2d181634ca596c72f0e5624a43968c3e831b308c397818d1c0e48345964b3f85b2080c9144b2d8e5a1cac59b8b570d9e1cbc36c923f0756076469e859b0b2e2cb47348b3e9c0f1cac0c691831c0e2d528c1c72b0ea22d5a703c72b16ae1b1c36787250ab61d5459f4c238e6a0ed4395818d10132d5c3a8836916a906364048735031a0ed4605d183236207440ea8d3119ea0c648ab8d2a831b1cbc0c683ab031a308c0e881d503b2302c69e418d86c62024611924f1a6604c492b8def031a074c7158c0b86d21d44605418d811a1cb43978191031a1cd43998033003e) (ReplayFast.packedGroup 6 0x76c06f80611c4234ac6d480852352329c8cc8193032a335447782831b3e0adc1b68b3d101235d48e5c04103de09ec3ed888f0ef601d28d8d2390fdd46660998d2b01be06e40309198a35304cc69580df037201840cb9199a2760db46cf513b81ee021466681789c4304cc06f81b900c21cd4399831b2332064c0d881b303be01541db87bb111e1dec03a80c7019601040218d851c420a5c89d5199863646a40998d3301ee021409881db01be06e406980cb00c21cb439591b100ea1ddc44c875d0f3a006409b83bd09f611bc2d98e270b7e46628d8c0c7019600ec01e8043196638bc7105199826634cc04280df0372018403a87770ef62264447875d0f7600640f083c1233238828d4c1f11b9d466606380cb032a065c66f8cb300aa38be24380aa999b1cb43d687ab111e226c3d087b9026e208e0f084fb0b7e16ca3c2c0df049e0abc8b2469b8c161aca225c1b901a61cac6e481f1056a030411b91eb0c161acc704423381be06e406980610e56459403982b5057a001c119860b0d6637aa121c06100e904ce0e9844b026646c46de413381a61cac121869b239604ca34dc087010602246558273a242376a099c1d1037201841398dcf1a9e037c34d813301811a6e069872b057e1abc6f541338d36353c06f81330f0909ce41181330d3607440dc806104e600148d48135056e47a2139c823048604cc34d81d10372034c06780cb00c21cb4395872f04e6063c019803501e211bc09a87a310fe1e4441480c1056e0ae411e8e271c62182c31991f11c49208e06c882296170adc1568dee84e707440dc80d300c21cac13988231616030415b82b90d5e38c2585c1330d3606e4030878b0f1e226444787b70f4204d407991ef19424664666482382da2bc4069872b01be328489092711acd09ce0c9816d15e207440dc80610e6a1ccc04880d9036e34a41418273051203043c588990f6e496c1da81f316161daa121c1330d36074c0e881b900c238ac6b58de301be021c15b824301821e163c5878f1132223c3db87a123dd090e0e980d30e5a1cac9338e59227a393424c86af1cdd04ce34d844b03a607440dc80d3019e032c030872d0e560c4c7178dbd1c5635ac06f8de3010e0adc8ed8d95008207bc3c2919700e61ddc44c88230eba499c72c913d08de393401b83bd0486006430581330815499e069872b092212547268e6f1cdb18cc35947859c5e074c189844b1b7a476c6ca8de302da2bc406980cf01961cb43958263047639b401b878508de39bc92ec6671cb138be2258e2f2363367c2258a9503a236a48d8816d15e206e406980610e56021c15b80c10f1e223c413925d1b6a199c3578dc4a4cb018492fc04300e949762258a950d36034c06580610e5a1cac89e846f24ce36c254ac72d0e562a52717c0d30e5638bc8e5c49b0d5e4632717c69b03a201848e58823104e20a444c888f10fe1e0c3bb878f0f464994020925d1ab6373c92f80df057201cc71882630f0a38ba92ed2650082472c413888f0f1e208c44c87770372018493a8d4f01be01cc131925d1bce02243c280c124ef0afc6f55275a396209c447878f02da2bc40dc80d300c21cac04382b70182037c92e92718cce4982932d1cb104e223c3c7831303a206e403091db24ca36146a38087056e037c060526f81a6032c030872d0e56363c89e846f1b16499e1de8503080d49968ed8d78a397472c92ec31303a206e406980cf01960184396872b0e5e08ec0198037031e11bc0c98d671c4e376c06f8087056e46fa8e5c3130d3605b457881d10372033c03080892396199c6e78d4f057e476c6bc919704c609046f3860b0c4e47c46eb51db819e455a8e5c3130d36033c03091cb23b6497430591f1231218cc8ab8d8aa3130c4c0679188a4bb034c067872b04861acc0f98d9aa3b7022434d81d10372034c395925d0d660224030860b23e218cc7128d6323b6375a92ece311ae237ac8edc2b7232d472e0678061047609040f9860b23e2394472a8d9b0c4e098c7394e518c661e146c582631ca11a6e225816d15e2074c0e8919d037201846808cf91a1e346c06f92631a0a021c15b80c10f161e3c44c888f0eee209c8ed831324ba345c3338d210d36472a92ec0d3019e032c030872d0e5644f42378d15006e0ef4121860b0811495e305823ca397034c030872b0d6618cc30591cb1a29476e8ce81d31a36498c0e88d0f1a0a0adc67c80df0372018404380c10f2221fc40980d30e56270468fc1b924e11e16069872b0c461aca34dd19d08963404682816d15e2034c06780cb0e5a1cac8ab823b048233f401b826308de347c68b86230cce3482225c16d15e2074c0e8919d0372034c06580610e5a1b6c367872b0e5e089c1a687850d3633e46878d1b01be0aec93191db24ca49740608c990f161e343c7803d1132226c44787830ec21f2468281f1089608dc0c7860b03261acc04d8d2104ea1d3458f51db83a22cf639a83b68d3701c48ed869b01be48746a9469ba3b61e140b68af103a606e40698061167a093c6a98dc90d3621fc3d187bd23dd2cf63c281b9167a0aec8b25231934a353a8b2c0611c3e216c3e6822f0026001c8b251db8f0a074c0dc806124622cf415d91db24ae387c42d87cd134a378a70fc0610efe1e9470f51dba4622cf415d87850372018406f80d9194246646668d4f01e6)))) (q (q (ReplayFast.packedGroup 6 0x75422581330e5a1cac66a8dbd1c5634f46f1836d1c76125424c91dd1cb138ee6f181f1026634f404281b901a6032c030872d0e5603043c6878f1136223c3ec88270502199c72c913d08de39341de8e3a99ab126c6ba81330372034c06580610e5a1cac66a8af1235a34b46b780c10cce44f4237878f242a34dc1de888f1b5b209c2044cd599aa353c24d8d750372018404280c10f1e223c4138cd51b5a1e4443f8859045207548ca8dcf0e9a468c2b08ddaa34706e42d085c11bae46662138ddea32b126c6ba81b900c20214060878f111e209c66a8dad0f2221fc42c822903aa1b5c36784050c8246546d48db50e9a15842e185a0a32b185489cc72d1b9e376c3a68561181136b606980cb00c21cb4395844308de0ef46cf8e3b0ecd335624d8d750372018404280c10f2221fc409878f111e209c3c588990f0608a40ea80d301961cb43958cd5227a11ac2378471077a0f1c8909139194e465465b8197248d329e0428dad194e010c0cb809ca32b018471d513980c2352c6b18e3b8c2a102266ac1b90e5a1cac70a8cd51c4d38563a6836d07391e4e396872b0e5e1e4c6ad4dff8cce2dd26bac22903aa112c099872d0e561cbc06f80d91a4a356c6b58d71194244846a787939ace0db4333856116e908a611487931a0927068d182308f2708a4069872b138208a468082b50896346c931813319ea1cb439587931a2e33562b0866724211e4e0998cf5010a06e406980cb00c21cb4395913d08de34541de86150812209c447878f0182037c67c444b845204cc36d86cf0e561cbc0ec81d7069a343c67a8d01089634141b688c11a421e4c1168b1f0d322c623c9c22903ae3404460813319ea07646878d0506da1e4c04282bb19f2037c0dc80610e5e37fc66a8d75171137fe690872d0dae1b3c395872f05022e143ec8641113644f43c68d17092a03026bac1d704522304690813319ea07646878d0506da1cbc66a868d170d335639686d70d9e1cac69086410cce44f468b444b8452075c6808793026633d404281d91a1e0aec67c80df0372034c030872d0e56112c118860b0d66348430a8d15227a345c24a80c10f1a226c3ec8d0506da199c140479383e23412225c1d7045233e406f813319ea021468081d91a1e0aec0dc80610f9a216c3c980c10f92223c40887db01a61cac68281f106da0e74140869d138108a60dc80610db61b3c0988229089633541ca82bb06360d346ff8e1524621f244478d4f102235d2710c72d0e56125424c92729c2b04cc6924dff82663494124824f06360aec0dc80d300c21cac39780851aa649ac6a781f106da2c7c1cd88111026223c43f87c90d4208dc34d8d7099ab08a466a8d5a9be7199c6e74d3ba2720b4266ac2291a6235ac2258d3b19aa0ad46a74cd58266349404281b901a61cac66a83191aae0ec46a980e124c2354c24d875f1a9d34ee129824f1aae0ec46a94d3183b2356a443c89d110e1b0a66ac061037248c43e6885b0f4a308a54ac28304f51fb628e84270a45112e6a582298372018406f8cd503b208a46de8a95118237146cf9237057203043c5878f1132223c3db87a1244508ce39586ae8453076406f81330372034c06580610e5a1cac119844b0fda1eec3de888f10fe1d943bd87a10f2234c4039824f045608a46978e03010a03dc060801909260ef49144d3181be06e406980610006001401e813719ba093c1158e030182140c249921f1bf5337606f8ccb80c201ea3f6c44b0466037c0dc806103be064c665879d0f46226443f87770fda1e443e58cdd00e600ec0018007007a010c69881b901a6031c065872b055e0b2c16880c104620a0c34a80a90d5e3312698c0c7019632bc7178df299bb037c09981b900c2093c1158d2f010a03048f591231c11332e0dc80df03be079c39a844b077607640998ccb049e34bc70181950b8233740ae8dfe999706e406f81df0326079c710873508960eec0ec8133018e032c0308ccb01ee065c70a81370fde34c44478cbf1b2a1dec02b80ab00e6010c2438e3a999734f42e08d311a7604dc079815d1995388622580df026606e4030824919621ddc3bd8899111e1e743dd87ef03ce077c70a8d2f055e0b2c1428d2c9c2b064c0ec81b901ee06540cb81371a62380c65f8ceb055e0b2c14188ee9a631cb42ca859914c5112e119831903b2037c09981b900c20ec46988e1701ee112c6c08cb10eee22643ce81370a0613fc70784271c29112e0998d31010a037c0dc80d3019601848d58dcb03be465415a87bd018221fc24984970f12491c708423381be04cc0dc8785046634bc69682b522ca094c1d88d30846706e43c280df00c2021407b8c230fbe1e743d18193032e226443f87770f221f2c658844b076208ca658c06104920104039423381be06e41198cb104a632ac15a91648467202411982531b01335606f81330372018466a8e210f0a46646998def01ee308c3ef879d0326065c44c8cb30eee01d440480411b0946667108cd502621b6c367834d0266034c39686d70e5646645788d2d0d5e350c6b78667227a48543208b510d1a2d3a8ccc1b901be0aec06980610e5a1cac04280f718461f7c3d187a110fe223c3c8881101820e6c357836d02e637ac347cb370d1e2ce2710ccd5026606e40308d2b1b52308c3d0888f1022367c15b8d7586da0e6a66ac1310266) (q (ReplayFast.packedGroup 6 0x38bc27d85b30b7e079a64cccc91932202492b4a958326358c0ca819719ca32dc40488ef152a362a6f3c133045246b40dc806101821e3c44787a10f1622643db816f23ba033c6eb8d4f1a0a49844048c231af20c4c8cb82630482189c6f34d85832605bc8ee8133045246b40dc80d30e561acc7368d631a2a375c7128197056e32dc4048e51232e362a675c16f026608a48d681b900c22ddc8f08d8503b6230400082b901821e2c44c87b719d6462c0ef8d6aa31733ac114816f16ee04cc6c281db1182000415c91e1235a06e4396872b0ac2462c89e8d67233e345a8c5c16f026646b40dc8d63233e3452675c133045246b40b791e1037201845bb8d8503b6230400082b901821e3444d87d90e5a1cac0c98173231633ac726518b82e6064c0998229235a47740b791e1037201845bb8d8503b6230400082b901821e3c44788270f1a226c3ec872d0e5615848c5913d1ace345c0ca819719ce32ec40488ef050649ba8c5c56101a6358c7238dd3832e487a6c2c22902de47845bb8133235a06e4030872d0e5607546c2836d056e03048c5878d11361eac3ec88c102f2004c1408dd31c9a39bc89e925c9ba704cc8d681b900c203043c8887f102605bc6e951e181a61cb4395823324d2393493391eaa317064c0b78b7703aa361415b836d026646b40dc80610e5a1cac060878d0f22226c43f87d9102623048c58e4d1cde33ae6b5913d032a065c72c8ceb197e199c477828304fd462e6c282b706da374e2b08d950e9a0e726cac72d0e56462a6c2c72d0e563894715913d0ac2389a5bbc7670ac2378a0b7c133235a06e403088c1245205bc6a18d2d24fa0ae4060416f9ba62304396872b0e5e05bc6c28b7516ee07646e78e312506199c7134b778e5a05bc395872f1b0a2dd45bc91e1118204cc0ed80010d1a2dda6c2c16f23c2374c0dc80611b0a36540ec8d312276343a6cad1e12452230409991ad037201840ed80011b2a030415c928701ee34126cacd8524fe03dc9424d85a3c248a446081711b0a07649438d9482df05bc8f08dd32452230409991ad03720184946928f01824a2c202872d0d9e1cac36c852303b64a04000528f826646b40dc80610f161e3444c889b0eee1eac0bd800500e94a360b791e11ba648a44608133235a06e4030817724fe0304943928b83b24a266e782b91c614a1e09981b901a6032c030872d0e56076c00082b91a0a378c28185611c5e376c3d1846f10fe0ef44148406904746a44118e2ea4ff1e3c44787a10f1622643db91e11ba606e40ef927ea50b4784914822901a6033c065872d0e56346c2b092471a2d47866e99229118204cc8d681b900c204c40ea91a91b9e38c415c80c10f1a226c418928323c2389a941c133045246b491481b900c2374c4608e311b9e0ae406080d3019e032c396872b248d05be0b9816f1b0a07644608d8500020754202872d0d9e1cac36c85231b2a4a0615c8d051bc6140c5ec869f17b936566c281d523ba0ec40c98dd3245204cc8d681b900c203043c5878f1132223c3bb87a124fe065c67e8e2f0a06385c65f88091b2a343612f919699fb01846868c99101233f4020825f00e549fe0dc8061242233e489bc503026d36160c98dd3245223048ee8133235a06e40308dcf1c62356c15c8195032e030466f8cb30f1a2024477889b1b0a0a0c3b087d9226d49be09991ad04f609fc0f78d9b1b2a199c937527da452230411480d3019e032c396872b24ea491e923846ea4f711c423552779a9e065466c52579a0a326467e88ef152b07bc54a4e2f80c204da6e9c133235a48a40dc80611182496c060878b11321edc92b927524ee376c6a7926124c60f0c3c6889b10621d843c5889910361ddc91491dd026646b406380cb00c2064c0ca880919b235e402a80411c5e02ac6e9847108a60f9403b81710402006293bc8c124ae49d409991ad245206e4030925b01821e3444d87d906da49dc13d828324f549de460925724ea0db40998229235a48a40dc806124b603043c8887f1026033c0f5925b24ee08ea93dd1dd24f3031c16a527786260e6a93ac13324e72bc4938cd6f1a8549ae33384589c5f031c0658e2ea4c706e40ef52619a9e04cc69681b91956497e0cb81dea4b70adc93b5257a45223040998229235a06e406980cf01960184396872b08de496c6f582bf24ad496e9148133045246b40dc80cf00c20adc92bc0c1248f1e3c4478827077a00dc0309257081148de92f8d34a453230420281330372018424c849723b6350c6f580011cde448471881d7198a0db46b88d21032e44ea911c4fb242b03dc09b52119a6235aa8ffc6670e922e3a736c72b1cd947e615b836d002a005c0bf8451050147be03091f8a3d744f472c51379b9e04cc8d680d301960184396872b008207bc00c827d077a199c89b51dd8452034c39a872b0d5e002c1db51dba3fe39542488e60a35338ac0eb8d0ea3471e2c060477b8ef6223c8cac7ef05a1463658582b11b9d08a6069872b0d5e08a26bad1ad1a5a07c44e0444ba27a3892114c22903aa112c66accd5057a0afc6d44cd59b8a0aec718444b9aea08a40ea844b19aa37146b88e311cde37ac0998d43010a06e4030918d01821e3444d87d90f56034c06380cb0e5a1cac1b681f104f60a0c8c8817902fa00142b08e6108d611c49038e3ba242331266acd750452) (ReplayFast.packedGroup 6 0x3dc28187df245605cc5b6869f16e132660008e30954f204c395872d0ed644f48919269038e02140308deb1b3e373c15e822923fa1f243d082bd02661cbc1d58313248a2a9c1298d05247e372a3b3d1210ecd2d7e0308dc51c12390c12791d290271dac047912324d2071c04280610e5a1cac114881300da2ddc92d80c1093a491a114c0d90451204e89188131bd527fe01e809e90271d348919269010a071c1ca8cd500c203043c588990f061b3c395872d0ed644f436b8641011e1cbc5bb8d9f0c2a2e240b98229093a00f493d809c8ed7448c2b08e611bb60ae493481c7010a01843b580c101be359a3b5d1230ac239846ed82b9038e04cc030872f0f1e223c3d087c910261dac71348138f2221fc40989ff1cc12a5673086d70d9e1cbc54a4af5849e1d7a54ac64124322e224ffc2b9038e38523b5c3ab062627fc3b58db493ff01844d28253049e38441d88dfa8f2712a4119476d837635aa3b5c33b184623ba3b3c0e101b232ba3b2c0611b591a4601580d482ef07c412989ff018105be04780d482671cac069813302de03640bb8c9d22421abc93a445789f604da223ce6f0a063482139d121197d08a66f18cab0ac209ca0bbc16f01c2037c0388d530452358c0bb83b103aa109c0b4417782de037c06c8ca12242359c6a788c11ae2199c396872b0e5e356c0bb836d07822dd46af8449090e2d8a114c16f01be036465091211ace353c4608d710cce1cb4367872b0db210141e18177072a07540ec921119f2148c2b091de82ef05bc06f80d9194244846b382291a9e23046b8866701c2354c05a8133235a033c39a87330db61b3c6ad879306da35ac0eb8cf901ee05dc6a08d47036207cc14b805722ae1dac1a3417780c201040f7876d050105be114813301a61cb4395816f02ee34dc89e8e6d24e909c61b6817e82ef05dc0b78133045246b40dc80d300c21cb4395872f04e207640eb88231182111c64c913d08ae1a443d5889b0f1a0304710921b06da2de45ba8ccd0d3a35c2348c17b02fa03dc1b68d0e88af034c114816f03b2208c09991ad037201846728d850181111e460827103ae07640bb816f026608a48d681b901a60184396872b0e5e064c22b86910ece44f4710921b01ee0db45bc8b7502fe1a743d68d711b2a223c0cb84470eca1e846628c2316be475c8c447679ac6374c8ed46918326115c46080d3045205bc13881d91046075c0bb91dd026646b40dc80c700c21cb439580c10f161e3444c889b0eee1eac3ec88311a621a4489e876701ee05fc1b68e27232249aa3b3cd0f1a2e47e493546919c4a0db454a44579182034c114816f04e2076441181d719ca379a138c17702de04cc11491ad0372034c4608af51046075400082b91a9e3414138845702f647143d5445784522bd446080d302de208c00082b91a9e47741d88dcb0ece47840bb8133235a031c06580610e5a064c93b81971956202402a8d790156010412f847100e61ddc44c882f08ae1a4434f8c1095eb230411491dd02de47840bb8133235a06e4030872d0e5603043c6889b0f5620c457a83b103aa000467e817b002a03dc68a8d05227a49ac68b4cfd8e561cb48c5913d23ba44ec09991ad03720184060878d113620c43c588990eee05dc67e8d67233249aa67ec72b0e5a44f40c98133235a06e403080c10f1a226c418878b11321ddc0bb91dd032e33f48cc926b1c2232ec4048d0d1b1d46660309191801201d28c5c19302de477409991ad0372358c68a8e0f032e32dc4048d0d1b1544ee0c98133235a06e46a78d051b96065c65588091a1a35e257ac78d113620c43ec87ab235a06e4396872b03b62bd40be817b002a32cc1b68e251c6244f49358e2699671e4443f88591b9e375c6a78de31bd61d342d085c123312bd60dc80c701961cb4395819315ea34c489d8e251ab644f40ca81971c4e337c659866700aa115c23880aaa2771cb4395872f06da2a545bc8b75227a39463a6925c9a6335c4718919106da0a0c0bf801304f52bd657a92768f2b1e540604ceb86da1cac39791fe91df346c2b08d1682ef05bc11481b901a61cb43958ceb03b2075c477882302ee381c64c913d1cda486c1b68e21199a34c2710cd21092a345a666c061227532660eb81d902de04cc8d681b900c2358c68a8c9901ee3332703cdd71cda3392411c823056e0ae47128e6d1c61208e6e78dd71cda496a0bbc8ef19d6075c0ec816f026608a48d681b901a60184396872b01821e3444d87ab0fb2326489e8e6d1b0a05dc0bc801301ee0a048d78d2082ef33ac4778d850f1e223c3d0878b11321edc0ec859303721cb40bb836d1046356a6c2c78b11321edc9318d4e993334546eb8e2501ee381a477cc99118223bc698ce211ae123be0b78ce5017e05cc0c991dd026646b406980c700c206540cb8d31092a487c6738cbb101223bc6c78283239534c60cb80bf02e205cc395872f1b2a4644662844f088a0a0c14b8b6304fe366c8eb87db111e1d92672c767092a37aa64ccceb03ae07646c28c991993496c9444c9999d607640eb8d8502e6064c0b791dd026646b40dc80c701960184396872b01821e2c3c6878f1132226c44787b70f561f6441887a11bce2a5489e8c991ae234c46b391f90cce115413f847101320a0c0578ca0993305c40b9819303ae477409991ad03721cb40ca81971932))) (q (ReplayFast.packedGroup 6 0x1cb43978dfb9bf618545b98c0906da380e3a68de29bf708a4396872f1cde37ac3a5c36d0e962de26a3c8251a83226c418446b811e11aa672c0c10f1622643bb8077000e27022d2c74d0b49283611489298e5a1cbc7268e550e9a2de41b68dd6924f1014203840d077a0f0c6c292191cc108a60998229124e24a406b80df01c203646ad8d531942022c1d884a11a8124a609987350e5e351c7018a0d1c06351c4948ce5124e1cb43958e251bde44f4736918d243637ea701cd470e5a08a40998ce50b7201c43978e0307620eac19d85c902d1380e67289291a8e08cc0998691124e486c70a4d479a8e380c7184e3b8f6e079a71ac0f71c5d380e6a3872d045204cc67285bd0db61b3c39783ab076245826a3cd470d1224a4493872d0e563894701913d2435351e4938d47193138c609991c89c2b208c6fd4e098a86147a701ccd51bf724a4114872d026633942de84fb124e02140308e2523da343c07b81c3146703048f28136925308a4396813319ca16f427d8927010a01844948a332246326400584991bde356c15981bb1ba703043c5878f1132223c3bb882700ea00242034a339252101467289270452021403086d70d9e1cbc6a38c990c8212645c48b63104e223c3c780c1037605d46a98d4b0c2a093c5194d4799ca08ca494c4050e5a08a40998ce50b7216f4493808500c21b3c39786d912521a441198c9923b6363c15c8df70182374c6a38e269bef05b439781bb117e356c6f3c33b0755374e1e1806d09f604cc030878f111e209c207860b047a00bc6d6c0ef16bd363e39685b90b7a1b3c39786d91b9e351e2e483ab0676147a494cce5124e08a4042813300c208cc64c84991a8e2e24413888f0f1e03040dd89290d22359a494c92719ca08cc64c8499010a351c03082291712209c447878f018205d40dd84431252353a5c4c499080a1cb409985bd09f601845c483bd0786361490c840c9b0b1cb43958d5f811e11ba6a3c2b9057a367a6a0d1a501a92e2624c8b889a6329e453e8699150933366b387df1a2d2e1e3979201170d2d8e15982bd1b45249e11481330db61b3c395872f072a249c06b80df01b2353c1b68ca101162d8c2508b5f243e359c6b18d4b23da08cc1a68cf91ae2329618d8b8b8cce2c625b1c92701be0364650808b1a9e0db406b813319ca2d7c890892896bf01b406a4929880a1b5c367872b0e5e08cc3208d671ae2352c333875e924f249c047872d0e5633341144927838a08a409980610e5a2e2c24785bd0b7213ec2df8ca5124e391c8f68d1701ee04dc3ce88990f6e079c6b3492784522d7c5c5872d0266123c2dc836d0e561cbc222844f16c6249c49484bb01a93296202912323b52e2e5af82b7038a08a4042813300c21cb4060878f111e1e846528d3119d6391c8f684ab1716345a698cca516be0adc04281c500c203043c7888f0f4208a467e82331a1b1cb40998cfd0b7a13ec03092151caa47b46904273838a02141394cfd895612bc72a4ca596be0adc04281c500c203043c7888f104e08a4099872d194a33ac67285bd09f6101c20683bf0c1e38d42188e5c99cb12841144ca5994a448c7304ca596be0adc04281c500c203043c7888f104e1e3444d87d90f5608a48fc8ca496bf08a45af808f0e5a1cac666c4a7026616e4657c4b708d52d7e114859d16be32bc24c8ce4995f2d7c15f81c50452021409980610e5a03043c7888f104e1e846ed8ca71bae47b42558b8b1a09329e1e18ca589422e2609980610e5a2e2264ec13300c21cb46d891ed095634045c5d2230b792e262de84fb080d2dde2558b7181de03525afc2290b3a37aa57ac31b22c91676257823284e703dc18d922a84531cb439591230452167489e8e4d16be09cc3b38e2b0eda05de73782b90932021409980610e5e03043c7888f0f4205dc6de83ab06260cec6118d1a82ef0ae424c808500c207c40bb861515ea27023b3c273010a07143b3427381b209ca3b3ce6f05721cac396913d1c9a1264047806101821e2c44c87831026380c890849d0ece32fa5b6c69917152d7e1148de295eb093c701459d8452167406f8d6a946b183c5c2476b9b7a39bc36b86cf0e561cbc72686410ebf18545c2459da24608a47378e59092a02140b6813300c21cbc3b58e2b1bc60ae4333859d1b7a0eac189833b23b23294477459da24608a47378de3057202140b6872b0e5e05dc701824f15021d7c2ce8a3482ef021409980610e5e0eac6b58313076206ec0bb8e168ed7448c1148e6f19d6378a114c76b15ea08a23b3c2870ecd2bd6036872b0e5a023c099849d08d62a9e25c80d48ecf49ec4ff42298ed604cc11487658d221d9a114c22922462a9c64c82b90e561cb43b5913d011e49a40e3808500c203043c5878f1132223c3c18b5f15ea44842db849d08d611bc23883bd0eca18546538d4a95eb32646d88af51bed2d7e409876a8d23023c396872b0d212a9e89186cf0e561cb43b5913d0dae190411481c7010a1cbc1b68aa70e9a2e245c7868b17252a9e55380d91c752a9e6e281f1056e1cac396808f24d20184060878b0f1a226444d87770fb209ec4098e0916be0a1c1e38cc5090611b2409c72b0e5a023c0998691893a03bc348846e84531cac396876b227a448c93481c7010a04cc367872f0db2204c64c8aa716ee373c1d5822906260cec68285231a9e) (q (ReplayFast.packedGroup 6 0x253e30a8c06910f21ac114817701be1cb4395872f06da2dd4443913d249a24a60bb80df224635c2443c72f0e5a08a4435836d22461b5c367864116e6448c39682290e561cbc5ba8b790d3205dc06f8d7090d705dc06f8d4e90631cb436b86cf080a18543208e03181105de0bb8e3102ee2cf2411c36d06362c523ecc88710d51eae3a6861518111d9e66a8b63232505f662b82b51b4505de11481330e5a1cac0be806d02ee123c3b38e0704661eac64c80ef01aa256c34e89528f5749a411481330e5a1cbc3d5836d1252248c5bb4767891e1014348823323b505de0be813302ee07146fb417782fa01b4114816d02661cd4399872d0e561cbc0bb876707560c4c19d87d90466000441180ef0d22035404589530366199c4578d67032e32ea411c1331a9e341407780f701aa1f7c045819719551f66042806104e2170c15c80c10f1e223c3d0849f194d1d9e0bb817d00da08a4042813300c21e34119882301821e3c44787a1106225443b387d8906332640778691129d1d9e396872f0ecd1f663968deb0fb2373a3c6c4a1094609c42e1878d0e961eaa3c6c49f1c491d2e396872f06da1d345bc45c38946127c72a4271893e375a0bbc17d04520214099872d0e5e1014138839507560c4c19d878d046600043a580f70b8605dc2de8d8f09f60ae4915478d84e205f4099872f07560cec1898229094600043a585c3094205da34fc69f0181170e20286cf0db2164c29185c28e9709c40be81330e5e0eac19d8229010a018468286910572345c0608b890d3f35043c645c3810a1cb439580f70a062f645ee869f245509c61148085026601843a58233199203043c6889b106232bc138808500c205f43a5823319920304036822902661cb439785c30ecf0db44918b708e970214030874b094633240608767094238aa3b3c78d113620c425184a10ecd1d2e1148085026601842518cc901821e3444d88310e9632be6e78c990d222e24713474b810a018406082290e5a1cbc3a585c38f2221fc42c82291bd61d342d085c31a9d2546036822902661cb4395872f0f5616f4686869112a20db45ba89230cce2ddc723495189f601846eb8513242a34123d5c72d0e561cbc7268de31cde44f41b68dff1cb109c63c7888f104e1e3444d88310f5608a4042813300c21cb43b385bd09f61a442038951002a09c23b3c229010a39bc6f1876717123962653cc231a29327617981e697130f0c935417782ee378a4a8c78f111e209c6538dda8edb07140e38e2a80f701843bb807a82fb04cc36d86cf0e5e05f41d583b106921db42d2c5a5000249a424a869123b647b472c476d82fa04cc1d891a504521cb4395876d12a203bc348823301aa36d400089530cce367a4a8c76d02fa1cbc09983b1234a1b3c36d83ab069208a439686d7046600045c481bb089616f428980ef1ac6190406a861512a12e260be82290eda08cc000813307624694042872d0e562e2464e8e0f227a03bc70880d512a6199c6e54b898eda05f409983b1234a08a439686d70d9e101411980010c8218544a88b708edb1db4250844a8edb05f42518001076202143b68b89193a127c6d84c9d82661cbc1d5831300c20af406089598f161e3c44c888f0eee1f244ac4b89893e383a4acc06117111db60be84a3000204cc3b686911b6a0f0c4ac82b91b3d1db6251817d0eda00025c4c25300e6001c1174a0d82661cbc1d58313076201846ab8253246125660be84a3000208a4042806101821e3444d883124d6367a3b6c13302fa1cbc1d583130762021403082bd0c2a0304347878b04a6092444c8d571b021edc8d581de8d1f478c060444b838e1db20bec22902661cb4395817d01de1a3c24782332436249c225468f82fa03bc114808502660184396868f1c56356c25081bb046616f466a892709f60304712878f23da223c68787a11c691a3e0be80ef045204cc396872b038e1a3c1198c99124e3894037913d129f389c06a872d0e5637cc4a94927993236a439686d70d9e101430a8641129e254406a468f82fa36a40428061093a127c2518e271c4a335464c83c30c2a47da0bec22902661cb436d86cf0e5607140be848f124e16e42ce85bf12b224a489e91ed069a3884506922f06361a3a506cd0d0f3a35c444c8e3a92531cb424781330b721cac49449598e5a123c09985b90e561014494d1db011e32ba493c72d0e5616949348e6f093212548f589288b4b123c119417d838a0214030817d0942167466a80c10f1e223c41387a10b4a2e2464e817d0942071404280610266167466a80c10f1e223c41387a10b4a2e243c588990f6e1ddc39685b90b7e16f427d8273124e47b40f38cf8924f358c0f08cb10326065c6c58809196d169639681330b7a13ec03089271a1905f611481330e5a1694119817d1b7a37143a680ef12b2256c06a417d8b4a08cc66a82290e5a1cac3978a0d080a44f40be8d9506da2dd47288b789b2b378c037822902661cb43ecc74d12b62dc20bec1c5010a0184060878d113620c43ec87ab04521cb43978deb1b2a03bc1b681f123f2114c491817d04f611c404c8193050602bc6624a0d84521cb436b86cf0e5e19046fd89288b4b128c66a85a5093e28322d2c1c5010a0184060879110fe2164114872d0dae1b3c20286411c2a36f46e2874d0b4a302427e860f1b7210e46e04e158452) (ReplayFast.packedGroup 6 0x646891813302ee128424f843d0322389c72c8e6106da1d3454a4191832238ac737836d0cce1daa0c8c6cf0dae19042b0878d02fa25443338c9882fb1cb4397836d0e962dcc6e286131ce505de03a872d0dae1b3c395872f18d631dc6418c9306da199c5ba8d0923da19043af8c7e8267376c8918deb092a367c032807518da03ac6968077235a1cd4399872d0dae1b3c6a7813302ee030406d8cab0116013c21e842b0c72489489c8de30b7212dc8dc80aa82ef37ac24a8d9f00ca1cb43c7888f104e05dc8f685bd1bae13ec1e18929081d05de6f584951b3e373c6f18561106232ca099cdeb0dae1b3c13884a1093e24a46f18641227101de03b82b7056a36a203bc8871b9d01d6397813300ea01dc0bb83ab06260cec0c88457117e05f4253886a832301d4223817780ea05dc718417d8e5a1cbc0468133032203c48da8193233a01dc0be87df039635aa0beccf90382346a0bbc07700ea05dc09986db0d9e1cbc40983ab07620d248ce8d25038234f42ce8b7880ef01d40be846f00ee16943c9800a8b4b04cc348817c88df04cc3b2407782fa023c099872d0e561cbc4098077032200d4237848f09521d9c2d2407782fa204c395872d227a01d40bb80611a5634dc697824f055e01dc00084990c2a35d20bec07502fa111e099872f07560cac3978447026601d41d5807114d1111e8918b7882fb01d436d86cf02fa111c8ce8bdd0f1748342e1c3b10691111e06f81771a4905f603a81330e5a1b6c367872f088e0eac18985c3011a46748da81910692064c07883b102fa28322e1c1771a560af48918d428b4b1cb4397808d0266064407891b50326467403a806107560c4c506808701821e2c3c78899111e1edc3d081df026a33e2223c44708af38c403a444780ea05dc09980610db61b3c39783ab07620c4c1a48131233a494469c8d2b011225642d280c080eb05dc099872d0e561cbc03a8d33011a064401a8bd902ee01d49278d330e5a1cbc0468133032203c401380330b862f745788089088e36a46e789230cce32643ce84570d37018434d80c08f3b123c2488e6d1c491a6e030878f111e1e848ea444782ee01d4927844708af06f46ad44478b8601d46f78177249e34cc396872f011a04cc0c880fb19be2f748e7877711321e743c582af011203c403080c1026e123c24984fb0b7a38aa03ac5c302ee01d44918793088e06fc604919d1a49111e395872d227a023c0bb81330e5e115c2238d3688af1cac396808f02661cbc22b844702ee04cc030872d1a5e33d48d68d4301c21264060878f111e209c24e8d85077a101c27d85030b7a34f222bc17700c2467469791ad1a86038424c80c10f1622643bb849d1b0a0f1c91b4447832200d450540778e5605dc09980610952361401a83c722da34d46978d2b1a5a010c070824f00ee1ddc44c87c50d3647ca03ac17715e2448c5bc919d16ee448c5bc872d0e5e0234099819101f6170c5ee919d24b6111c030807100ea391c6738ddb007e021c65380c1091e49a422b8e58994f01846534075a2462de4396872f011a04cc0c880fb0b862f748ce925b00c201c404480750182123c8ed8493092a39bc22bc5bd0a0a058a03ac17715e201843c588990eee115c333807519b1115e3c588990eee01846798075807e01d2223d1230b8605dc5788b79233a2f745bb8b790e5a1cbc0468133032203ec92d840523b6018422384571bb6339c043803f0182329e3c588990eee01d222bc72d0e5e0234099819101e2467492d817715e201840448b6301821e3c44787a10942115c2de444796f21cb4397808d02660644078919d080a476c0bb8af100c2329c04480c10f1e223c3d08b63195e199c2238136995f018489b8de296c72d8c6904ca780c2376c68b8e59010e140c5194ca181aa315e07481b6981307240df8cf897bb037c0708d52961716f470485b892472c2c8c68dc88b8705dc57881330e5a1cac39791230b8634cc64c808d032200d4491866717b3282c71349239b9e170e89181330b86248c435c7350e661cb4397886a8b87170c068912312464674396872f019a04cc0c8803301e246d40c9823b06261a440bb8af1141a2f643338ccc97b334843ef8d70941b34143ef8d4e924705dc57881331a861a446b745c382ee128457881331246170c13886670d22127c723492382661a440bb8229224633540668af102661cb436d86cf0e5e2de48ce8191069a03c450680df124649346b849238d9e1b5c20286411bc624a44914b7982ee49ca506c48f02ee2bc40308b79010e03043c7888f0f422f643338db5141a345a5ecc0611a4228346e24b79891e01846ed8d9f1a0a022418d80c123ca49025bbc1c91a42345c5b1c6671a09283618d8134925337ac30a8d9e924737ac6cf8d050e9a0c6c5a848878576367a435c08d236a064401380fb1067035407381b68f9346dc3bb42298392073468d919d1a7905de0bb80df01c2354c435817701b2037c05b80b3016a035c11480850266018439786910756359c65083b10626022c8d280d51a9e127c2518d6300022e24419888f0f421f245068d4b0676308c67c486b82ee038406f8d5302ee21ac06f8d5a90d704cc1148177110e1a4443580d70e5a1cac397836d16ea248c5af84a112521d2c92e488782ee037c4438d5a92a336a464c872d0dae1b3c39586411c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d941d8844f0e961a5c6a7476580ee1cbc1d581d90b3b1584891817c88971d9436786db0ed20d242ce844b0e6a1ccc0d9872b029a239c4fa875113e605548ac459d81d601dc36786db0692469439a87330b3a46e4901459d80ee0754075808b01aa013c39a87330db61b5c36c8297029a07f40d8813d007202ac20883e907ad112e03b86cf0db61da41a481d5234a1cd439986d70366112c8f6859d0c82000413886671b3e353c6558dd7032e18544588176889704cc3b286cf0db61da41a4844b0e6a1ccc0d9872d0ed61584457814d11cd1dae066872b0d5e05f2225c07708961d2c6a7444b80ee1d9436786db0ed20d240ea91a5089601dc3b487650e6a1ccc0d9874b0d2f1cb46cf8dcb1956065c4c982550d2d112e075844b011215846de8de3197e019415a819701b647023b2c0770d9e1b6c3b4834903aa469422787650116448c0bb8077000201d4635872d0dae1b3c3958d09045231fc320894e8ecb01d46318c5f0e6a1ccc39581b318a61d940cb8d09116605da3b4c3b100ed1d9603a8c63031a1cd4399872d0e5606cc629819713b11d7e44c87a88e97199c8919192889f01d42274749804e00cc11d446f8106037414580470135115e03a828718d901de39a8077076d04d6079813480ef1cd403b83b4844b10ec0b24077844a01b403b816d0dae1b3c1ae80b90482115c2159123087a18da0bec17d1bc50d3601a8402846702340e98176844b01dc1128e2702da467436d86cf069a02e46e7866722463262112c077233a1b6c367834d2246335439a83b508de1b5c36d822503fa03ac034919d0b4a05b405c808d0db210f43a5804f086610ac1eb803901e21d246da8d17063608ca3a4c5a516c61d24119c1c90dae1b3c31c81350f461e8443f888f0f9620441cf82331b8a37ac6cd8e7304962692119c68d04651d2e39a873105520b52112c46f02b21b1c36b873100a610f4219860106c6023439a87330e5a1cbc110822500660a5c5ab47498636367c3338dc48d232c843a88b228b4b018c0328d0088df05b405c845780ea320c227d1231926199c636407780ee04ca223c037080509ce0f9821e80ef01dc03a9123088e09cc63b4447a24601dc03a8447224601dc139844e88a3106c28f444f80ea324c6758c6c888f09cc641427b8926125473742738e6a0ed403686d70d9e0d7421e842b0c6e0902119c72b0e5e08cc1cc8b6d170d08ce5a7869916a50646255864082fb199c737407780ee2cf2060c791018101de03b8133a24609c203bc07700ea31dc215813280ef04cc03a80770856320a03bc6db0d9e01dc1a69123026610ac0be4077a24604cc03b81d7085601d46498d0919161d2c636413380ee034c11981331c4e32646f981911a1e1b6c367834d1b52034c1198c991c4a185403a8c770dae190439a87330e561cbc4a88b85169a05cc18c89eb1c1605640d8419181a608cc64c8131235215846f9895082671b3c03b80d304661b5c32086db0e5e04cc6da8e612432111c06982331cc2075c72c874d04f62a52099c07701a608cc36786db02660d3422786cf0dae1904395872f02fa064421e82731b62367c6e0836d0cce28d2227c6cf0dae190403a872f192637146908e55087a0c6c739861324aa2c5a099c07701a608cc39a81d70266054c1da4447869a345c18d8b1704f70db46ed4273863611bc1b68d0483231cac397819106da2e2a0bec07518da0db40be422981de127c06a41798eae30420bbc0ef02eb128406a41338d9e1b5c32080750e5a31ac6498c7f1a121eac6454093a40a027a03bc6d70d9e1cac3978077012609c40e281c30eda389c6d48dcf1932343c8f686670c8238944a8861502ea2e12049c0931a66167411440938b3a1db203bd1ad00ea04cc8918271088e05dc03b842b18ed01de36d86cf069a01dc396872b0e5e0db40498db51a2e398403281f101ee0c6c58f8b190e9a1a6472c8237095616f43e684fb10b61e9409d40938db61b3c1a68077080a0db40be80eb0126115c18d8ceb1a41024e1b6872d0e561cbc486890f162a2c64227856116c6199c22880f71b8a39bc67e81f10b7a13ec139813b0f461e8443f888f0ed21f743d6801904f605e401d80930506064c0548cc482ef111c89182710db61b3c099834d00ea1b5c39586d90c8205dc63b8e271b52389464c8d0f0c2a199c4a88b4d0ac20c647158e0b02be147c57441778d9e448c36b8641088e09c436d8133069a1cbc1b681771b6a345c730921906362c5a0bbc447224609c4099817709421cb436786d9161511be395872f063634546908b630ebd115e6758dc482fb01d4395872f18d6316c6528c9282ef05f40bb4447a2461b6c3678133069a01d46368dcf1b3e341418d842b032337ac36b86cf1bae1904494874916a105de36d86cf069a01d4396872f18d6316c63b8d09104504ce099912304e20644223842b02ed111e36786d70c8205dc07587350e661cac39784471c4e36a47128c99124e18543338b8502e646e44f544478d9e1b5c320836d088e36d47238e610c2a2e1a223c36d0d9e1b5c320872d0e561cbc0be85b9087a111c3338b85244a36c43078dc0888f1b3c36b86410e5a1cac3978dc51caa39cc3098b73170a113425b8b6082fb0db4395872f02fa199c5c7874d0ed505f636786d70c8239547378561087a05f2138d2710319) (q (ReplayFast.packedGroup 6 0x31ae0be8ffc98c70c6c18c90d498bf16c4269857498b7073c080818898a71a1424648238ade208a095c05f043e087401b812b0805308e06486b10bc21aba605c10705be0622604c1bf0ed5301e269857f0b4e15d25eec21d0722087410f82e1061529a633d8a689247485c90589228ed30104039462f8bd21da2314c6290c5e1b8a2f5c5eb0dc50f461e883cf0dc52f663098079134208c25c7c04100f1264e14d8992971b214c2b14b8b807a2202117c1ed196226841174b8985ba0c225c3c1d507552e1603581d501a92de61218b77987e02725bac03d04852dce33e867696db176c300443f887e05925b1c5bf0b692d8607782d496af0e9406a4b5581d62e325a9c1d9223d2d4635886af169b178433b4b3d8a72132c4034b37877e101a596c1d902ed2ca633f82a8963f03e40a54b178d461d4c3534b1583aa01ac6684b0ba42e1ee2578c01708112b1e25786b0952b0abc30886b50d4529a62ed86768227026c0898a5d8f361e1a51ac5e10c79288e0ec85bc941b00dc1104a0b826e45cc11b448983521d0a0d5c0e90356122405549ff8b8213fc0f082f3026d27d62f7820a93e7138c08a49eba282086a4ecc313245527062c6874293731d843fa49a5893e107a4c9c48b01592566250841e92a319fc15142a5895a0352150c2a50e7e0a824a7c21b03ee19da494c1df124f1eec91c82429247026c003827c921b077c3dd88efa472332a473c0e901511dce3b986c2918303a424380ac8edb021c14281ef0ed922fe89583cb8efa090a1e4c3cb07921b8a14ec29f053922c60398aa110d522be40087f4913f03841568041050a07bc13e87db247201ca1a5c9fd0efe332a1a1c3430daa0d2a34dc06d0d351db6156876c8127020c049489d80ca2702347c0650d1d1a8615e86a09137036c903476f80ce1dba44cc1bd232d22560929112911f021c605488d85620b42445c0891711220e24991f09103020c6944135837a04d2114c06f045121fe0de8e2e8f0b06f43c2487d810627fa43cc0751a111ca6372872880e70184039407980c201e2117c065045d027e041809e84fb021c13e417b810a05ea0bfc08502fd102e033840a8813019c204409b8106026a22ac08908a9101e0338406881f019c207440d80ce103211bc065046d08c60328230846b019411a413b80c604ea09bc063026d04e6031813888a70224229409d81060272140c08705011166044845884ff021c13f46c78dca1b1a427c895109d21b644a886c900b225440247e3913a1f8a424c88f10911f0e44787c28f37223c3cd485d9132468a3aec8990eb920be44c887c9033226441747ff90321ffa3f5c8190fd51f5640c87d48f6b20643da484390ba210a41cc85d10711ece42e87b290e7220c43c486f910621ba41bc883106d218e44188628ec3227c3b04869913e21ca426c89f10d1205e40b884c9043205c410485b90b62202438c85b10e1216643f8858909721fc42547bd90fe1ef200cc89b0031207644d881c8f83226c3e046c3911a1b0a442c88b0d851d8644286c280331d8400c475d8eba00623b5c0df00c21daa443c36d038a0adc1cd486b81ee018c8e8483187064532413c6e52239119e04784668163022c05840ad811602b2301c6e70c050c36375830c861f1bac187423b80da08ea234c08f08d111b6047846c8ce71cac339423f80da08fa11ec06d04790906036824086f31cbc1bc47218dca1c8227ac6e909e915de39685768cef1cac33b45798e5a15e22bdc72d0af515d63968574829701ac0a540ab811602aa054c08b015102be04580ae8c031b9c30046098dce1822302c6e70c09181e373860689f31ba427c44f78dd213da279c6e909e519d639586748cf31cac33c46718e5619c2185c6eb06150c46375831086131bac18447238dca1c8a393c6e50e4d1c96372872486ff1cbc1bf43778e5e0dda411c08d2205062e046818a831302340c4418f811a063a2bec72d0af904ce2218132902b01d491a48138dd644a23f3c07519251f5e03a8c8a8f9b01d464347c580ea320a3d6c07518fd1eae03a8c7a8f5301d463947a380ea31c23d0c07518d91e7603a8c6a8f2701d4631479180ea316a3c7c07518a51e3603a8c5e8f1701d4647429d853a1d0a3b6c7d704f91dae8c180728ed3179c01c47658cfa1d0a3a5c7fb035f220c3f341ad835e1d040d646c78a8a1c1439046978562038c165459d838a019418d8c22889f1d6c0f3441f80de107a225c757167109c642d8814831b0c648b2417d82fa3f7c18b909c82fb0c6c18a8ff4826701dc36d86cf026646743c54133889604cc0be807707621cbc1d581d50e5a1cac59b818d03b229748918271180e08b421d8b2c84e31b5c3678639085a19020c6c07518b631cc18c8c6a82fb04cc0c680770e5e112c1d581d50b4a07640dc83b100ea1cd439986c70d9e1cac68488ef0ac236f470b8de3056a0c646118b190f4605cc43f89b90f9606c409089a502b62b1c392835716a904ce03b872f08960eac0ec817d0b3a04ca0bec07708960ec439783ab03aa113c13881d90e6a1ccc39686cf0db21a5c0d8815b0a3a448c0008b6302fa199c6cf8dcb1bbe0c6427f8b288d2f0ec439783ab03aa034c396872b10121abc0008b630cce367c6e58d790632091c511427180ee1cbc22583ab0d2e2304138469788961cd439980770366) (ReplayFast.packedGroup 6 0x8ec7a248c59cc21d6459f88c50b1215fc71a4f459e6e3ca418c8f329c6b1d4445e87511c6a05cc4ad4e358ea20c8c065808b005e023411d83ab126a026471a4ee587b63dca442c843110939be35886789cdb3ea47cc81971e2d0f761b48e2107b939863a888fc9cbb152c2794e598be6394643187fa9c9b0b5c17b4901871a2402723c70908a1390e2c3853719e938ee7d181971e1d38d67948f3306363ce2718c75712e938be1028e258ba617ca679ce2504ea032c1d5891b19e538967128e2f032e06647d34e2f9c4a022c78981951e89380e065808f075601da6fbc75712cd2cfe1c6890111fd22b632985f28ec711342b14549811e02342c0876287bb0c8c49683dd0a9222ec0b98957115a15fc4b048ad925a0c8c1ee8549117605cc4ab891f0196023c045808d0af6133445683ab131a0e6470148ad805a00741b1812e8a9315242c58960901b139c405c2f7100b1ffc4224763899a15ea2a4c38d011602340d943dd8a920f741a788e106c62cfc484454987ba247c017808d0ec608ec470854904060d8c484476385060074017876287bb247c47c8e3107b9152680f831b1f850f761c5834f01160d8c4708909101607fc10382a90d0625a2191c0cb115a0f747108549075600b4065814b026202347178dfb1176247c16d8df71c6a0dc4406880519e605347518e3b0646094c4704e3b8df6263271ac02d0196052c047817312ae301c4b0c9610eaa26326fbc08b011a37dc81c4e2f86d238bc45d461b8c361b8a717c14f19e5152671088ad005a032c0a58e2f0a9238d2717c8ad019600b40a58e211c5d323e64782a89c5f38bc71ac91f1c630e644c64e2f86d2383a715c8630be1389e1028d4a9c4b022c0468f35202a066c7cb4e218eae1d444c2491b92360e644bc4e1792b60e6448b4ca78922329a70ac0c305a92b3e3a08ace92bb00bc10f48ff8eb223163ab895c9103220446288fe99e7022c6798e039c063eac0cc8f4899e7022c0468cf29c0f1d4445e4cf39c0e4062481c6eb19e523161ab88c891030d4c1aa88c490fb00f41218c3f10f90f764408e0b07ba22b4098808b011a0e541c68901035a043409089030eb22462481ce150eb2240a70ac6f505b60d4c17b8e11915e0c7a705c38d07692406045808d0b1606ca475c75112410f761c683dc9103022c046814f03590f76456802d0196382c0a591510326022c04681ad03660434090814f029a16442c28e0f1266255c48f893912120f741a888e087bb130c047808b24921ff442184e907b60f744b48a6912ee11347ba8ee5219209d444048ad805a032c0a588eb115a382c708814f1202383c496490191d622b4045808d1c2a06cc2c589009c2b23ac1c688ac9c2323ac456808b011a06b2707c7050e49382e045808d02a206b2475c0cb075623aa704c741077523ae70488eb121f0e241da48eb9c12032c016814b1bf624b448788cb06aa382c47549018eb22492475c9011196007401783b5071623ac10d8203209d382e465808b003a00bc04683b507120e2c48088eb0436080c7a98197204138264978369125924be3a8892e9c0f3e6c0cd8f389c0706540cb8f189bff06647a64dfb8e0a15243924df79ee2065c8314df3a4ca2a865508a269bdf346c1c980aa9bd716ec06384be9bc703bc25f458388d2357c2c18d329bbf377c76e82532129377e133824d04ca3b426edc7510eae31126e5c06b1b95375e2e985f498e731cc2034dcf8cf219f42334dcb80de146a6e4c56108a53716333845493e7012c4f94dbd8cfa19ca6dcc5b71e3d36d6271852e8f33138c3cc82429b6303cc07b8f0a8f331e6408a448b891612fa6d4c10722d528ce0318a329b47017c01c4d9f83de0a245e74d9b8bc6365638586e29b1f03243574d8b8c0e1a0434180b09b030ab40f7828504f935e624c860f081135d60e78101029535c60de91e9027135be16e8391061535ae07380ac9acf0e8c17283769ac7164405381b69ab715642e64d579aae356c50e865315fd356e32b8651142d355e5878a1b0caa2bf26a9cb2d077534962c38d249a9f427c18b8fe09a9717442f94d438982149c2734d41909a217a69ec5d124250d9e1b38d3982420c2a69bc12906c60c2a69ac58709e534ce269857692e303ec0c4496b92e21d4c4b54d2f8dba1802403c4cd100d34b626684f29a5703a425f4d2986d21c92692c5cd07762cb41da4d218d7e17d268dc0e90159345e3ff82f49a2b1b7c3034d0f8b02133427a4d0d85be44d2684c83f10c217c435e84e49a0b0d8c1884d0187f233f626584f699f30fe427c4cf5899613d2679c3890e8533ae1c4830a99cf453c9244cdf8e1a05141a34cd98bb619c266ac58308c215d2664c5851991333638681450a7a1472664c1850aed33162ef8038997f177c2ee803898d70e143a14c6385b20dca0becc6b02fa318c8544569898615a265dc065105647d44fe91fb001e08c265bc01f043532ce2c1857a8fb31f6430b4b0b83be2c2c04d4cb180b202aa1d0c36d074132be182805b044132ae1348ca7878632962048c998f9201ca441c0630a06220c896813a99270ac41cd4c8f8dd61b9c1104c8b808603841348072990f17843384c838562494c138839a98ff03742398049013d024e06e84730092024a63dc58b036d31de021840918e71f241214c71809e02aa636c4a30d59))) (q (ReplayFast.packedGroup 6 0xe043a14937899624c638686e2925f269422049218ba617c2406c6b90d76203248dc35b1add241e39586ab0001235e0d981b100aa02b2468c5d91279233e41c886491931a2c2eb866891570e4c34280a7054d22061f683fd00710d3600f834c90af0164058471d811e2d320bec17d10ae1c5c1ee8323019a032c44088ab119e232446b88d112a60eac35988e50e3a0e6434990db0632400a468c3dd11021c9446788570e2e05f4455875b0ab62342467c3dd0e2e215c0be88811156233c3a98920919f0f7438b885702fa220445588cf0ea625ca467c22d07ba220446789110e3b1c5c06686ad07ba215c0be8881115600bc11d8323019600c4382841f0756241c38e8931123624bc345909092633f7485890a721561a2c2808940925f02341cc836d1a9e252c7e285012051241e046908f205a0db485748cf92a62442455c38b011e247446e896d05b608b437f88ab12ce233c2e8867f12a619d439286890a8a15443ec8945098224da467c96712da23741c5808b12ea175c467885f1a9617c40ff82070552241c342830912621b541ed87250aa224da467c96d12ea175c37f88dd045a213430b8699130922ae045868311da0a9c1548907058207fc1a88b6724592206017823b0e2e0e2c1ee80cd011e22043318a6911da1ab4455891d11ba25b44bf897506aa08b4845909d0cce4292455c02f04761d5c4b7891f11c225dc484822d0d160d44852488182fa00bc11d83dd1102247446e896d115625fa440c757110122ae1aa822d214522060be802f0476215c065808d12de247c470822d211e40b41b683ab215d05f61ee864302fa220439188cf115624ae4b7864d11c1233e46e896d0c9e25fa440c17d0c860f7444088dd12da193c47b897e910305f444088ab8cae192c46b488182fa190c42b83dd06460334065888111c2232446b870512a6233c1d586b311ca0e643498729200622ac46848818c860f7432688f712dd05f642b871707160f7419180cd0196023c4958703075605f4440891f11c22634329839912d229a447689770d5e2424346835121b52206066808f0ca2195c46488d311ca29a4476839911b21abc440868d21b505f6017823b019a023c4bf891d11ba26140be83550caa0e644b3894d14d225d4357866721b524ae321802f04760f74066808f0e4624bc4bf88dd0caa24ac4b3492f8eae0f743218723005e08ec066808f11c2194c4b4892b94d217643578638924b174c2f988ff9a2e219a47ec85f0dfe08b4426861691ef157488b48f58e06197c39148ed811623ae3418215055122ce2aa872490af24ac3ab892d10ae1d6c49247178e2e22cc497892c917b432c7bd8287219d22ce38b8857124a1d6c49548ab819a032c27d85990b7643c418b90ec90af156c1ee89010646032c016801d222e1c9436983ab02ca0ed40b48741071210dc279812e8e2f0f7445588570e2e22a4459855b0e4a254c47b866506460334065870311ea1acc1d588fd0d320e6480190db063242c2459c3dd1152240419180cb11d625544598275075622f41cc894c91d70f74454891506460334065808d11d6157c0b9855b0e4a254c1d585bd11da23fc13a89410b3625e247fc08d205e409418a903091d70f74475894f04ea23fc4aac8c512a7033404786d10e0639ba47fc08f011a23fc4a948eb9c2e15fc047808d11d5253e454832301960eac4a6d08d1fce0c64863471790ae2404455871707ba23e445d84b70646032c047808b011a24cc04c894f04ea25dc5348955129a255a4aac9691266032c0458031003a152449c8403075626341ed83991ef9253e19180cb01163d94795831707563d9a4a6c1731e523cdc18b83ab1e7124f632e8600926b242408788ba92330e2418448578e2e25841ee8dfb10ad23c610285f690af215c49e87551295215e42b838d07ba032c474c3ab0769215e27d88ab07ba0c8c06680cb005e023447485b510ae1c0c11f83ab11e223b448b83991c2e05cc45e4917a1ae3ffc18c90ac90af0f74392855510ad23ce1e1871e91db40f47e783192055215e19183dd115623a442b88a909f6033406585b511da23c6478894d0b36258a478c5950b32256a476c3230196022c47688f311e2428418b83ab215923ce0618feb050e0b547f848f181960c6418d83ab21ad23b67bc8f2d06323d82454c02f0475215e27d80cd019616d416d808d11e622a447688f102e6130c2ca903d0aca3f3c18b885691d30f7427d88e91223157439248e9819a032c047808d0da616ec2be48ab915624643aa892091571c5c48f83dd122e245448088ab122223a248ac5411c1d244649081730abe0334065808b011a24542de859b1e7e026425b8910922f0f74047808d122e23fe2bf88eb8af61b4c462c55b0e491c5e4758e0307ba39843ac88c5167e381c3a885490dd21c5c47f858712c523fe49a87428e2f1d5c2a4808b011a23fc4aa8173129e09d44ba867d1262026479b87170a9e3cf24a7c8ff011a40bc38b854f206524d639f838919e61d5c49a808f011600740468955120e25d40b98353129e3cdc1449020926b1d5c046893499e71d5c0468275126b241c1a9902f02e62552462ce610eb22cfc4628e070ea2258c1ee83230196023c016801d011a24d42bd83ab0dba0ed439f83890cee04bc67949358ea212dc4ad893502e6022c017808d0132) (q (ReplayFast.packedGroup 6 0x28a28d1c59b0ac5467e24e8d5e97af16645eb4bbd977a1d6c3ab8bbe977b2ef43ac8bd0a33b46643a9875117a146665e9875717a9465e8cb87530eaa2ef28cbcbd30eb62f028c9d18d232346443a98751184d46468c68c290eae30aa8c6c7550eb61d6462750b5a16a462e3aa875b189546268c48af795ee1d4c57d51898eaa1d6c5885183804608828b6c4d5007145960a2904ea2af1c2428c514f89d24536421886487ab357c1ea83c70c0144ee26b8038a2731b743688518a26f0fdc468512d839e44a6080818a85ef224c8ae883f05ee1b04273511f8ba622b288ec3a9068d446634686991835444e34686991605440e26b86e29e733ce427450f18d8a1d0a876d01f02d1439e16982aaa1bf0fdc30350db87fe085c30350d793ee043c5e84989a4661d4c3a88c48930326244c0875112f543563a88757162143265898753161d431e81e90c18ea61d5c58950bb98321d4c60a50b5984a1d4c6104d7180c635c221ac165086a0582275cf3909d542c621c84270c7542b64fb90ab8ea227e2854c4290c82198a81ecb110ea22c3a7f8caf91f571d4457d4e078a5a149c576402b80561d0a471c64511c532ae2488caa93ff07044ff4bd984ae2f62647c737191d0636129818c92f3381c4bc4f6181be07826f5c4a11bd5220e0e5888287430adc1d04f3f81163fc2023c0471e7d353e1298d4e9e9b01947b0495b838e256a49bc6e9126d122e074848a911f0adc447488d81c62232445c491111539762c38e5c9d9f07e481e49a783a6269a6f7c1d31f2d34e61c88d389bcf01147a648b386d222ca69bc1d51bcd27661c48d3686cf0e441b349938c8a352a43cc0e91bdd1eb60748992826b018c09a40d18e5a1cbc0c780350e5646cc0698d5f03a201da015c72f0e56009c067916d235a01ac03487910f1a03dc03787ad00561cb40688d5f0f8a1244767806d0f3a0abc43c87d70b7a13ec0e18077243a27641d54e2785be389a66cc67b19b1259e0e989668c3b18747d548ed871e23b248dc121123537ee1b48dfa9047074c41141ab80aa06aa701c72f1c05429e24e846aa12318543b7508f893a11a2846c6e12269418e1048290915b081c45650558a7213ca827c5470a35389e1c183768fa31924713426f84de352c43087d09ba700cc00f822098e7374c001801118e540f6193823ea0631b7c31e502f8bb619ec3014dcf9b9e19ca815c0e10edd40a61df804304a60c6403c8777236e473420480bf046940963708348a0430efc205501f963e05aa80ec0e9015d31de14286968edf31dc3b75019895e40560ec85b8929f07c44a7500380b604ba7ffd0e521de199c8654f3d87b6375a6ffcf3d1bfe40727fec58709e93fd638585d90c6d259e08489669fe301a4072911e98e303946384feb899a15da7f3c1d312e13f862f280389f9f0eac1c091349a2b188c12049af8bde0f924d3c4a70ae216e24cfc38f1a29263e4c789af133e081c4d349af840608144d7498f931e265c10489909f8b03840394fc38c7618dc1a0870902953ee60f9823e9f571b4436486d70dba3ea68b1823c9f4f49640bf4b4d8c2a2d327cdc591036d26263ab875313113e662af85b49f2f15c40c545cb8b961d0a7bec5c90b753de60de80e314653dd60cd8b0b81b62c2a79ec19b032a3cf27b9c48101553dc603581669ecf072c14ac503026d006e14a801a9ecb072431f43038b92058a00dc01b00520c0c10d4f4d83363d327b0c08703e200627a6c0db01393d26239809c822b011406d8114927701ac0b148798b260344067806f00d601a401580270db21b3c39687911b0a45b4291850310f224ea7a2c31b0f093cfe145809e9e7321143ff82fc9e5b1ddc0394f2b83e22272794c2fd1e0739442fb4ef9856a4822117c249045d3b9e1d9911905a93b3e0348ecf0f453b760de81e69d730a1c1458eb89d9f0344036806900563614099c1330f893ac641491f5225647ec00681369d2f17643014e818dba1b4428f4e359c6a3b4244dc085113518fe15d8af48c7718fc368863a9cdf1a14897411583360452730c4610ce1329627d85ba94bb0f0c2294115813a297408a4c77802e001c65248c78632231a4dcc3e5103a1de24a4c70706be1c8a4a1c6830e8524fe1df8c76922726e417a48ff85ee39442f848e391fe352a46dd1b1059923361b4855d00de01b403580691cc2146c4668f031dce3a5c7678ef90632140448987070e4923362ae87250aba3984466870300d601bc28d80d100da236c3588253217642d47f190c10a0224fc4a486931285236e471875311b52336035806f0a3601b487390df1fee428428087250e061c1c49f8913045a2332730c0d1019e383c2dd4e35848a3b726b1c3931ac5385e75782511d61381e12b826920a9372e1c083b69adf16143a14d679f723a0412b8fb29a9f093c12490729a2b1a0c10a8d150611345e341860899e7176431e4c8f8e76323a649c1bf19251dbe3b7823096cf1b7437081fc969b0af41184b3f881202fc11849a58bc219e24c2c62722fd25e6830824f20b125d635485e10c6d25ce06486b292df120c1e3846692db06fc8df49678ade45aa4b1d1630475256e2b0817e8277070c07b813a92ab0f5437149538ae214824a7c2b5046d25360d18970929714fc6e5910490ab21cc42a49458702359a4a0c06d047a00bc06a493d8e5e) (ReplayFast.packedGroup 6 0x177c10786028b3348242cc8bfea5c71b5c30052e189aa0f5a491c923241d498e3869262a5bf07cc8b052dd85ba366a96dc275051934ce2d38d3288af1e8c22b878ea52f1cbc1c39296a5b31ffc44b871aa5af169c2e651038e12440a967c08f259d4b560ec8378a5a712842dd4b7b8e862dec0d94a0980be180222bc457141149ce36f81f524e54b4616f830a996f05a40a28b8697e307448b54bdb806632da5cdcbdb17362fc2967c3c700714b3624e8466a59711b42ee83c70c0d4b26006885ca58f03cc09b52c581be077a961ca1f0ea22872960c66704f936166c28076a57f0f4c23352bd80ae346a95dc06b03aa04148b6814aa4e3153c27c49318dce24c437392b124e142ee06390baa56708f48b051fda5662b02498c2dd1261423692a857a977342348fe8bb8a573060c2bb52b78e164aac3714ed7807e090a434c8690cd5353e76b8ebd1a9e41aa95ac20324594ace626827517294ac63869102a55f180c36f8308a55b0b841718038a5570b9c95648c180b22302554c1d702d12a965578aa90b2a2a9276bd2ab1dad4ab6174803889cb1ae427245998b322f6a955c25b048a3b1a954cee9219e093c85152a78e1a135c17486e2a2c31c348b052a582420c42951c6e106893b5e8498d4f1dad31ce0338c729bbf377c135826704aa3b12950c0fd01fe1b8a94fc67f0e561d0a582cb050c9a2c3a32fc6ef0cbd4a6694c909304ae3b5a94ec59118a54a6e3a88b92a53309441348ec6a52f162c3a152958cfe1cac2c5912ea5270e4c05082d3054d11fe23f87429e073c0c17a52918eae2d6a947c6ef0de62fda946c6d309e549d61048207141d49862c585cc973711345cd525991261c6a8c8c4c31821463620d853f0881462e3858638a2ef2af41048b0ea2a7304c3a98c0e8cbf1be437d8b308aaf1c0c2ab865f0e41446625b845aa17703242de50b58ab634a2846c4c3098a2ed2259c4bb096603525d8c52b17613f8638486e31e7b178c7f04cc98a522f9a600c53919e9116e22d8c012321213e16b86fb109d300622d918c94cf191c32a8a6692270b5c1a9891288b7116c93a90bb08b649d42aac7550eb630ea22dc55508b52e363a98b4088b737ec22d48a1900a13a23f2d2610fe9116e4a2918b08b6454c88c8af7216a465c60085d309861f943a98b9f17c62d042268b8c8fcb174c5f38aaf168a2e84380820905ae45dc79e445ba31625141c38591216a465c2e9845b1802130c8a9918906d20ed41dd8395058233243a98aab17c62d0410487010b3622cc3f2885311420a342b186670e9d33265f38aaf168a3324380820905ae1f9436182930ffe024417d810d036d116e1c38185211a116a8c5c55523151c9e1048726a31737ec4a291530eb61d548c4918b17ee2f4c55f8b5b04120b5c2e9870109821d8442f8e25242b190c90e51e9a29a3cf25c6c59b1719384670882f48eeb1dd442f51198dca49d42c2868712792e364598b8c9f3711348d14cc9968a2f9c6648afa814b02947cd458fa232496461445558b1e1552664c4c511670b5c380884e8aab22cc36985548e4f47a454845458a8a1c9a2aac1230aaa13d2659c74b05f9116e0c283871966332422d92150b754a2e1048924a513175c37f868b250f08b430b5285829e06c2941c4a70b692a9e2588aa690ab215433442a580de0a9226ec03709b92486274914d12414a0610491e4a4ff0f4420f527da29a17da93ad275232549ee16f9266a4ef147428f84ab0b713006600875317f949d6330921ca4e7180402f821aa4e31354885526f81a612fa935c4d508260f5a933c3631a71498e26a86e29187230c4125261a2961592922d14b248948762ae921ca3e30b5c10191f0a4bb220430048c9889a232292dc3fd0c0949663458c1ea4af07cc31e5255894e11a2927c5d9249d4936384924ca4a31764302524f883646d2926c41b0c79491e1ae83a3070e0ed2922c4c3220d365637385d91b294906163828ca47f0b5c37a831ca46f48bc1bb5235811a44d2919c6570c9e2c0a918c08d06f548be17582ed007148a6046808b0369489615d822ea447032416a519fa33e123290fc3c708d148761b4911688eb113423a521b8b1e048c2a984f8a433080c17a521583b20dea89bc681226d468e26291a2a4270f1c236521182da473a054c05501512f5e7288d4a8b2f165c5eb520d8e16179437152098b36165c5f24a2586a60d5c5124bdf8b362f7a903c6df06ed481638486e2a407478c6eb520185ca0dfa8ffc7410b16062c89a51fd89822f6a8fcc85b105547ce3ac8c18a3e30d4417a4d0987b634228f6c6c50d9218da47bc34f11ed47ae2818f22a3d3081c50847238e060da43914cc595b61d4456c43ff8c12180c1ff8cc4a3cb0b5c17a51e39ca20bf28f0c70b0691477e38681450a394776384841b0a31476e02b80b08e8f1d1c33451d985ae0d4c17a495587a625528ebc5290a5a2f7a7d5c7591f5547563ff82faa3a70b5c17d51d1987a1d5460b51cf87020b941d18378a397015c05548af863a22bc72651c590ca219c3ff8843238a0bea8e4c0571f61471636084e89f6303a40554fa19f423ec40cb8f26a383081c6a551bf982e149c5f551b987b6450a8dac7090c6d46be1e684a508d1274e29489d2a357163423d849d09e6133c2668d5e98d71cbc63551a98e1219028d2c35306ae)))) (q (q (ReplayFast.packedGroup 6 0xe2c1c08389071a075c03584a10dd216f427d8515028a0c8c1778039224a137c1fc8b750a5e263c75f48b78b0e13bc2e681d700d6128445b838b07022f642e681d700d6128406a8cb721752f660618717028a40ca45bc58709de17341dd8177120222dc21887290eae22ea47dc72f0e5a1cd42db80771a6e053c09983ba8f7f0e340d9478d837a24a23b6c55f031511668d882ca8893096c03943ad81a21e321cec3ad0e7e4d74277819701b610cc2df84df11f60e741dd814f08923a147e68b750efa212c29a84310e263f42224c3ad0e7e0e741dd935d076e053c2c384ef0b9a076421988fb0326023407d818b1bde157c882848501b602442df802900da01bc1fc8431195e0a8434386650eda2dd43bb877d24961ef422c81e708923fbc7f48d811fad1db674c8e891d1a3a2c74382510ed9112601e844888b33fcc7f68d811fb1112640c91b7017a02ec224840908b2184c7ef4449802e0f0c5ec8fde873b16fc06d843326ba13bc47d83ad090a1cfc2c385cd0942065c0c9808301de0fe42188421073a00f45ba877d0f7a079c0dc80bb017a06fc3df8e8f011a2d7c224814f076240047ee82570c261dba747c7bd03ce06fc74783b11f913a3e42584df076a3a3c7e68fd11f8e1c6429a4e8fa0722e1481d904b011e09ac8248ca70c16183c563904c8f7f1ef40f381bf0f7e41048238fcb076240e23dfc08d08920ec40a78ffa88931efc1da439d873a3a9c749808d00d6053c692439d8b0e173425080ef0b7e137c1ce83b10e52112404687bf970a05a2224cead1d563a147509039170a1c64414808f0a9225fc4ab893312d23aa422284490c8a10221cec3b50f7e0e747f3814f1d090e761b59231073a074c1bd47bf829e3a3a1cec0ef09422d7c0df81e70f761efc3de884904e20e7415d817700d63a221cec06701820e742488e950ea214d274aceab1d2a4c7c77f48fb875a12142c3935d09de1734250819301b610cc04185bf09be018c09881bd1d3a02340e980fb12e237bc1b5816903ce1eec3dc87bf0f6e48e4424920b04e22dd41fc84bd084223ec1d88b5f1d463a7c7768eff1d9a124415d885c9d473b2c77582bb06360e6a47dc08d0e7e02441db8b57005232bc15086870cca3a8c29a8e9f0ea23b6475c88fa9d473b6c76a8d811d7d3a7e280852e9d3b06f4098819701b64d7c0f387bb247221245ba852f0a02108475343ad8b0e4d7427785cd0942065c0c980db086616fc37484df127a3f9c3c68743086212f42108e9d26be0eb476e87bb247221245ba852f0a023a9a74ec1931fce065c06d84df029e3ddc81c877d0fe22dd47568ea10e3214d442487bb03ce02ec0df8ea3075e3a7c74e8267059540e626f87bd1096079c29a852f037e13ec81990390e324112819c1d726aa2e121d6c19701b64d7c7428fd116ea1df43de884b03ce14d40df8719075a3f1a7bbc197032602448198f76875b0eb47e4c14f1f9140de1e1849108113a761438e9ca067036c755803d04861df43bf87bd0fe6079c05d81bf20860ebc81b826505960a1c819535f81b63aac7e6803d037a249c0f3535d88664d6e72185870a9e05ac2e6816309ea0d740eb810502954d6624e921e86e30b6c1b8535783a606229aac0cd0a9216f279ac087010a3cd2177c037006a0bbc1e44c9d837a3274513535380a6088410d93518d0618029a7c4a5079a107a8fcccbb0812227600880171139187630e917f0c0d1a8e8fc86a2a63319ec98c534d89361a9a832c5a9093a15d27ddcb571c4d3dde7bb90650336065c7dd8fe720754d2e0878e4ca69305140b445458e0a15129a3d2ad00720464185534587060c3a54dc13f0a3d2a6654d8a98a5bf0d6c16e92df26654d0e094855309ed2a6e3a88a9aa683129c233533f8dc21b5428e52dd8dd64b7299ec3a707714cd61c49334a677135c28f53398c66110299bc35d07714cd61ac8b88a6670d6c9594d2b890234aa407c80f0ac94cc62b09026a65f185430890e0a0570abc815532d80c245f2995d163047d4b9601f80f5032a037c0bd92e504853b3e767841f24fe00dc198823ea653072c27f92c6a64f125c59b532581da01a40ec8174a64712441e1840696f311cc5bc53218b8207047b0531f820237ba3ccc03f0f314c761df84e307c54c6e074849d090202ac0118466a633176c3394feb8b023faa98bc1bf12514c561fc868311a104d606f8135007e22fa989c6650d5924a606f89289fc70c5c18a8fe2a607154c98153118dbe1b441a4530f85b21d82986cd410c314c2e2c08574a6130e141bb5307a40e4c1633f8672a6070fe446253018c6608f297fc221043e0e3c97ec2dd25f70d6c18543a1838a0e822a0c7050a814a76053929ca54b0e4495250db8d0a436a79fc1d91e7d4b461c28950808f03740234d338afe34ca5ffc68317fd34b61c192d0918b160469643618e0e0d844624e558e5a1cac72a8001227a01da68fc2bf1a3d320e0df8c829d63018c75852f9837a4b1a97bc7cb0efa4bd6039800704614bce16980d48a83150439052f190c217da977c10f24911ec60ce87b124913ff62a78ffca5db153c2e652eb87620dea873c0a121cd1236045808f09194ba6046808f0af54ac60a48348981b4aac9584bf397e630942ca8c0c81cb039405652e7835a35d40b052e5a38e1de263dc38d18f54826385863c97ff) (q (ReplayFast.packedGroup 6 0x233c2fb49b793b6043c292810d17d2058c0b587390e762d0c6ba9285136d413639d83b702861834035873902ee1732825cc651a8a4c5c6c14b438dca2d0c296875516b9412635f82f49687043429281630c1a1dcc5a14bb5848648ec0f44bb3849e3a725a1c6e516861d445a249db9766276a3fbc7f710052ece82486e90dca2ecc5da50498a4a04345f48163028a18343b9504581be090a5f4c525021a2fa41a78165208a41240a2860d0ee6276a824c6e50dd21bac5218bb506ae2b72822c4e309c241125f4c4e117d2138c822c43d086638f25f4c4e1208a138421e8e1902a6347497c87a7102e2fa2823d1b7108d411621e8d6ca0871b9c37486eb177629141038adea0771f249914bb38eae2eca4a5c94b01a940ce3729192994307b462bc2af046130be3e4807897d314bc3ac85308907120c2014bc388822efe074848719612d2621084291c7925ee37386e512f6279a533c6e70dca1bac57f810f13cd299637286eb15da1b943748bb5021e275a4edc6e50dd22ef24e7c9e3021e2efa4cbc7531879252e2d6894a8ee71dcc39c85cd0b5e44124bdc6e70dd2273c29689da926b043439c873b0dca1ba43759229126a24e2306c6cd0e7618323b9c6c50d9601ac037851e8c1b48d419144e189c2138c5e144e18dce1b94270860d14ae294c3288a548c1b1b9c372860d17d6194c5fa460d8dce195c32a8be889c314945e184e10ee614b43068bc30dce1b94375897b021e355a4bdc6e7132e19444cc48df942a043c4ca460d821a1b1436588df0a3e01ac08687390e7648a437386e50c1a279246fc7390dce237c81d85cc91bf299420d8a668ee7138437386e513ca1b942928bc30dd62874087899b11be2384306c10d0e721b1439d86cb0836147c306851889c314943b984e092cb12bc28c48338e721cec419477397861954329810d0e721b9c362873b0dca1bac365897b13ca355c4bf841b021e147c28c89f70c1b050c2508ca089c314945e184e10c86043439c86e70d921b1439d86e50dd61b2c4b28aff021e279c821851f0a3204c40eb81450c1a18dc31e84af18ae40ca306c6e50dce1bac57f8b4905ae0d446178241045a1bfc6d783210c1a1dca821c6e50dce1494365841b185e40ec8ef8241169208b42108daaa077144c215816292cb2f0c296864f0cae259420d904092cb1b2c36285250a32147c0eb86430dce40ec2508964a0831b9c37289e492cb01ac37386c90d8a40cc06a863d12c940ee25e8c14a06701ac0a288a897871b9c37286e9206640ec5e28657178540ee37286e90caa40e63298bd0a0671b9c37286e9148e29343288a4aa037012c98e50178e721b2c06692e90b693fee28084ff1c953fbe16c827506e53fa620d91a89fbf19fc7eec5e10ce53f5e37f92869fa7428c7fc831b21b13f3616b86ff045a0d4490c8617109a1fd27e5c0fb1bdd3f26103835105ae24927e3c3d30ada357a7d7c05501613eb617083089f4b1a0c10a8e969f3f1a0c3014c0d981a00e27cec1d325a93e5626992be9c6b3ddc71a8ec09eef3ddc127824920e93dde836825b21293d1e0e181bb038e3f4a749c06100c6019c7494f3b80c2038415680c09e6f1cf439f81b29e0b07cc6574eff8892096c22c4ef789961c340a2851e9ddb15fc2c5818a9dd71cf43a082a681cb013c0724edd9b0a0f1c03b4cf5829e33d2666c4cb19991dd626185d307b617c422687749db70174279436f87320b6c1b74ed9898a1d8a754c4af0d5d29ee7548a7b0332405a76ac6810c113b362408ebf80aa346a75cc4cb20a93ab618a8ea29d571cec39c81b09d53066c53d4ea7833606547994ea3857608d2750c6d325453a7624c90909d2b140497c49b980860f0423989b91d1f03640394e8d9d1e3a5474690cf048a428a74ace9504ba092c8494e95a0e609448354e8f9d1e099c130825520d13a3e746824704b24252746d07520da093483c4c9f993e42dc87c861521f9327e64f90b30c1e42e264fc6130c2243ea64dcc9f1a46066c64d4c9f8332065464f4e8b9d1606640ca8f4a9d173cec0cd901a996f32dc7884a358d5e28d43584e879e423e7c0cb8fae9d0b3e740cb8fac996f3e540cb8fa494f73d1c0ca8f3694e3075c23584690b4e00d40a549e594e2279453a8a830c8a29ea616ca75143a08245074bd98406081457f4a7197b230b4539864b14e130b6323865114f12f6632786550cae30b24f2c9e51872193461749e58c92194c621498f96b20d4458748a9915203524a6c24f1ec51126020844891f709a466547f18082090a0f2c1e50f7a1fc245ac24f25ed212601e809a8a6b1d443ab89f8873b03dc09b42ef916a16fc1ce80db03d21eec424923923ea0bbc9ae84ef0866137c1fc843108422dd447d8123243a14d44cb89e50cae279a29ac53513ee19544cc45358ca2191429a8ef7206e3bfa47dce991e0a3a7c77d48b992c618f245ad35d09de0bbc219816906d2161c04885cd0b6e15c43df839d11f622e43ab88b491f717342db85ab011e441245bc0f702f50bbe2c3935d09de1734276805d073a036c21985bf0dd201ac07c81d703d21eec91c884911f6053c177808f08f616dc1e392cf26b2169c2f48b1f25561b8c19f817707710bbe2c384ef0b9a075c03584ed05de4ba42bd8d2507022532177c58709de23ec2e680f909da01742df88b7076a) (ReplayFast.packedGroup 6 0x79634b81bf03c9187e14b88c08c37187c30d4e6d94f639b2826c50b0a22458a73dc3851cf5412e2c292b8a0871314018492386da0a02453c0810572199c24a88a7124540c66c88cfb1b123f8c6675011877e35e27fdc1bd0a0204e27f8ce711c9e18546df4fe38a0202827d9c05f080521f606c887c9f470154097448380b21b9c37484829f4301740974483878e120a223c6e70dd200842234f438142305e37286e90dd6305c7a185270a562b8a7a1cc170dca1bac7a19042982f1b9c3728fa1208614a460b820714d93e8637386e50dd2149c29580a29f2714a45294f5b89fe0282689cd131c92338c7fd80a09ca73d6c30886131ca53d6e6e1860f1b5d3d0e2948af89e83126c44c4efd890246ba75eca331d623a1e00a84068497092c83c90a304923ba2125ce8704ae092c75e4e87a0d6098c7634e839d0641b41358eb69d07097c1308ed09cfb0d3c7f189169cf70df40e88376929b253473e8e7b04a239e273ec25704d23d6a4a6cf6d129a39f273fcddf25324aa270bc1d30ad646ca4bcc9791c2e3ad271dd2730439359e12582571d8534366b38d0d1d06093c7db4e39820e0622686cd0d04a239fa71ace351c762a2471c8e351c762a2475d4e3b9c6a0974131824b1d8938e61288eb69c23108430049138dea244a6ffc38b011a0d7497583dc804b388401244e7898214a42734d5d821e3e82697cdff1d0d21561fc8d2f1cb91c8e1fc8eb88ac7161c2a58cf88a83007401782208063113442a8562804b15044b08025019a00c432187230d8e107a686c25704d23eca391c6430e45150601280cd0062190c53285410aae107a64dc3812469269633f871c90d3023c4d247e1a5b609d443487e097d3026423c4af381162bcc1534bb39c763e4a57fcf41202206647d14af381160074017868304420a82544c25704d2098c83448f3892223ca3a5d2b50e964b6a495c2e5246922a63098efc804b0094454892a941b06647a1492b8c86252449548a9804a28343218ff5132a03343574025941a190c5448995019a032c01280c311521abc31d4a898c864874495c92b12fd29964bf87531319283690a8a0c943b1b548184a159e1e17bc78d4a0d92d22384329897e93df065c0f049db87020dea4eac08d070634321ffc68107fd26de34086009167131422688b310ee19a24d6c385226a074406a4995811e29a24bdc38525a2259615488df81ce02aa270c4e115c520ce366873b0e6e022c91a82a70e2d1dce3a88b108b6307cc98044e187b62b6218fc2830439089e366873b005e00740459235191e1c5a088c0e10485028e5e2820714990286292810d17d205ac0b1811101420d7430685250145028608889db0a4a04345f481630dca1bac05081451c0e2b9a050c9db0222028411386eb0dca07fc2718525021a2fa40b1806b09c21b1439d87370d9618345a4831f1c0e050c28c84a125e60a8a113c6e70dca1bac113852d15fe28741028a8e844f1b9c3758a1515e6081454440a193b6138c086852517d205ac27086e70dd60d74050821d1b2e10c46c340a1822214940868be902c6183405080a38dca1bac3b98aef0ea22bb2050c525021a2fa40b1816b0222276c11380a101460c7e37586e51fe1028e0c98525021a058c30686e50dd6138c03586c50e761cdc365852d1c0e050c28c80a3193644a42d892f3054d028e37586e5143a064c29286e71786028c18f8d871012015c1108df103e625ea18fc6eb0dca28740c986e700b217146a28809044235440f9824f1a91028e2188c788143138c37286eb014226b429689b281431834375810d0e721b9c39d86e9036e3aac6b180a1014635d44b2803f18f231945068402844f276c27084e3169104464ed84e30a4a04345f4816302d6138439c86e70e761ba4087811120aa183411381b71d5635d418f883311be358c05080a312ca144c4ca83c50805265637386eb1b0e38e46ae8c79052e08840e08df103e61dac4bdc24f1b55259603585250dce1b1439d86eb0d9614644b28d871aba31e471982970442037c6e883b71be207cc1568b531b562ecc72049658dce1cec37487370dd6100c01b822120960ec415148df8dce1bac10e88c11b0d20ce29281631d5635d40e781010e7618340b5806b0d8a1b2c46f83b712ca2d2428c88330d921cdc2d884a7095e45ac338845a92cb1ce436286cd0e761b2c979837722d616c42ba84a50a31237e6ba85250d8a1b2c46f8b490a31237e1d881ff039e1b2439d8737134e0a8c33b845b07550c7e6ba81010c1a01ac39c85cd209a03a42d685a716ae2fc2113d055136e14940868be902c618344ed84e113aa089c3b9810f063e1bac4bd820711bd0c7e37285bf0a5a25ec103899a844f1494086816302860b5c30686e502d6044408784e300d604c41a789950b7e14b44bd92f11006089c37d89fa844f1b944cd86e70d921b1439d86eb0d960c7c1908395044e08b41db904b12ca27ba4cac2d7021e14940868163026205ac1a78e110dea29943fb8995063e0e548264e1185ae1b94098834f13c641344fd83950df63842532c525021a058c0a182d702d61bac3068111021e01ac098834f0dce1b24362873b0d961bd43fb831f06420e54113822d076e413482589dd12cb087420d91a912ca4bca4eac9db021e29943ab89d4a0ab04342928be916870d740b548cf88f2))) (q (ReplayFast.packedGroup 6 0x46cc6f98f088adb35c47928e7500c206e4063860b0c46189c3128f271e3a12642b68f0903aa073c0eb8f191e163c8c78682bf0e9a021406f893f241e494c78d920b10b61a946dc823b03d63c4c4478283058e0b5478a4db9819e032c64b8c95047246cc19c81471b463c3a2b6cd711e4a188c79386271e3a12647678db91e4607642b64ecf847607cc7878df39cea097c78b825b1e2a0ec42b6c56d1e1936e678e85030c1606e418981390f4e20b45034d719cea098c1358f0f1e2e4604197832b1e12076c7864c73847a188c9808f1d1e4a08ec0a08f0918e6140c79181d91e1a49cc0ed4c73847605047848313047a182c0dc81390f4e44ac416877d18e639d403c8009081531ce11d814124e518c679286311e292ca61ca8f21039e3c2c0a081532302090411d8f171e1e188c0fc8f1306fe3c94413836d04c21c6451c45a389fa4c9c2d188591051294e24c84271e39281e281840c91331d3450345b18d120c4c063823b048207cc7898f0f010e0ae42d88f41005239d22d8c3131e260ae4043823b03e63c3c0fd82410d123c6418b8f170b6210ac0af8f1d1e421404219843d1e36494479291b50bde294a2d8ce7503b6226479284990c4e3c722b6c1db1e4a39d406f8f19037201842b68313230209047878f130c4e188c78e8f270932268491c87f08adb076c7928e7501be3c640698c97192a15b4787825b04be3c5478b86311e4e0afc2d88f1d0c4e08f47678f1309f641340438f23093635c2318c0d3018e188c16a86ad07162ca22d8c1b9057e12642d885031e46074c7858db1010a466a2d8d0b91ae115b60ed8f251cea037c0f99181130a45fc78e860b0c463c9c24c893f1e36017c2fe92fe83b739d406f8f190372033c0658c97192a076c793863104c609ac7878f1703e646048bf85b106620c9c189860b0c563c74371856d1e46074c7858db110d637cc3d3912b1e3620b43be8da30486136c0048409092236e2318c1db1e4e39d406f8f190372034c0308c97192a31cc18991811e1e0104120823b00e6182c318863303d63c4c3bb923922c63c7415b89a12496329c24b8f1f1e463f1c0e9866512463c2a639ce7501be06e46398f0f008222c40398f0b0eee074c8d08f230272347e28184ff1e3a109c7904c7383b63c9c73a80df1e3216c478e856d19963c8c3bb81d32342433a503c1d31e4518d68c08f0f0c5b281c77f41db9cea037c0ed8f0b03a63c8c24d92b91e3206e406780cb00c2325c64a863504c609ac7878f1703e646042b6917f06260cc41938f1d0c5a1b8c0848da31e3649946f992c90eed18d6791849b0c6a0c4c8c08f0f2172226231acf191e46037c0dc8e1f04e2347a2b6c0df0372140c24b8c73056e3c4a0edd2b9037239d404281db1e3a183c24c91ef257e098c0f98f0e83b704c40b681db010a4ae406986891cea325c64a92a9006e07ec0f9904d1e1e107c13186351132458c24a856d1e3d4aa607b8e75255206e473a9181062637cc2108f1aa57f03dc04281b90d354ae615c8f12a5533c3c020826311624a66189823a9e5b21740038f2c9f8701bc01280d49e8307647868f411e4500a60148dcf88563c72014cf131e4e0ae411c85e50066182c2028499005210346e78f0903aa10f47e14dcf9e1a04c40de8eb101c63c5421d83b102c900a601984fb250e3c24014850303b23c8a2b6c56d1b9e3f1a014cf090a063c8c017802902e9465678981f31e1e00bc01492990c66082c8ca8f1ca53313ec01b92991e3a140c2808f231e424a8e0ec8ea2a53312b420f528783aa052a3e4c32b0f923c5a939c35d044948ee25686ac9417182c11e400f801a003c5055173863608dc8b9813a8f8306f40df8f0906763c62105c20b01da39d2105c1ef03fe18cc78e86231e4a182c06b80c90082098c0398ca70eee1de478f924b01de1f0478a82851b02082c3328a15078e11ec2345229855a0a1477f521d81ae03b42148e7511f63c92075c06901d6035290ac313067621ac78451eb81de3c527bec36b1687064c0c4496d837e0ac442e47c984d610243e48cca873706fc04382b7018225b49368193110e0e6c785836b0311268604382b723f505be0b78b43091e05140a084271e3a125c7be8f2282df05540b74235934208d28efc2b51e253a8e2518f7c82df05bc78c842b152a3c725a1c16b065a3c640b7c16f01da2d0a0b7c145028201ac18980b7091e325c64a91df1cea05ac197833306523c440b78f1d24fe182c21084291e363c9493282570eee4734751416f891e05ba8efc14100d6123c2158f1d02df12440b78f1ea367097c1248f17065e3c426d1c3c91b4546c60368c97192a11240398f0f007607cc021803907923c6a503c2851e250a867898f0f1e2a0a84142825d140d46565a991ea952b125c54a8f22a0ab2cdc82a5129905a2cda87dc8170a6543e68c08f0ea19f21ac7854f2b810e3caa85cc0871e251a3e11a868f239a000c7965091a12242de0718f0ca12310f479286b5057a42cc8489194a16709441278f25212b10f473a50918c2a12648fa92430812005c5a64d3b88f64d6254ac4911e3e023c992477b8d6a094401282af152a126c7918d3b000e4c9473a877b00e534ee35a861104a20abc69d8230a0f310ac73a4af595ea3c22839c25b1e1d41562198f1a99cf10f4792825502a63c5a34bcce72479) (q (ReplayFast.packedGroup 6 0x4240e287491e22019434e925310b627f40a38f23046e18543088f1d074310a479242378e9a1d247888109269a1994789894f06260e820a3c7491e2201940808f0b010a04240e2869d23f647d492989fd006a256478e8615028e3c5c18a8af1046d051e3a48f110c2a01940808f0b010a04240e291fb247247d40a981471ce91a7608181010936126424a8f231e3a3c7c89f934e86ff3c9c3a48f1100ca0404013802d0052182c1bf86d10e121c2c1d0869d091e126c79191050b751a76332860b1e4e3c2c0e280850212494c060885b0f7a1a9c3a68f230d3a129c33c469d838a00a42dd85bf03ce3c321d0c1011e1607143a48f1100ca040c0848f1303e20db41d0869d062a223c1408f170506199c0a98f1f1cea1dac79582491e1e0d8c5ed437f8c163c9c0808f0b038a0e543a48f1100ca02140828103021203c401a801f0066325c64a86e30bc21764789837f03e20db434e888f05020a0c3338f1f0ed6030479587af02fe087c2af8f0f14020814791874d17051dae01a8027005a00a42478aa708d11a76042810901e21f7490587af241e05fc24c84950abe3c7489e8f1e874307141ca8065010a0db44a7837f16321f2c921926d23f61a741d04749827a1d22084c10925723c9a084c4a3021118ae4418f0882131dac05f80b5006a007c013802d006600a464b8c9501aa3c4c15682b71e2a3c640758e75047a182c311862b0c66082c7928f1d1e1e1dc48c08f1706264adc19d87c904d60424784800911623c2a3b5d1df1e211a9633189e51e491a8624c84951e3a3c7c04782288c6306f407880051b622d0c3b5462d8ef20ec421484311e323c7478d82bb077e3c4c0f88f4d01e23c4c1d88f190efa1ef43bb924b00522d841418f0d179e223c0df836b1e162d0c0ef459d849e3f121cfc7cf239a20b43bb8409001201e214ac2b92581076e7588406828f090c0048408805300a478881db1cea3c342ce8f25052a095478b815f02a63c84215839f1e123c74414912b028d0a560ed8e751e1a1a9479086310f4e18b47848dcf028f00a47888ffb028e0a52316c1db1cea054c350859d1e4a076c73a80291e223c5c4438f0903aa3c643168eac910f1a9409881648d4b076c21d8e748d431f3c318c82d073f167479281db1cea00a4788843b085610cc7908f1d1e36184c81084fd0a020e7c791462d8c26373a2cec1db21290e7e0eb8f0883b7076c792839f1e3207540e881d91e1a3c246d88f2301be10c42148f1b1e3a010c45f8f66873f076c79280291e2206e415d839f1e12073c0eb8f0b1e463c3404280df0c5a1edc2ce462d80523c4403281b910ba125c2d8c4291e3916760f385c10b0710e4790439f80523c4418d81b9073e167409c8f0b03a6347c791439f80523c4418d82bb0372034c3d2912b04e227f47868f13073e037c04381f1129e1a8430586b11e4d076e0ed856d81be3c320edc1db00523c4412b81b90ada3c7430991f905763c6411281468adb00a4788825703b6108478d804323be00a47888065037245f40428f0b039e07442b641db80523c4412b80b70b063c8c24b8f1d03b601ea2c1c0291e2206e40eb81d91e1218fc78c456d95ea3c6214ac31b1e31076e8e680291e22076c0fcc60b1df23c4a0edd1a1249602dc0148f11037207e478c81db1e46075c31f8f0883f307540e881d91e1a3c246d88f2310fe124c27d934f1e3d076e05b80bf00523c440dc80d30b26124c78f83cd269e2bd40e78f0b0b06199478981f11245051e0dc81d503a207647848db1052a3c8a067c0e1056218b2014c1db005239d40a081f88053033c0ed8f0d01be073c78581d51e3200a406380730eee1dfc92587f3028e08ec0f581f31e263c3c63b888f1e2a0a0c16a41478282076a067c1db019e032c64b8c950082010c7878f1b03e608f411d870b0672051c6d142618c4e08f2112d12b0efa332a0edc1db087608920edcf0d1e12058c73a802901be09847938c7303e63c3c789804100e61ddc3bf91a10fe615b478c81db18ee18c22b6c1b903a246546d8813684c339d406f80290372294c2d882610006001495c919a84c300a42d880df03720984039800d1541098603080290372037c2d888b122fa3c2c15f81d11e31089621581651e423c240fc83131e1a3c742808ffb0f4a1e9c138882d044a3c8c24b9054844b07e4195831303a63c2c78c81fb910e3c4a0fccf0d005208ec0fc842b1e263c741308f09044a057c790850103f607640e98f191e160dfc1b68a2f0b5e171451841fb805208ec0fc842b1e3a09847848241230208940af8f210a023c34791904f0b82288452885b10aae3c9c219843d03f6295c52a8f2524a2194415042619e2607540e781d70286055478c8f0b06fe3c8c790836d09fa28ba014c1b900523c240ea81d71e323c8c786856d0d4a09048c08f0f02a6055478b8f21165209842e08f271e4a126c3a684370c4e3c6c2d18f1c8d4b00a40a08f08805300a4352856c87671e9c416840c805315b4215823b0ada07cc78782410052188c792826104ba3c5c78a81fb847607cc069917107660aa433f86ae80533c7411d80c70ada07cc78781fb0482182c0dc8f270052126478c843d1e4a46d41308f1702be3c84280840d105244ac2198137142a49446d8889917d91a9609892728c4b1264793456d9cea15b48bf82411e1e) (ReplayFast.packedGroup 6 0xae0988162804f03bc668401b9e1a39d405b80bd017e03ac03680271e223c540c68f170f5e01bc78e84911e3e02dc05f80bd00da3c440c68f17018a123c64b8c95063608bc78782d500360a64015911108fa12fa075c109005205dc0754109811e009478f8f25092216c2013c0b7017a003c014806d00de3c4478e87851e8a093c24883131e323c7c665877d004e0eac3de8db11e160dac0f385bf021103ae7868e751e2a02dc05e80eb1e22042c78c817f062605d42df8c9d03ce00140eec7bb247241120bac313017a123c01485bb02ea13ec78581390f4a09c40fd417f9cea02dc05f863482eb123c0148c97192a05fc2dd410b9e1a39d40758f11091e00a464b8c95021616ec0ba817f934e3c7c2488f1d0c66413411e41758052123c2dd84fb016e003c6d88f0b02120dac43f83ab22560cd419e832b0efa3c5c13291b0821704c418140eb816e02f405f80290f0a3d141898f1907560dac0758db11e1604242df81e7158e1ef430588b4821302f424785bb203213ec2af8fa710fd03ae247802901aa003c64b8c9506ea009c78f84911e3a03ac2dd90190a1614442b586290dc624f4336897281d731ec56388230c51009e4d38c7b1bdd003e01a866f1e3a042c785800f091e125c2488f231e3e15c423384b7134d003e0858f0b01d63c2408480f1004e003c7918175217208cc7868f791e2905d60078f2302ea03ac78485a101d63c240bf8f1103ba0c6478b81f91e3219bc78e85011e42003c79183cb04a21a74127874884a305fc788810904a10f2e27d80290c2a3a8c79341dd89f607720fcc0eb1e1213ec0bf8f11063607760758f09021203c48cd800f1e46042c7858027005a00a40448f1f094e15c485d80d482ff003c791817502163c2c3378f1d01d63c2408480f1004e00b4019802909423c3406a81bd01da39d41e584fb0a023c842e485b50ae23c7c044869a82eb009c016802901ae05d2007c00f1e2200cc0bf86a714161daa0bfc00f03f23c42007c0eb1e12003c18d817f1e31003e3378f1d03ba3c9c30a80eb1e12072c281810901e21dac007922a82ff1f2478a80eb1e120c640bf41dd81d63c240e5866f1e3a140c08480f103ba42e451947cb8c2a42cc20747c9a16e1a9e85c80eb1e1204240e5866f1e3a140c0788a32881f32ec44e840e82171a9c085474982be39d2353c027005a00a45b8874909463c9a085c0eb1e12042c78886a706363c64189816d006a007c013802d00520eac9178fce8d4f3c540858f110cde3c740758f090f923c643538a951cea1e1478646a79e2a42dc35347c9a16e042c78886a701d63c24013802d0052123c06a80ed1cea3d1478647498cde3c740858f110c2a03ac7848749216e1dac3e48f148e9319bc78e849902163c440758f0903860214031810924a627f43a48f15216642445a68f2d1ce91d260758f0902163c443a487c986323c5c3e3c31b0f5f0ec478c47498cde1d2478e476b8cde3c740758f0901e2009c016802901ae0354250849d1e46220c78f410b8066042c11e474d894217242da410b82da19bc78e80eb004e00b401980290e9a08ec18982e90216136c26b86a7091e125c06a90bb1e451d36305866f1e3a03ac78480f1004e00b4019802901ae0354250849d04763c8c78f831311051d2624c86a781d63c2404281c301e204248cd469d87623c52337d07901d601c430dc42702c50f2e0758f09021203c409b8a332256000c1e545a1837a3c322b0c4291f863c9211bc029045107e60199298828f23bc8fd40eb9e1a07e478e81471e4e00b4013802901d6126c7918513220a2a9c6f540eb82023c2c0dd87491e2207e478e81471e4e03ac30883a081d71d247888109005a009c014823701aa035c07582519e563c4a0fcc1471e4e03ac0168027005208dc06a80d70e923c440808f0b0212185424c81f8828f08dc3588c95192e00a40808103020a051c78c85a104a23c7c30586290ac23c72128c66f04a21b8a2d0c2370d5d1586075802d004e00a411b80d501ae1d2478881011e16042424881f9a3f206ec78640eb805a00a411b81471e321d2478890b31e2a03ac0fc4251867e3f3a11bc1471e321d24788823704a107e60fc8e7484a30944789848f0192051c78c87491e2204047858109005a127c58a84a11e3a3c9c7918615038e3caa128c1471e321d247888101020a0774250849d0afa08dc128837f8ada39d2128cf0b093a3c7c2508f230ac2127c7938251087a18ea128cf11093e3c7430a8a5a846f42cc78a81f919ce39d20fcc25302ff0ec478b414782023c2c078814703f21ebc0bf84af095208dc791417f83f21ebc0a381dd02023c2c3a48f11020a040c0168c97192a0dfc30586290c363c7479282511e26071408480f1006a07c41b68f2b1df205fc24887c70abe3c7c9058d5f0cca0a02128c02904a2095c78a80eb1ce90dfe3588146846f3c7c4ad836d1e2507e60a3877d02023c2c0e2808502121d24788806503ba030401680270052123c06a82371e461f2c0bb80ed1e2a39d412781f90d6108de24b8f1d01de487478a41dd804e00b401480d719a1051e0808f0b038a03c4013802d00523c9c0a380d701aa127c250849d1e3a3c8c78f874d0ac2077441a888b1e2507762508f23093a3c7c2b080b70f5e21640bd85a103ba3c320a3cf2706fe04fc0808f0b010a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8473a91b723023c3c140860b081a1264793820b1e25033e1568f1280f701bc06b80c501860a8473a800f0052325c64a814b02de01ec78e82331e2a08dc788833b06820ce478c80cf1e1e07cc6d18f1b127e182c8bf40cf8542033c73a423780f63c7408482331e2a0abc1508e75049e01ec78e800f0052052c0b7806f01ae1dba119c0ef00dd01ee213800f0052052c0b7831300de035c06482a11cea325c64a80ef1e1a05ac78a832f065a0ccc1948f111e3249fc12782af037e182c347406f80de3c7424f80290ac101be007802900de02f4119823709f605bc0a5406f80f63c44084806f055e0a8473a824f216e1dba084c615021108de119806b059a124411b8f1e859b01bc03d8f11055e0a8473a824f216e103c3e581098c26042479342378052268a119c06f00f63c4415782a11cea093c85b8f090466182c11b8f270ede125c00dc01b1e4508de1508e7500de01ec78882af049e42dc74e423380de01ec78882af054239d412790b700c208cc7938615093225ac672423380de01ec78882a11cea093c85b81090c260d2c78941cd8ad6062a0bfc28508b201ca03dc06d00de42dc1508e7500c200a44d18f1f011205fc78e807b09220f0c134825b04ca04247878f171e4e45fc3b89181065e0acc3058f191e1207248fb417f80da00a424f80d5004a0e8203dc06d00de0a8473a802900f63c8c25080d51e2600940848f270cce05fc787917f10d22362075c47108a901ee248808900da01bc85b82a11cea08dc79281091e4e0acc03d91ef265a182c020823280f70a8473a81cd1e3203ac03d4237878601bc85b82a11cea00a401280d509463c9c6bc882d0f0223ea0fdc2ad059901be78a806f1e4a10a40fd806f1e4a3c740848f2708623c6c1df82a11cea10c478d8043093210244168781046d0a968c082a8846f411478641fb83f63c440378f2502123c9c30a85b083f7182c0378f2522fe090416a838b05521a0c352843922b101be014802500de07ec788806d0796127c78e860f004e3c9a0fdc06f004a00a430886131e4e0a9478e406f854239d411b806d1e22095c46a823700de01b40358643143a07ec193870b0b850c9e11b806d054239d4788825700d63c2419388c71e2d0c9e11b83b103f70a8473a806d1e22095c035856d1e320aec0fd4237804a0a8473a800f0052325c64a823704ae098c1358f111e1e3c5c5af918103e60cc424783270ada368c78d849f127e3c7211bc5111e4e009401482370c423c421a5c34b1df108de1bf85111e4e00941508e7500522d7c11b8f1d093a128478f8f23078635e441687810b0646045c78f0e8b070a8473a83c31af220b43c080250e16160c03c4237804a08da1bfc025005218a478883cb22fe3c3c1bf85c5054239d40208ca7093a3c7a314c5111e4e0094014862181aa0af401282a11cea00a4247837f0ede17161148f1c86ff0a841bf4511804a14422c1c2a11cea003c64b8c95000a010c0208f1b1e1e46040f98da306260ce431545118052009a150c2a11e4e10f4792802500d200a40768cd0854310f479282a10c1e373a166c28505990a862158f1d093210f479284331e360efc204882b13fa0a84788851121223c547898ef904aa339c78b87c71e1114464a78f12854314444b5842b1e3a126421e84331e360efc204882d01da019c7868f13057209043e08795216e3c548bf823d05422ffc16a4511885610f47928689004a01a4007863b0a22014c0f980390bc618dc38591808a231a2421e842b0c7610cc92882a1887a3c942198a151e1e10ac78e84991e360efc2048825241603b401280291e260a840f78b5f093a3c7c16a828305290e6e1cd8188879700a46d6439b86d6324a181cf130f820c4c78a90b7001e00a41e58f190a220e6c181832f06620c9c78491b10c622a82181c3cb06063c62288cf191e260234785920106da232a1e5c07106760cac0b0439b8f820c4c85b800f06d60b94649881104e248e470f91b106823c22181cf15062642dc0308071001e00a41cd816f02c10a068bf8f0f04a3035c9148f12846745fc787422f849e42dc47741fb9e12072457a41f98bb6181a0bfc041216e01cc3bb924b1b023c4a084cf2502ee160c79286211e3a182c08480ed1cea05fc78a84a303f63c4412782af1e1a42dc97b902b0f7a02f4119410989463c94014822f1e4a160c792817f1e2a07e421e8e75055e019478690b7094600a429284311e36010c49d80d5021202340dd8f0a8213128c01480d5217204248be42338b8a079a0fcc4a3005207e48598f10845f07e478841fb8c461ac20fcc623128105fe792817f02ed06360778ee682ff188478e86231e2210f473a860b08623c6c021817f1e2e3c3406f862d208905fe02183bf0052094c81480791e121ddc03591b7004e0424204417789461ac20bac0691ee1042e0858f1d047a182c01481751e4e1a842b6893e82eb01b401486231e4a0094013410b805209847928025045103ae92580291e26199c0758f1d0c4e26147878d811e2a08f4017822881d7125440c86671116157c41780eb0c162c5a075c6672342492c0078029048208f40f5828106d645ac90a8f0a817f108478d804308523c94012849f00de00a406a8229154e035c78a91af00e63c3435a86650eee1dfc41787f30ef6223478c40b780363c8c24b8f1d084e) (ReplayFast.packedGroup 6 0x161c41a485b8aa6216a1cdc58907350c9e3848326928318cc91d4457a386115a49dc0d916e924c60659016924700f474749218a7a3bda479c49d1a5523be27e932691b30d7499e48d58a723402466c67b16d9232e0418f34918f161c93848bf87160aa245ac54f1a491c9e1788726916315fc8ff489d81c232aa44cc353247d223e173920c911b3bac10e488b89964544985818a846f15c411b488780b64552424c0db13dd0e760e1839c839b0a1c42441a583a603ec0d281cc910b0ebc3a147dd8da64092323c5d10c8e14a43ee48838aa633e23eec7dd228521ae0d7829290b7049c1fd84f6906b153427a482f871a354c705482b88361c24265851890471c0c694481196121d4c58647e18d0a31aa3efc58725d91f7671588408cb7196c4a447cf8be639443b547cb982205cc4fc47c98f92310c34c8c488f931a343498c408f8f311c627868b18991f061ad9347024a456a3d7c6b10ce11e962c684f28f2b021c6be478597b6400a3bdc5d924091dbe32692888ed70b6417d4749898222146a146a7a3c6264a352c20723c622b2350c2070c922f5c17e469d9f520d2234dc38906ca0c2436a87248c570b74498462987460b9466f41f98cf607e22abd2df26691036104886122ba0c9682485f28497092c20642cf859e1cdc2ab81d90c561efc04684af064a12cc34d43258aae076431587bf011a12bc1929105019d0c9616787370aae18a431587bf071a06dc25783250d37269c5a843258d8a1cdc36584af16a2254c2a1851f01de469a167c5570c52076431587bf059e0eac0c284bd20310b3e2ab86290c561efc1c681b7059e0e8c4b38ac70e16308c371832501de0eea347ca830cdf1d44542466d8eae18fe3a98a868c6b37ec8c946318e22464a2abc9810b2623342ab8ac68c5b06f40f0462b8b0a162c80c462983b22d4c04687bf1202161455d46258ba21bf4361462185b23c0a2e2c3f71da9170e0c4818f03a615d200dc495003513ae08784ea8b630d8c48c45a186c634b22c1c4970b8213f420390470a5d15b612d8c0883bb0774990456b892637222b0c1b300aa06c20dac05b00ae06d228bcc992645144604488f28a1f0f6c490450981fe45b222cc0fb0315114602a8fb0889f015405544498a8e1142207c5991855092e12582551d0510361258e8304a6091c76043cb8b56412a1d0c67d1cc10e6e36286cf1cdd0dfe65f860486df19fc1c282a886970d2c861908904923c1a1a5cd671da6098c837434182820b9488e430f871e4ab4187433d87b617c219cc3891a090cce2ec865d24b50cc61c4933500b64bf2194c4d5083a147a193c5e3083a18da181c6030e7e2e22168c2dd06b64582166c20712490a8620d8cf285031274240846a80df01bc7b68f57050a3daa138c381076909463a083b4846f074c94142338da61b841a342318dce250a0b7c38d07020622000c72b1d520002036c06d02dd08be16c82091fde09d4831819905f5082e3418606828f09d41b741178a5246e2085c1171ac5033e0ec85ba818b19fc33b40bf88c22dca05bc6df0da20d12057c68b0bae1f8203dc38d076d01be03790c5051241d2037c28b050e41c2014c38925f9006e1e08dc4801f1aac35884a90ced003624080ae8007000c11980cf1e29000e00182331e2a0a8473a824f001a3c42001c0030542003c78f801b1e3a01ec7848e7500523c4405f80b71e4d003e03d8f0905421254249800e805300a487c82a11cea08cc78a825100dd00361198f1500060a8473a800d20e500a6001831300523c4403d8f0900de0a8473a80ef1e1a1e1478a402980de0a8473a80291e1e03bc7868f1504b60c0a014c01b1e3a07cc03d82a1047a18cc7938a5302c5006e03d8f090542126424b800f80363c9a006c1f3054239d411e82331e2a09a479289850c46189478e400380de031406182a11cea003c64b8c95001a000c7888029028e0cac19a833d1e2e099412f8f151e1e07cc0b7810b1e35051e03782a11cea4604787825b23d5042616f93448053051c0018f11217201ec784806f01ae0a8473a806122fa0014020919b1e1e0c4c8c04003805201ec784806f01ae08cc78a80030efa1dfc3de87f31e1a0b440de844e800700a403780d7054239d40398147000604220a3c07b0b423c22084c02900de035c1508e7500c2051a014c06f0542042473a400d80de47ac00682a11cea082c12d824f00523c3c0f98f10841701bc06b82a11cea01ec7848f190392082c31f8f10841700341508e750416010487c420b80f63c2478c81c9054239d4030806f01ae42e48be4029854239d4127823b1e21003678c806f23d6082c0428f0b001a0c4c03d8f0903920a8473a800f00523c3451387df0f4a064c138839a84170c4c03d8f09039201bc06b82a11cea018442e91fb0f6e479c03d8f09039201bc06b82a11cea0184007802901de3c3478a886b19063c2c7be92c482df07cc6d14109849e47aa03dc06f01de0a8473a8f1502de3c4411787bb00f6042478e85131e461424790806f01ae3c340e085c103cd042678a816f1e220abc1508e75049e01ec27d820b0eee46dc8e681090462005c205420b854239d478a816f1e22093c03780d7199505be03d8c97192a05140b78f1d0a1e145c4b1416f80f6051478a806f01ae0a8473a816f0eee112487c416f80f6051478a84fb00de)) (q (ReplayFast.packedGroup 6 0x1954328866e9d6336041db47e58fca492208ec11d007109c61d182709d5b15fc2e685ab1a513a8e36e86389d3b0fac4fe4e8f8eae443a73ac35d0ab220ba737c2392411398609e81669ca30e9c06a4e39870a4c1a715c73d09e5135626a8dc49c3f2d5c6d845378a6e296a70bc5611a35029e0538591036520be480882f24c1321e35480d492eb1aa44ba84a5190d384602b82209c17492426287e582e61f926f9c4cb1b8937ae0c08d809b9f45ac3df4d05872634125d9c1d50a4501a60348bb289b701a426d411380d2044a434c06910d1332e0348cca992b01a464a488780d2221a4fec06913f92b460348ad0946301a4518482f80d220ba1bfc06906fd0c3e034830e8a1301a42844dc980d23cf26e2c0691fc1268e03489a29b4701a46d1402780d2009a4d6c0691359252e034894a9b7301a495b4cbf80d232fa6d8c069246d360603492f29afb01a47dd4d7180d24d1a315c0690c552d5e0348b569acf01a495644b380d212ca6a9c06925552a9e0348aa69a8f01a491743ff80d20ffa440c069110122d603488b496a701a45a94b2d80d22cb244ac069112934ae034910a81ab01a406a4d2980d2441201cc0690071134603484d09a4b01a48804d1f9086139a684cd0924b1236606382d511b1341634280a70551137601984dc9a0305cc04c819e90af481c06240b18162215c02b81f891c708244714cf98dc618be034862e99cf14f468743ef87de1e92672c2392315337e1df83e29977085434192ae921f0d8c48749818cfa16244814397871a0eea0f4c2db04560e5c18e41e381323d42059c1e90166078a405c099052501ae40584e680d326041b4806b00d215740b44c978abe119a649c1211a5930361268eba97bf1c0c392464787b6191a5bac317062a3f924eccb75215d08be42f8867244e1fac3ff822e91731d5c3ac8a6a90631b7c36a86db0dc222e20bac55313b21b7c36a86db0dc20e24094836322b620c437484f702ea2f7c191896302fa059c21b84250c792f7e4ec86e106c60e245ef885b268e0fac64b4bdf85c22762390c5510e412ece37492a109da221a57fc5df03e6180a557c75123e52ab65d98aff0336065479843d38e760eea1d9c00b1b09076e5568751155d024e21e80928273140409c40119d7a00440ed409383e608f402983d303e610cc649811902b22f7c1d9807f012604c403491810e1632ec1d38c0d18721d4c641ce2112fd30e6710898c981b00e460680d5082a25d2606cf3d00721054886863697bf056c1e9c1f307a608f24d2ca3f1756194c5d146ef8de61bba453c75114dd0f4e1e981f3086610f41b18c9290d3498c60643d387a6024c098843e8bc730f43a98c3887a710cc0f9805307a5024e21981f300a610f4049814d02a645fc1e9ccdf1925024e0f9823d012610f40298069230210ac5ef85e304e60234045808f004a21a4141900f1e5e3f548048fed114e3f42049cce503e610cc21e8c9300fe014c03491810946024c4689137119a1cf425f8ea90b99024e16e835b19060c1c31984a303e609cc049912305320f4c5a840938946024c46c80d481270a0c046808b011e00944d28fd1200a3fcc797900720123fb47548f4700ce1244156809299cb07cc219843d1926014c0ad815f19bf320c16e823a99771c2c65d4cd189c6160a665c9fd09ed32ee16e835b068d1f06271804b07cd0f4e04783d30f8132ae3a88c998eae2eb226dc72d09b5325e268934289b71b8c089c4db0225325622484d52275044e26c8038808b01140894c9380a608842ec935287a70f4c96e4c8399060c2c39f88d094a314a42968a508bc71c2c0f98ff50c6e09cc11085e3071e1f02645cbf70ea22fd2641c1f304e608841c7830a8767209c4a48fb8827312641d9813898ef03fc08c8d9504410006000807698e7400c7d086068c4b081c8ea862498d703142549304988343fc6138bf50a4e2f42615c67f0bd219ca112c225026d308e36e9139235e15d2604c58f18412f7e32e8ff497af13fc1ce437583a20dd471c48db81c209a446d8c8a979f2f7c60c4b8fa2be1c6a4e0c6e913812e261c0837696eb0c648004b718e4e287c5b6c205040e2a425b5c75313752da64fd875313ed2d7e5fa875317f115e62bf85a90af106660ea83b4822703d40cc8112968714049914b33835a06dc2c28bf0810f021c15691fa8f8f1f243e34b29966e010c6174b199286351c9914b1792ce3f9c70b84f495ab154c40348058a4a059226bc805111103f62a3814502ca2b5401984d701fa11249594b0d8cba3a5a584c4a908cd2bd6219934895e300d4011812e95ab05140b2934900a204ba1e2c3c512412b465ff925c954310a47084a898852146a1b8c17309860dc2407ca890f750dc64078370952b43ec3d349c595aa27140878b6a9513479c1ce48a7832e06ec06d88a694bb12549154a5b899634d2529c145089128ce36f869c859b0b641664a318dbe0ba492e49c396d2270c0878ad0945f04fc7404a2785760adc8454a15950e1d54536451f8daa147a505c103250d170e2e1857a8ddf1bd43778b32940f1d643a88be68e03197c3808b5c9403166460949fd8236049c01c484983762122224c709089127be0dd92e483bb010c0ee4985892e281a4b9ca891eed25ae0438f3a91f7038447d495b8afe41924a7c38d21cd250e2488a5c906b) (q (ReplayFast.packedGroup 6 0x13a279dc08b0551302e6058f3a9e2b14f426587a49dff19747a24edb8bae1a647eb4d6fa35e455a56fc5810e452b7634186e71add1c4e3898add0a562b7a4cfc123070a48d476d89fc871f0854476838f133e0c241f683fd1acd0c3e106830e9dcf0e1476dc2eb226a39ec22c4e9d87e234ac1ff48838b16048c4414dc5899a42347f54db18b0e1c8a6bed1031b892de632e8f468e0303645bc450b8e12142a379c6f30e01073606c81cc87ff0fc41ff4aaf955e47426b5c65d249d0a8632e82a099cb152474e49818e562602505c5e519c9215e1c2885687e317741f84337866e282a288c0670a2126b604589ac984727546be4b7980922de22b6c0410ad925b6071896c8b47125c2d141e581c607924bdc67f12f529c60708efe894f129c5384b4f85ba4cca4e6d2311b61272e4e6852d0a56272a4b8cedb08d2034c4b88ee695d30174201411d823a397250cc7110ea246742948bf6823b0fec1f5811d106313447fe464b8b1631ec07d87be846308c490d406b8eae01aa29fc53f0c951c5609086eb0c860d8c933833910622afc20d805300ae4b9a035c63100d6286223cc83918f6024423c44eb8252390a118c12326b901ae321806b1e9a2224611406b82ce2d3c2758f4d00d6048c118406b969e13ac3a8871502ce1c4486a82d7233a2fdc118810d00d508c61c685590b16173425b8c7b036235d40e9816315d208c40724b4f9ad615643888363105e2d3c4f24d6b82ce190c2ac890f06c60e241dd8ae7197645c2699c1d90755347e14b8d6a98471d444adcf150cdd201e2a588c5100e13344ad8f1f07d611a2415c53910552d3e0b384eb0c6215640128363121e2d3c0b48ae7028634a25a7c36307120eec012864300fa2afc67585b101262d3c03f8415112a0b525a7d10d0c752b9e0b48ea7250d2afe37580250c8620c420a8d6694b72fdc2628c109433059c78d464b89a6169c8ee44eb8e2227b43ab84eb0c961c4486383f90e22286429c8a5b23252866388919307f2059c38886430a96158c4628e2b234a04340ff82fd0fea452c3a88989175a2fdc60887df0b263b62444d10d249d1c4e296852915cd192e3ab864b02ce1c4431887510e2a1c4c863919d157e2d6c4fc8bad2696043c04c87fd0f66210c0cf84e7111205b45fb8d33182113ae3ab864f09d527b625b919289d713ac374864b0e22407434387510e26464c4c48abf13f22eb42a58587127a02645c982751ed113ae32584eb0c9f12dc31844eb8e221d4438a8713218e467455f8c3b13f22eb41ed820909d5192e3ab8ebd0c62190c3418855096e059c68f853f18463d1c50c91a5169e192c327934b021e1ff43a8871310862224608464f9332193c4f64b4f82ce2d3c5144d1f82ce1c443a88715218e46745fb8b5b13f2043c68f934a9e9b1d44337865518752d3e3278b4e9847301c2d3857f1a76308c3004f4797fe3d1611d82a09d4f05ac07c816896370b5c58d4cc98a7233f25e7c63b216218e4210928c8b2f165c5e74bb7976e14b466442bd857a07c4333879499770e3c65d4cb78d9a20c2506ccb71d4e28348094f4184223c0a522d1d714892cae3788b2a8ec7130c3b14f3da35e34ec2204f3b92e20c2a79ac30b07f60fac6b34ea38c7646bc7514f3182861122796c1d903aa146a751c5750da63a8a692d2571a493cae35e85f49c3f0e0470f4f278aa62312792c75115993c8e3a889be85431c241504b2b8de61bd45954f218b4e1f7a618c75118613c7e76d8d0e9e3b1a144e04f1b8ea22d6a3e5c7cb172537ce3748df29e3327f46004f178a8620ba787c099021e000a77bc71117793b063a88a2c9a3f347c3fe4bc982ba0ed21f8c3f1136d192e325864f17913a5e02b805b036d28669198a189cc31c448ce4a498b1645121e7c27502e640d21adc683225d0c0e16e812925f5059e0b3866f0cae193c76041679d7a17640b382dd004a190c1ad83030422086452487310e7e19ec6ca8d71079e2bfe7fa8f0f0d5d29260b38ebd0c861764181821904220d6c38586310c0215647818bc1023239820b3c66f0cae193c76081670c6200942ac8afe82cf3af432181671d2d192e524864b14952bfe39f873d06ba2b461dd8a1b876a2cb42e6416786ba18c42ac80251d7a23441f6805f1aa6176438586e70c86286c5ff8ad102ce1c6477b4a1b91a2017c385864304362bfc2108cf28cdf1d5c3374a199432192c50d4f158c9e3112788c0371e2138ae30286090dba38aa789c68315a13c4601a802322f61a0c7814a51a1fe195c521ca5114850c0e1ad83029e1b378c88a8f0c9e1f127c2518ff49e1b378c1dd4f0b89a23c264fe8ffc88af115c03b4f03804a190c4408cbf0c013be61fc921a875305041d4834298ef0d741d3814106852f06212809319e52ede5e0852b176d059e09e870b0692024c0b387a918ed3bde09e834901261f344e9d2a102cd27364e989cc8063175c0184e9d8aa6343c74e88c49dd73fac62d8168843f00dc011821e97f7007c0564bcf979e2fea773cfeb094e3b6e26685810b8603ec2bd4ba593d22acc04c8ba4977701640db44f58dd21b8c39984f488af04cc22b4bb18aea1ce43714a4597622eea521ca430a562912096c345170a0d2208ec12d023938461518e11054d142e36e850b0c6d3b5676d84f49d9f076406a4ec18ea2311275ece8f1d77) (ReplayFast.packedGroup 6 0x332e2a78bbc98e70f6c2fb4c67936a026456d4c098ea202dc5fe44f98866056427c4bbd824620bc5de935a97fb1d5c61d4bbd81ca056463d4bbb8a4a42425dbc5430b991a760a4869c9467047c5dd4a1980aa2592501c4cb0a7a332a273c9011a5102de27380b71cea18c24ebc6dd0dae28ca403c751176d02de31889d709ce02dc1d183a714060fe42c38723100e3974267846d0fb1280e2738a0320e603f4105c757143102de5018525016e0fe42c387231cba231436e820b177a488c93c85bd0fbd02de501907309ce149405b4a0397fa0fe472e86dd0416280c602d2791c2a34a2501cbfd07f2397436e86070e7e280c2734bfda0e641c45fdc891110502de1ae83b50e7e2c3405b8433218a05aa5ded33709cd03f61ae80fc880310041f98f4c92e33c7c68788c5078e25c22bccbfb0af1235e2c5838d11ad2aae9508c7291071d44388888291231c4486383570cdd02de1da873f0c0e182430e80b691071d5c863919d05ee27e23ecc54f0fbe3c7c4ef464b899614f4386814524ed15e62c5864b1b9d14b624e857889cf41cc84a90b90cde1c44273852d1106464a296c75711222aac3418c0513ae139c85d82d720e21b9c38887d904161b5c2ec8a490a591f664eb8c0511222aac34184e721760b5c83886e70e22319c586852d977a1bd42968c2117fa306c261822d0bae30243ec4c67949210cc218878a9123139c4eb8aab0d061b9c85d8c05259641c437a871b112220046338a490c61319e36b807704163e7c1ca843711321ea463383b10f45301655584e715bb0e4c56e4aab8c622aac2738ec1217641c48b491f1211a1fd4292914b24c21d443ab85931e492aae85d907121562aac602908c955742ac3ab8aaaa15742ec8389169211a14943a890918eae2f4c29490ce9e4b2eb45e98c4b0ec63042760c4e71adf2ea43184c058eae1d446024ba98cf61cac3738a48901b0fe485b44e7901a3b0440684e720e63c92406c4e706aa41cc1a9909085ef043c40682f70e35139e3ab8f1b1752139c73046c38afe150c96b44e7a0e61d5c3b989d70eae1d4462589d70eae18c485590710ea21bd49a587ff112e1c6c292810f0ffa210c27382d71ade438c6228c110bae130c36150e38a4a433e2bf92d717ed35be85b83d9114246446b78bf6a18b3a9c7d048a1821e22849a550bba0e6435285cc751252142de32e925090d721ac3fd508d8dea4b648f84ba98c621b9c2c383f90ac6152c391916f1cba231471586dd0cba082c303873f211a385412086e10dba1b4c0938ba8a11b1f7c250908ca12b4254859c3551e4b0d5c7925095a1220d4c76043b98b9a288c1dc50918ea2287a846ca23076d41e608789bea0eb0f645f447af83a603521d0c4610742128c3d75073a04a4cd4837d06f05be16c2838c643205e01aa837c36307123d42834c75717a6342465550638eae2e4a76cc6550ca22a1267cc72b19f130d6063926e97472fac6018c351db22e8a82ac62326712ea65d486e2a09b194c4fb4ba983fa134255acab50c9a2eac04c8abc956b2ea404c8ab4941f266c51f8099141d40e608c81250071347e73d818a8bd744942f54b33947e194c5d54a7f94fe194c6244a61981e194c5304391949a40e45e242e38722499c090836306720b8c1dd83b5166629ce02b8d1e8c8f29cc3238a3c95571d6455550498dfe08b4324930d0fa129a62b4844314d1411e51c8b910ca62e027d2c65d1f4940d611f8fb91f5940ae8df8bc4a0530fdc0fc4647949629543238a78a04b0d8c1c74a4398b640b24f1c3f903f1149e5218a6d14ae149c52649d7a05e10c40fc49d193c6274429389d69fcf110424e8fe6a02f034c0c4500f8c8623340354f35896e4b32745d14d1a8530762ac8eac97df14e42658c0109ee1d0479a45998b322eaa5e5cbef1796149c60e410985be04248079008972f2a745cb809913a13a167458e850005404e1ec8e5c8a3b130c19e45098072142407c851ca01f0df40d0836ea01325ec02a836ea00312bc3d749c18cfa27027fed1351ffa116219ec3db229e0cf21e5c3cb01a93ff61bb81d122693fde24286869faf17a47eb4fef955243b27f6c6d30da20f5a7f3c0ed097d3f861e684110f5d25964b282a28ecb1cac3b249c18e562702602cbd30a5a30a25f0cbe118092ece36a86e103b22eca7ebc5e70c5e449c3584a01882611022ccc3db17a116565ad87551681103e2cc840f140216545fc4c27984e1d546274fd186c64a92291c52302a2146226ac72b0bc2440c26a80389f8f4cd440983aa9f87484c03b91c3230e472a7ddc75114ed3e9e4ea87169da73e9c8774ecb93aa05f2541c587225d184654186110c26438a541d09b0c1e4292454c8a91d96183c76946758cde18fe31f8a82801f003c339462f8ce619d4047862e86cb0e241b283ba915318444544acfa50e2b3a7d8c0db237939f68358f5d0512422a48bce7d122e3fdc18d90a08fdf038415782cb0fde48e492192f49f532b9c1da4fa784a6430a132c26504be094c8344d25894217324bcc6dd0da63492177c97905de25327bec753175d3de65fa8c0f0b36313a7bbc68113813dc63ad8b449edb1d4c5ae4f6b8eaa30ea7b4d0e3214a184c8774f5187760ed493c83aa95bb1cb456e4f4d997e354c49b4d6f8b4e301c2698d6e9e8f043c17e45f190c220fc2f88f458d7a)))) (q (q (ReplayFast.packedGroup 6 0x46741698395074e081c06a822f1cea2da2117c10f0ed61fd4913923d02da05cc296915283c726a412f88570bda0d3c10e9275072e08bc12f885715f618fc8ba84b70ca6099c6028bab203a078a1cbcb61072d08be11780fd8c8e03f2117d275128a2a5c31f917516d208bc4c4872b0f9e0ee48ce810f0ed61fec43188f1096e242e2cc875314450ee62c3854f0fbe128448585bd24f20ee23e7cb6924ea17b410e86630f9e414c086810f033646747ab8a8b26b508ce321823313c92bee826899a953b2a1c3248c469353097c8c94911953a043c4d444d38aba4562132cafb09a5097e1a787071221096612c8265181a3ada12cc259048e097c7624afb8eb62be63a98a6e952f2e543a98b908f9f431c8ba8209152e1d4c5c88c430ba21f3a54bcb95152e311a57ac2e925612b165be875316fd2afe39f83ba8f9f2c3c8bb87ce88bf19f44e2845f07ad2a7e8f48918845f08241174a978ba21f3a052c38d01492a4657c8e0715c5288e5d783db17a905060a08168943319f466a846114311c9e3a8872690af288c1a78857071218c453dcc050775215e42b8a230bda087425b811c8fbb05142248c9504721f72535d113102122e639588b894631a1414c811c8a17022c15344d38a522a12119c145083611248b284d3046640642854a238c62288c7108a25921e0e9c6944a238c6217b41a7838b076a0e9c25b811d0a8234a222ec45d24d5286e18d8c9c943340043384923987e248a4e4c9c905c5285e10f83cb05c617b410f83cb13930e340908363254a02946b18bdc87973aec84a83ca938b10547f049ad91ae221a4a7c6cf21e1029608f80a487971c448c984b70e22464c86a85ed022e239410f83cb0ea2253a1e5c58b071a3a5c11081f70cfe235c94a86cb252619dc1e58f3491af00dc8c1457991ae15e48b549ab886210e427948e5843a045a3c5c3830f151bd647287de843f18c425b85ed043d14a63aa8a6a85ef1ecc0cf421f8c6232ac75d90b9043e0d54337421f843e05d417b421f8ea21d5c85c86f505ee0e24388811d03fe087c10682131c4227e48ce906906c6243c2ac851107b614a45dd8d71101217dc5fb8c11006a104c43284c31e5a210c48c818b14f5087e3a887570e220bdc08e91db043e3ecc4fc919d22d202641b18ee48f1734b416f8ffc85ef0bdc655422f845e389217bcebd0ea21e2c3a8871121aa464c08e82f7043a05c44a7497b85b22c6a4a7c7570e2219bc5ad8fc913110bde08e81ff05ed249650c82a89237166c821491987b613a2485c6e9099a223c67248b98bc236e208ec711023a464a42bcfab06ae22e2323c54f15ea14da08ec117023a4cd4448411d822e0d3c08e8647212a1bac48c890f0ab21b8436d86d50dbe2b9c4b1842b087a18f2323c117069e047448589191026243c20d8bb307550b865128856823b02dc08b834f1216246440986e105c205f408e890f0ab23f1c0ec81d5267e1d5c32383551e35242e84a811691cb153c79088c508663fba42bca1706aa2b123c5d0b3143e0d4c516472791ca0d5c48542e3a4f60b8a38ac5d120911bce2c08dc4861f008418746bb85ba2afa282c4fb0de50fbe26783ee89571cb4395913d00ee12ac80a873303b216f428287350762286c012842b08521e2a32bc72d0b661cac25b90a700ee12d4511462192361c522eac58b0361168e21b8bc089cb1cb45d8436f85ce28c2161c1b701f62fc208bc0b71d7a19bc1618751022e30241b78711040e418c16c892513110dbe33787110eae26247e4894516b50bde388919d05e20f6c2fb88670ffe479432b907905f9045e3188c090ea20b0c08b817105ee418c655866f0e22081c31083db23390bde08b836f05ed0f2e480858b20ca0f2a1b7c901252a1b3436484e485ef4b444bd900906de0074011804f05ed0b0e31890d50ea202dc16185bf06c6243c2ac8fc7037207540ec8169085610f421990e121ba43a42d190ea89cb19fc4a792d106de31ac4d684e482e31ba40b8451186c60eea272c85713b638e42548dea87bf19fc9828e7b190e003a17bc55902d63ab496683b110ad0b1619c85b1024a2afa0b8c72b0cfe2a0a08bccab0e22464c3a883df02e24cd408b8ccb02e20f7c3a882f70e4e45a43ab901d13f2026416242f782e24cd486a411799560bdc08b872702ce139477b875907b618849238b7e89cb0bdc08b872702ce139420688930baa219c3ff82f50d76144438d44e582ce2a7c1ed8621248e2a5a17bc11702ce13945cc89c905ee14a407e8b9c89cb059c39384e50cae1fec43185d58bee17541ed8a4e8caf48b417e89451389175647883db1cc1139654f89ab07b6043c794411782ce287c5728a9115b60f6c3ac88f115f62194421811715de03f427285118a4a0d7441744e587b6139468443df816e05c41ef87111cea2aba1efc0b702e21d445d28ab3266a2c0453b8203203a0b161ae8f5282e302dc75e817085873b6453b8657187505c6318866f20de1d446048b6d17fa153c3ef8bbd203a45a46558711218e4a44250875713f2319c940809907b20f7c3fd87fd1eae14dc4638f2710c606bc41b87b30852043460885bd0be60a4c23b8f55033e05c40dc85d5058a0b0c2884c678bee233c4338c670ffe4a025fed06f0ea202dc5fe91671a1e23c473083db1955343e43387ff0e221d5c86392811e35) (q (ReplayFast.packedGroup 6 0x23bc850818d0326065c81380fb1f2d021e3bc921724723b1c03084410b6e422c04381cd074e065c2b8902684b337bc813418981861de490b8777249603b4763905701d23d740779093018e10a425c8f3d0cca422c15681cd050e064c0cb827f204e0dac753818882031de490b80e91eba03bc849909d04b2426c2109099020231fa12cc0c3213e1ddc8db80b9214a4c8c81b84fd0c162b1c85041f18b824282061d057017242940f88427018508de0cd81de83e307040df81bd2142425c7ed85072545030e84d877d0f7a1ddc8d080ed1d8e018482b80e91eba03bc84980d7018612441d3909d0b9207c427d85071fb60e744d3902683e3172411b925f204d030e91c87dd211502e60779093056603b4763806101d23d7401e808320ae035c82287770172428424d81c110b902e607780ed01d23d7482b8ec7007a41143bc9217212602e48138197031902e63bc92170eee02e484c80ef21260acc0768ec700c203a47ae803d0106415c06b80c310ba06f47ed810b08e6427498f8193031b0734845410b813e0406143908a8187031c0618499092a426c84e89530ae212cc89940d185160b2a05cc0ef21260acc0768ec700c203a47ae803d0106415c06b8da51b4e108484d8499085e41143bb877f236e25b442e87f3212e07040dd81bd2142409c7ed806920d60a2c12c82ca80d303b40b58101018601a427d85150a1a101c1de888680d3040407680c70186407c19b833f1b460f240fb912500d215bc26e40a799de33b43a140a583c60f2c17040638c7218f425686ae8037075c969400b8dae1a0c00583f70c01002e36b90db0e6a0294341800b0552121c6c5400b8e6a1ccc34185fd091a006c00582a718a6127407780d4801702941418809224210f403b83ad0f421e8c3c987c5224606ec07187e70016199c24a81f10f39006e34187330bfa123405280d1235a1cb43958471018e034c0dc80a7006a467c6c28d5f101207645c2843d22461eac3d087a30f261e443eb87c50fce0ecc3b3801b01c6018c934869e814f1a0c39985fd091a083c0528283120a029c40481b901a6031c36b86d9224210f41eb80770f8a1e843d18793080a09840ec8b85224609ec0718e550b4a0af43ce40a78bfa1ccc052847118a6448c221843d0fce1e3c40a87ab075a1e84033849900920ae444d8792814b02945618393014e2ac408585fd253a05b421e849d0b221b9c3419137096e10e435589a7115618746c081cf18ee05a40c687930fce1f343eb80b90b82163a052cac307261a0c6b180a701f6029465f90de8217042c561c08f07ee4a72558c5910dce0e4c3b24aada5de1fd48a58a6894f71a0c296486b858e47c4101886a94cb05cc8c74a578bea210c7a24a13889a3e2a4f4cc470ea6310a4ecc0df1769181e37386070e621b8a23cc865021a11e238ec71d190d08be087822e93a30d5c56149cb86a20d5457649a994ae0d4c509439f8ae24d0200bc4a11d9d001e24c8615073e2d3400b8007185e10224c6cfd316ea2762486c0df1219258665f89b692af13ec2af85b2922324445474955843a365c1afcc2d06be2f6493a8a8e927349e41db435f94ea2f64558427186be09c23a5c2c704061d2a482c217041e00e2469c9cb13a122ee12a826b1d9121e6770909704ae4362434c067011212448fd425984b2353a23fc415196d103e2078a1708fd165e375893c88ff11fc2cb8bec874319f41d0480d8ea62d6229ac6e70a69186632485d10c310a7e28685152249015e02b8879257a0a7c88847dd81ba021a3e4c5131ae91c9e8d091b70a06125c7438f668d03151c6ba465b9a5a4504110447f8b2e2f8223ec47d08fd192e260833c8c6b14048b9462b92aa423a29ac6812211134e03080671dc50646257819087ff14d45b443b98066007c11143a7a136125c85041f180ca07c20f1c9a907720e2426983a703c60d3c1ff88ed14f50ffe6fb896887730e9c31583ff0772240431a89950cb61c9c06686af005a0074097808b011a24244bb897f1176263449c868d1ab918d600e802f262a086c40643ff869e0ffc07e863487ff0e9c04691cf0c562654065808f07720d8448087d911220ffa1dcd193077218ae1d381e3120a234c1ab84d312d10ffe016801d025e0334359808b011a24244c689390f92357445d43f181961524325430d861a016c108869d0c550c3616e86eb061a0c2c10882190e6a1a7443443cf8f8e1aac8ba8b69152e26241e79152874f26a43ee834f096a0e9a0f8c1f1056a1e52085c3f102160ffa34ec6e70dba1b5c2ee869c887f10fc0b043ff97fe00e410b83fe8d3b1c346a9869d00710e9e1c583b507760e9c6c049478d06177c1078606925b2b5467284cd004244944b248f19242104c4fe48578e1a2bd21f9c5870a9e3c2c26883f309e51f764d488d91a511f3e98185bc8c8f0fe472e40fd8a8620bc07e45579efa2eaa296c5db001d0ee6330894884bf27a412f8b00872f1a4c61b425f821e2f1a0f1c1e310ae097c53241e383c628944d4426786621f742ab41e384be215c2f6834f03c6023400e802d011623844848541040e473c4968267120222ec556810d025e1dac2a487df0fea255c3238593229605cc8a3894684cf097c0f1885712c1078e12f81e3218d08be8e285f683c726a44a2825f10ae0d3c0f1838b116a0eec1da8a970c7e) (ReplayFast.packedGroup 6 0x1540c9801500d236946d380ad00ae1eb414b911120d6422c850804d03de23bc41280bb0031015e14185bf1b4a369c84980e303c21eec8fa87c311de428402b906b009a10f484590a31d1a07bc4fa411980363d7482b81a1204e06ec0c980150842046409bc4331d8d04662df80df03c21eec3de923902321fc48354119890e36946d3861f00ae424c84583a712d5042e217909e815310cc84c401b8232005400d909f01523f6c0ad81930b7e3b1c82b862d0f7648e449d40a98036042a04fd027002a16fc49d877d0f7a0276424905680370054292882e802b36946d3801b213202a400a8193013e11c42408f5d009203ac763815b0856053484f909b1fb6140409b809d0f0e479c1ce9027034611f209bc09f015212047ae811981b6415a075c93b01b22dda04fc18d015101463898a90802b02a403480150902113a00ac0a9003642647ae80eb1d8e10f421590a32136415c06d801520d617bc1df8f5d0092127403484bf08e20f9440f87871cfa027a00ac0eb1d8e01a400a842b2136056c84f814d1fb6140421e90a300a202a424e808f003636946d384bf023204dc528911717ea194c3268beb226e2f2a09bd1170a4d04662a28e81136e08cc4f28a1d12f235f2075cf5d0152127409b80eb0152127400a8069097e11c443e828302321e1209bc0a9093a00540759003060e12740348da51b4e11f425f40eb9eba01a425f84711cfa21f2054c0eb0152042e0a8909e8153006c84c80eb029a3b1c021810b03e23d7403480eb029a3b1c00d9099213a0f043bb877d10321ef405481d7039e428482b9027264215ac0c98471089d02a63bc881d03e23d7409b90a3004a01a400a80eb029a006c292844121323b1c021909d078236946d38229089e02a423889af20d508a609b80eb029a006c2928441093e07c47ae848b035636946d384888153053407c80a91f46202444a83011cfe104c1e885270e0e052a0f8c13721460094075814d003614942208ec721324274380847310fa415c8458197050e409c84981cf045104de075814d1d8e006c84c909d078210a484d8491026e3d7449d847301da1ddc27d84fd1032428422984a103ae3e6209bc01b213201a4075814d1d8e022c09b819320ae07741304137a13a10a484d84910036426403480eb029a3b1c02183c1089e415c23890450eee46dc40c88ef166e114c4ab90a081d7427400d90991fb603ac21c8429087a427c84d8ec70a02010c991882d0f02042e822905681d73f6c84e80eb026e427a075c01b2132056c2138ec72136124407580ed26462ca47ae88291cfe092c895810b101103ae213909b02b63b1c00d90990a064284075819320ae0626021878c81d71284213909b0922006c84c815b1d8e010c85183c100d201e43bb91b7103240dc305861118da199407584be826f3f6c29281370a02426c2158168826f3f6c84e801b21320624215909b26462094414921722560e7481381370326068482b8f5d0092036c7a441378856426c991882922560e74813801b2132415c0de8ffb026e0c4c00281f108e211cc6388f5c83e34c8c414884b104a207400d909907822c641f2855f043e116429981d303e10626292816880f33b1c03c893b1cfe092c4048f5c803710bc219801b02d1042e0d0810a803701a400d847b0311006e82b8421213610cc763842f213e427413d81cf04fe064c0d0801b1eba428407684a1194909fe0e78bbf1eba03b427d84fd25a6428213dd09d002a10c482b8421213610cc763842f213e409c13d8bbf1eba03b40cb84fb09fa234c85089491fdd09ee03484312146009482b8421213642742198ec7085e427c0c9801b04c3428425081d701a9006e27e801b264108de03881688247113c7ae401ba3764c8a00ac01b213208dc84e83c1002a137c0348553213e048c2278f5d009211cc1f1881b104246dc3c0893b1d8e10ac0a6909b16863f6a11bc015031b01a40c4c49d097d006e27784ed086610c4851801b0b6e12740c48aa920963fac0c38eea8313009403480d4803700540348421213613bc84f84df213a006c85084a1097d006e1e1858320ad00562a9801b21360fd424f83ef0b1a01a484c87a5118a1b4c36e84cb0e4a10ac20f84291d8e44dc8518bcf004a00548988b1521423a84207401589963f6c00a90568037154c84f847109be415c00d90990f4a23141df84cb0b06428425885b5037207640e981d70686409c7ed80f70a0204dc3cf87a7103a205c1f08a170a61006e82b8553213e137c243847b1eba42741e18189029a3b1c076858309f6006c850418988f6427482b8553213e11c426f8fdb0a020f0c2c1932316324284414855f094216e489581d302170e7481340eda07624ea00ad09f08e2137c02190450eee1de48d0881d07c6005443f84ff0b66428206bc5411359030e4f79026817703dc0a68fda8173065c2af8459204d021e0aa8fda80d3035c07480ed1eba3b1c01e82430ef2485c3bb91b7249602e485280ed1d8e03a47ae803d20ae03bc84980d71b4a369c0618087017602f40e081bf037606f48509097204e3f6c1678c5b263e0dac845810b213a367c239906b213201a4210909a810f1df43de905701d23d7406b8087020308dc7da40878186427c3bc92170eee46dc0768ec701d23d7482b80ef2126035c06381010312426c04384312132))) (q (ReplayFast.packedGroup 6 0x37c51380ac809f02a48528087212e02e40338a27009d02e68508057002a036c0718f5d2126022c01381d702c9013e0439097037e015c84f801b213a022400a8fb500d247ec42e881f0f6e03ac7ae804f0172064c0558471085610cc84d901b213102e60df801b213a022442e87b701d63d748fd881f00f2424c21e8433214602e484c40eb837e005408040ad80c202b2054c087212e0afc0df801b213a022400a8fb501523b1c030803f01be02b651d9044815302a40439097057e06fc00d909d0112026c76380ad00cf019c07d40ad803642740448057213e021c84b81bf057e026c76380ad01b6038c7ae9093087a428c05c881b236e404407d40b9803642741e080151f6a138c02587c107c617bc2388a7320d502b600d909d011206fc15f809b1d8e0f0400a8fb509c6012c8fd920f0f36207c90583e308e211cc7ae8c7101ca064c14189f300260a54845409b80c2037c51d80b8810f015c00a816b002a3ed402b909f010e426427190a100364274034809b214a3cfc5a98f5d011a11cc08a80f5204d026e00a8fb5010e426402590a12116006c84e82b901362cb4046808b204e06b47368f5d114a11cc44d409b887a424c84582b900364274333909921461ad407d90110c1e1a8a043c13701be00547da803f2142422c8228779242e021c7ae819b013607341418b612125021e034808b002d015e850842f002a3ed40349099094210ec21c8ec72146009406a81d303ae409c7ed81950311006e02b8427015a3d7482b80151f6a066c04390990096015c08c8471003603ac76340ad8902415c02b84270231027e89487a6810f10bc02bc0ed00ae021c2129098810f02b40c98057079a129404f9027010e42840e380151f6a03d40918f5d213e27cc3cb875f02f6157c2408466815b048c7ae80ed009e01a47b9405782463d74076804f00d23dcc04390a1213e426c07680151f6a027c81380f50326015c054409f82463d74240809f032631c4076409f825a15cc6d38da500d2048c7ae80ad2142120484f809f209631c45df90571d8e077484c412d9b4e369403481231eba02b48508481093a427c00a8fb512de1484233909921360ef46689056815b12042b881d3073e0a0498d80230bce069c056867f260a444455d4123a0ae048c8508087a13e021c0eb809e824703b400a8fb5213e036c0e0819b0b82078421987bb213247d447780fa818700547da81cf0186415a076c01502d5006e24080ed1eba1e1c3c491e70f7a048c813842b0035048e06d80151f6a066c0dd81de803700547da801b03a615c43a684fb0a0e4be47ed401ba13600547da80692142070400d92c7025d046608c843b1d8d046608c909b002a3ed403480df02461ddc3be87bd025a064c0cd8f5d263615c48508727025f3f6c0e789a2825b127403484bf0b7e17240f081c12141048e06f80151dae3ed208cc0151f6a10ec763803f01be249c21d8ec701be00547da9027037606540ef40ed802a3ed423884811bce3d7204fc069134502762af85b6810f0054402407981c6077a02bc8ef118627ca00dc4fd0a06021c84f4015813e426c04e90990036005421584291d8e010c03c40158ef2207404f909b013a426402b801b002a01a421584b708523b1c22790a3222e010c7ae80ed077a0f3420a909d08e62e9c1f240ed813e426c21490a3004a015c00a9117096e10ac0768fdb01f2027484c8da51b4e046437086d50dbe221c835824b0c0a04742f78a748233027c84d80690036005425b844f1eba10a485180250efa1ef424f80ed1fb616fc82b8849204e046428987c912b21c2c096411981da3f6c00a80f9039e3bb402b85cc81db04c40768ec7013e03ee215909a81db015c11b40b98086411204fc09d00ae427c00d80150b7e027c26f858709e603fc05c8fdb0a023a7c42391b723421c9c991839d2142096484e40b9802a027c04e8057118a137c84c801b0b7e01a48969057204e0534763804301be090c3bc877d103a1ef466f884908e2048a04fc09f096e005204fc057213e027484c801b00d2113c7ae809f213a11cc07d8fdb029a3b1c380893b01da1ddc27e88192142250c82b81d7017103ee04f909d092201a400d844f1eba027484c847300920efc02b909f002a16fc2808b3716322094414855f103a44ac42583e5073a14cc813821f01f611641d4818e813f01a400d844f1eba101402b909f002a16fc04f8fdb0a0204641d39057025e3f2c813412f901e212204fc057213e027484c801b029a3b1c49d8777236e23bc850931f013d046600d8057213e027484c80150b7e140459b88292256212c42c839d0a66409c08e80fb1bde400c85081cb0b3e157c3c5818e813b015c84f801b002a16fc034842121362efc7ae809d213a10cc763893b01da1df427e85010f7a42847ed84a103ae415c4249027011a035204ec05708663b1c1e3847b1a76023c00d8bbf1eba108484d805d213e24ec3bb877d23421ef4425809d09be100c218902f023203e407d8fdb204e14041ce41199a5604ba04ec057213e006c00a85bf1d3e14bc7ed84fd01f242846f7809d204d02ee5df8f5c80af156400a401b8232426400d8f5d20ae068481381bb002a064c2df80571d8e010c042c0df124e078202bc42b002a426c25b811921320efc0ad909f00ce006c7ae90570342409c0dd80850352) (q (ReplayFast.packedGroup 6 0xcfc1c088b501964d5219fc33f04160c34292838b116a032c121433f84160c34292833f11b2090a19fc20b061a08c43ef81750b0e149438b86f51fde22d454584330e7e34d436e84cf233e10f408e86010439090e11887df13be090c8d5897084ef301413b430f8cae1732186ca070a561d443ab8c2885a308b41684309902201ac712430783c6274459842e185ae22ba168d03500290af61c5800b1eed0ae654280310a510ad689b90a68553096c44f4079837e01e2076cc9b01d908ce3688232852b1ba4541428181f22b3a13fcf1111ad0036074800c805b0d8c016427b8bca39ba08ac6f10229070e0e188b684f30d74314427787121442130c8ed1f4d0966017830e848708c43ec408381063ec211fc72d1f8508de0af84f884671b244eb42298bce271210dc5e11fad07c612787ee83c324540e640318d1e072c46e89990d1e37ec1b48361216a156c411872914aa28a436a86d114f22a140ef8a4b098207343a085890afe38241da8a3d14be03bc1ca859b06e20b5451b83df14fa34c401841cd8e52156c1b081cd0b99077e3ef81cd887a3fba0e5c3690ab620ba0e3c3690769071643c88bb1dde094c85741ad8c921f446a08eda83530fb44684097889a05cc3d88697249206fc3fd87f50ffa21cc8a592270f66441c2b38c63033e1af426384c904ee09e404b80950cd2126c38f41a78eb62b120d1c1e306a22d620c7c351031b090400a4189821e465a0bec3b7076a0b041a7826c82a30e2c94f413b87f2403a09bc5890fc104c68c082a2825f0c14801412d9412180a091c15f0b9904662ac8fee822b1bdc37e8bf8821705cc5564101874a372a07ec6e70ef503ee5b88a771566080c58040f586be35fa076cb57171103ae66780a11b21039662a8c651e863212071c0991016067c3d987e88187078c4068b5c81771d4c59240338066084400d8881140234aa05cc85314d102b681480b681531b9c1ad409b86ba03f2044c02f003a023c0628222810f198488b40818ea62b22037cafb13cd019e0a2806703c6006c3d482a1006601bc18688570e1a4c441a48f1305ce086c02d816080df019c0f180150626006c27d808d0102022c04780251ef63ba486590e5207e036415a814500de3fe487781c301ee2972037c995019a019c15086b280cf00cc00d84fb03e6019c305841b1dfe0c4c0f184d300de0234045808f004a3dec77490cb21ca438481f80d9206e124441491f5225604ec7fc833b21b207144d0406f8dce019c2ec803303e63bfc00d81e30f524a9c89b8d6b110223448c6873f09463c32033d17f00671b1c2e280b70c7e40bc444803280af36e44b140338b8a02dc81786c70f8e40bc00d80331c6a019c12089410d5a12bc8b240338b8a02dc81786c70066015c00d927924461ab46d6834a80cf019c0378f0704b64222037c26904ba3b0a033d0d31dbe098c83b40338d8e171400d8bff1f3e176411e80b7205e18fc3e386ab0695006e363801b0b8a02dc01980578116015c34188be80af00940458e1500de23e2019c4330065012e55a80668067006c30280330a8e054c02b40338d8e00cc00d84330c121cfc30286df06121b9c0f186d1216e1b5c36e932b0b8a345c07280b713d240bc2a3807d06fe04fc74091af0d56012a042c2d5157d00ce03e8547003600cc302837f0da204fc215933a80671b1c00d85c5016e021415089e9002a40bc21286ab0065021600d807d0866181485b85df0d3a08fa00dc43301260a8446680850d56006a042c053012600bc042838b042a2bcc9a98dff0dbe458464d817c810b00bc10d89d505a205f200dc8cd0a8e006c04982a100a61b1c65f89611e26180439e842b010a34ac9708fe725ae429a042c73d232645ec8478053085601fc04984b5180e2edc70f85af22d615e40348c9f079e1d444c4875719561134608404b8f8e012a034cddb13d1019e4fb864d133500ce9978f68803710cc09f80330a8e006c029802d26a6015e2158e80809f43dc7c8847321f9012e31f804b0c9a263a025d0c321ee3e4487e822d08e62c82016c035005a00cc6b3903919d5006e2a3842b003500fe5e8864d1499006e019813f1d020d8c9a94015a0ae013c0e0801b213a00547da803f2132012c02b80670876109c763909b01be090c91c886880cf427c00d909d011200fc84c804f0926070402b809b1d8e00547da84e3078210ac2c1909a80af013c04280571d8e10ac21d909b09fa427a02bc085016a00547da803f2132012c00d909d009e124c02b82430eee01a484d893f09fa1c9c84f8fdb0872019c04390a321260094013861080d300547da8069084e127c214909f21464ca40128fdb01aa021e00d909d039e4cc40614085816a021476380151f6a00fc84c804b00364274027849304861ddc3be91b710962cdc84d8427213e17046da40858036427401f90990782013c00a8fb5085610ec84d8cd1213d019e156908a80af44ac3be80b5002a3ed401f90990096090a01fc10b00ae013c0e080151f6a170409b803f0109015e00a8fb50326066c05d404f8036427402784912136015c210909880af428402b801b213a013c84f80151f6a019c763803f208a1de440e848f00d2138c1e083e308e611147ae89ef01161ebc813406780364274027849101f5013e0439097037e006c84e8089002a3ed40278ec7007e) (ReplayFast.packedGroup 6 0xb5c37f85d1040e22b442f8867100221343ea831d0642185c30c826d03920afc34a82c9002100c60b2818f02ca1a6c05d81ff222e1984043837b0062383c0578a77132621944218175031902be05780bb02ca1a6c0ff91170cc20e2439286d506162f7c8ac8ecb010e0dec01886430da21b4c70781a718322f9c5a285d11326217c4268175112a465c3b784c1184a0cf40c48ba0834f1d6c04340af8176021c8ac83611ee205940578364831b29645378d43149d02be8ac81650d360e2439286d5061606341b08bdf1c1e488c35892790b762c7c05d81ff206a021c1bd86d10d9e1b4c372836715ce2e2448b8c0b0582378c23e8dbd0afa2fcc55280af034d0636911838900fe308c7a8418987d2117a0b2c18d23120dec0c691170cc202ec58085d11c1e2bbc0188643031212dc572864b15b502ee3a9808782ca0dec01891170c86021c34d817503c207fc2e880bb0eaa2f4c74585f28177021c34d81ff03c2063c15c81cd06f6445c3219159184208bc5a08edb1a823892043c1cd031a0dec88b86430e4a1bb45ef915915922c444088a6b010e2bf415c8edb035a21bc54688a307161d5457b80bb076a164c1ca874e839b063488b81cd04c9078688b82e10cc23daa0e6c1cd02ca0dec01891170c861c9436886d50da62f7c2e881e10d360d9c0ba818f03fe1e2c50c85f310ca210c128919709820cf45cf42518eaa350c5e941e183c206348c441e186f617440b2818d0062445c321818906b62b843258ad6839b0634707915903c21a6c8c480bb039a34cc12841e1831a445c0f0826584ca0b843308afc85c3445c0c786611829099688b86610aa907860c681e102ea06241a48b1083c30dec2e8872502ca00c4376915903c20dec2e88165031a00c488b864304ca2b8457b84c106b60cf456b426586f607fc3928165222e190c3769159031e2d048cb8ac509820b6c69e422f831a2c440c78c2883c31d545ad8b9317a60b6c3a44165831a383c5fb8aeb02ca063e1c487250daa0c2c707915901760ed40e681d90756069489a418d86f62f7c8ac818d031e06348ac8a291c1e06348ac8b2f03c22c94260837b0062445c132838112f618941174265831a456448e826501760ed459683ba84cb06348ac859483c307840c6837b00621c9436991591a6a13cc3a082b9076a0e543768595045a0d4417041e183c206341bd8bdf22b2063e0c782b883c307840c6911722b208be3308b4683c306340f0915916b61d541178b4083c306340f083510571078616b837b0ba20f6401891170c8623fa0c6c753031a0dec5ef915903c2063c132822fa22e383c8ac80bb086e3fba0f0c18d222e383c8ac84370eb62d1408c80ba831b445c32187250da645640c68753010e2d2c51682071ee220bc69a89bf164e08bc1ed84b7164506363ad837b0062445c321872517be383c8ac866103c2063413286d31a6a0b5c3a98a59149e29dc26085d1067a238c520839b1421078688b866105e2190c39286d10da62f7c1a8837f1a6a12dc05d859303c215fc7048c0506d61d4c540834b148229dc3ba8a6286ff0d4457c437b86c22f7c1bd8c1f0eb631121bdc7550ea6306a1b5cc6b0d624c121b0ce0f0176171c0e6435b8b1207820efc4690b85071e163880a8313445c707915903bd05ae1ed927d123102ee88b8e0f22b217343a0843d1f5100c601887250daa04346758bdf01760d6c58340bb82d600c40868bdf0176071c1b040bb817605ac018810d17be071c3aa81888177043439286d51c1e456405d436193e2043c5e64189831227721adc753160505963aa8be2806300c439286d5021a383c8ac816b232e02ee0b281cd1aea1d04128913501750d2e527835115c905ae39286d3021a13dc88b843702d50636116818c81774564040cb8702c900c605d810f00620204086834b038e26721a5cbdf22b2063a05dc7250daa0434675918900621c9436a810d19d6383c0408bdf22b220bc4da816b02ca35d41a58a1e8063043405d803106b620bc39286d519d61d4c4d8435b817600c41ad882f010204345ef8e0f22b205ac0b28d7506950d6e41787250daa043467591171c1e45644c8816b02ca07846ba858918e210dc69784e31d0900c605d808117be45640c787530061063e116818e869708b40f0858918e2090450640bb8ea602ec087810d038e1d544f040bb8e4a1b540868ceb069102061ad91590696020405d810f16d502ee1b0835b22b202ea1b0c7250da604348ac883506b61d545c64081a2b21c9436a810d19d602041adc7250daa04346759159159a1b4c5ad834b137e043c59388351ee10d2e08681c7871a1c9436a8e0f22b2071c0b28d7503aa3f3a1a4c75515ed0d0e5a983b6867f1d5c81e42378a4a0c34105834304861494186820b067e0d3c1ad87df094205d406381d906920d841a5823705aa45221b0c38b052a28c41db435b896e045a1a5c3f9043908de105830d046214943ef8343162e12840ec8349052a0cfc2c3823726b6049c47388cb0b56053c086834f02ea1c4469a86dd099e467c08e821d0ea218042148757218e32ac4c48e93182227e404b8b9286931b6476e8d348687082c18687df07020d0c0e983a506f50d0e292830d041605d43ef84a1067e161c11b935b024e277c3748587127a15244628485023a17fc46b84bd1c3d0cfe105830d0fbe))))) (q (q (q (ReplayFast.packedGroup 6 0x4742025c1e301860d54741834f1cfe035c00f83af004a0b7c2d0927b024a202473c804b1b9249345738559184e194c8e88cbb042244dc781922305aa1cf433d80cf1b1e3a8c7fe404b804a27944f48cbb1d3a012a061c0d70186078c0908219942e3a3a090c121063a0b8c06b80c3060e078c791412181ae030c18e9073042208640f18261060e0d3c1fb8389003e35c474e8cbf1e46007c1c481e3069e048469c8c930b2210fc0d881cf029611746d4430781ae464c18e81e301ae030c0c9821f06422d2c06b83068643409413b431d838e078c18e80d715950c7686a81c786ae071a183c7510185071e06b835103c62d641a881e31ed900b610181c6803f007c01642f985f20d5406b915286071d4c0bc42f983c60be459d81e300622ce42ad875b16690be60f1844a85eb153401842ef83c60d4c59c417d872a05f20bcc17901ae304a174c20d04722d9a173c2e705120a2c6e342e79aee0a1c6bd413f8e1204fc0a28039257610741938b530a310b860148d2d23090b3e1c583ba85933b4477d86151e0d0afe0528a2a83bf45ec5ed81de83c325ec0f041a3834640f214fc35506a22c12137c26f139626a2137c1e3060e2882132c4a10f5d06061d2818113b509462ac92608347068c347423f8c92470205fc5e1017d08be16f9309070625441d888128443080c920421b95b226cc04c8a8e839b1a0c97180a883571d5c81e928f25b20bf20d3c2070d1d022604487510eae260a0c6c2030571046e2408d1a8113022408d81498ab600c208dc98b0ea625f2044c08901af1574018408993161d544af408783c6285a008cb3d0716132c0088eb919923c9c9a1873d010e429c044850b0236280c4a380d70356223208dc73d0716104c0d388d701af06ac15540898112105c0088537167a378a044cb3d002233247938087214e132c29b885b22a202241c5811b028644b40a78de3019a128447485231fda035a08dcb3d002214e429b851b0942378a043c011167a3c9c0438077806e01da043c0110716132c42d8eb92686046c39e80891406021c5bc852c810f0044265934311ae021a08dc02f132a0522043c01104a101de33f85e90359004603b817500220fac1fc84cb10b6454459e85810cfe0e2c043896480ef004433f83eb0996216c59e8c010236086c03b8ce5035901de008867f07d6454403b8b3d07161ba46158677035a118c49687090d61021e33f822103ee06b2008c539006200442c3919280230e2c0448011010e04cc5db85af0b5a3ac2099c5390062464a043c0870769035e6a3837c802314e404484211e5a0eac29c842101ae04cc0948b3d023a0fe4044838b09f6063401780cd004a48d435786df006208ec47091a913d2247c4b4890912fe0d44008418d823613c429c8f2d07d6132c42d915100ee2cf4044838b13fa351c7738df312ca063467a8abf039a0b4c4d18c5e839b360455f418d9d0209040fe41338996216c8a88b3d071608bc60040d78a72108479683eb07f2132c42d915100ee022437480d70e1211244159125027e339401c9127064616e40998e4281af10c406b413382523b9c11040d78a72108479683f90996216c8a88089071604cc06b8ce7031a413c896865b075506366738e430a723cb4265885b22a202241c585b9019a48845f782211ba6063206bc53908423cb41f583f9099601dc59e86e909e2046c09480d70daa15040e6807f029a146c92a80890756035462f899e839b0fe409484cb0a72046c374807701ae1b540998b3d1e7a05a409483f90996216c110811b0a721084796807701121ba414f888b1f9d04ce2108539099607340a7851f0265073629c83f922a22cf47218c0119ce08fc82781531786073211fd133196207360ba83b1111904ce1f583f900ee1ba426585eb0e0a1dc429c84211e5a216c8a8808902b2053c0998bc30a36128459681cd1e42464a0e6c5b905de19d2099c02f0756275411040778a722cf4044838b09961cc43998e031d723b541f591511e322594395872d242601dc397823f03e60eac09984251e59022666689210a7a45440a2826501fa0734044870d09961ba459e8449082617ac36b84ab09ea11448e1426592421084128cb3d0a7a45441c584cb19fa13cc093822f8e7a259207ec0fd039a08bc49b85df09961c3446a83f90a72397456f814f24ee032c47840fd839a08bc49b85df099603f2117c7330e45078617a903c839b07840e6853705ce23541f888f083c345440e682e905ba1b6c386838b09961ba429e8f15199213cc06b873d1249073616e809b07f60b9c17483f1078a00e20a4c73d04423cea044c14905ce0ba404481cd011e00e41e68920839b19fc0a486df0ced0226093808907f633220d6c673161219da044c14905ce0ba41c5867f01123cec01c83c5199102260a486df035a07344ca8088839b33240a482e705d206b439584010441072617a8af68293072439589370bb617a433f870d0716132c3748cc902920fec97f8f3b19f1072638681ad0e5624dc08d85e70bb617a433f872b0716132c37480d71e7627f20d6c38b060505260a4870d0a8e108499d40fd81fa4aca0d3c5dd25c1063e32f850517f106360fa8d1f228106265ab837880630da401841658c9209ba080c20707b60be43fd87fd10c6295a05dd279020102be1678678810f48c41ee4011845a) (q (ReplayFast.packedGroup 6 0x36e6e98116819f0e3416187be819707843b940c38b0213348bd8bdb03be405c37940c191520b2203cc3871399019e0df82b100f21ef4033409b8ea203ea005c589001602a202bc35d00ad025e388919306ba026c71080968137026c3ab816703c64a3c13b871b11b2082c3ef89df096e4c0c472409b87160d74710875702ce078c45a8097251e082c38d409784ce026a044c6e71555020e044809680fb0224996401981120062036c0890eb9019e04480c080c712bc067405780c6176432e806726a2180439f873100ae0094373870b00da024c03e841501060cd419d80c31a5639a40b040c3a5420c2c5ed40838e7e0ed203ec65d119a2bfa036c65d0bb2019c466870b19e618e420c86ae80cf197403383ed00ae00941fe8d530e161b9c2ec827b03c6018c2d187a90bfe3c0c6ca842f0185019e0f1870b00c6168c3d483ed00ae00941fe8d531b2a19742ec86e70832108c41380c300da47841a281d501aa12f48c9406380ae009432e85d90dce1c2c85b8b0d066640bc1f687311b72019c21184250186220411c806280cf015c01290b7161a1cc41f686e70bb20ccc6dc865d0e1609ec4408105254210d202bc65d00ce015c25180830bb201f2041c08300cf1764033867b1541019e0f1865d00ce015c89b91af21ca18cc32e91370bb217b4213842b0842209c774925126a2437495e8f7b137211cc73f893324f2009a02bc0670cba078c70d91370bb21c2c7fa8a0b00ae46bc2138421104e49449a88b61257a22f47ff8ab880af10542ec865d0c7244dc373867b132a3364096805702261482061c10513a5019e0338d6b0185019e033910d010719742ec827b226e1b9c385867b132a04b40d4836f09b606b2033c65d00ce078c04140c38cba078c7fa8083884e108487488cd046d01f638586af0c6d01961ed82070036040435f86c10bea453448c4053821e135c17d404b942a006e02583890096006c0f1834f23023eb411d401b8186071c00d835501ae4322019c0d70cc5006e019801b069e035c331838f010900ce01981e300a601942a3841b1e5a0eaa032c03300360d3c47a919303c60d3c2ac843d15cd014e1a788f513aa00cc1d280459a52464a019c90f0095007e2a38d810322477200dc0c3069e007c12a824d062a00cc00d81c522e2434200dc34f003e09540618033008a0c6412680651bbe3fcc0a6801b17b6040c675401b803e095412680c3063201947f9834f006601146ef8053045a0d540f192870a8a27a400d895d024901960198b60808b3a348b8824a8067030c00f8319048e09541aa81c7069e00cc1258fd9029a0e2c188815500624322019c0c3003e0c54116825506aa078c1a7838b0096084c1068033131a0714713814d01ae0c8c67589e908fe35c2019c20d04260e2c061801f045a0d541a78033008a377c0a680d7157e0b8467589e90a160cdc0aa813e808b00cc0ea80c3003e08b41aa81e3069e0a641d585971a5a2754140854502d227a2019c20d04260e2c061801f0632093412a81e31fe60a5c1698f2f0066032c4ea83aa8067030c00f822d06aa0d3c12a825306323a6406b89e91faa08ac03281e31ae210548038cb70c7633ac5a9815b201a402c0e084970b82020a00fc03304d641640198071069e007c0e280c304d6263473f81bf008a039c7b1803d00fa389c4948193032e290a03ec34f01860d5401980711d0639fc00f804505a6031c0e2826b131a071c0f18bdb043a052c2a2903d16260e6403e8ad30cf6036a022c34f006601c473f8e8304d604841418297008a3d8a090c34f006601c416a8e7e81b70e047138e3b06ed0116019803d00e20d3c00f81c5037e030c135898d1eea2c2c7db819701f240b40e7816f0769007e06b8033069e01c473f8b610242007c019826b069e01c473f905901be0ebc6df8e8300ea071c0f1828305320a5c10a88851ec6272401e804501b60c0447488b12325036e0dc81d11616065c816407d9022363c3468ed2806700cc76880c306aa078c1a7804b20b201f419c85b110263f440a6815b131a3f9485e83751a6640b485f84ff0b822a545eb407d809600cc76880c306aa0d3c06b807d00fe007c1c48dc1038e078c82c83b507762d5416a88eb1ec60a0c10682991392036c4818045060205340ad8fe5217a050c04681d11dda069401c8d81217e104427f85c10a362f920a1c0db205a3f3c07b819703b227fc85f404599d63edc1ba8045205904962a3924d083628bc6e4404b81ae0482019c03311ee012c090c1c7218d012e47b834f0096279465d808584ee464a025c04b01860d5447b807d003e00940f1834f058a188435d8dc919d649340ad8c2704ee08541a78ceb01860d544fb817517a20e24012890f15a215fc1ca82f91ffa3de41b890468097030c1aa88f700fa01fc0f1834f0ca619344f482c5009608544cb404b803e021413b8f4123a100ce06b80c3069e012c0e283171d1239fc01281210712007c0928547028605a401989e482d3106c013863a824b030c18b8e8903c60d3c0cc814a8243030c1aa81c703c60a7c6ab8b130bb20e649268ad31aea276a025c34f1cfe009406181c703c6035c025829f1aae1764926913715ce156461a80272161012e1a78e7f03c6030c1aa8e8301ae3abc1d7804b1ea20eac1c7829703aa07444e48e7902d23a6c2ac819715f6) (ReplayFast.packedGroup 6 0x39ac1278007014b2b1c73840538d921b148c0863c80571b9c37284390cc6014c013802b0dce1bac6e9821d0a82007439c86c90d8a1cec37487371e0a04bc32082a71156128c07484bf0686356a029c6e50dce009c331860b0dd60874141801d00a63c140a78cff03e2341a029c6e50dce009c331860b0dd60874141801d0e761cdc0528ce1198e336c021805303e204c46694053803a336c189832f00a6334a052c6e50dce009c331860b0872058c045c6e70dd6374c10e835d0506007439d8737011613ec09880a11b6e07c46fe408b803a1cec94383b680ef009c37386e50dd631f463c8c8d077e10e46e98663190a182c03b8c59029e315405084fb09fa32240eb835d029501de37386eb1ba6087400e873b0dd21cdc28080a108163154414812f22560a9c1ce81a118b901be37386e9078e11ec201405f80be0074373873b0dd21cdc375821d11ae100c24382a680a7093c15782350b3900be52683db147d009e37386eb043a00741674021803a0f4a00fc0430082361a00ec01f003a00bc0458c8f1c29007e01081e306ba355400f873b076a251469b8d0b037a009c18986e70066182c31186271c3a383409c806e80431b948c98053014a04fc00d801f004e08ec01087370d92345433991810e721cec37286e90dd612f42ac84b70b9a30144b282650baa043403b8753207a31242cc8143240501de37286e90dd62f545d780651625014e37286e7014a178a00fc01f02b6009a00fc027087a007c02980ab2065014e013860b0e721b9c36486c50dca0d741d890330b7e12f42ac84b70b9a0b540298d291d5a10f421490a904ca075c75481b902c601dc65780e7016a32146db8e291a320c6c07a40b5816a31a463e8c7518b2317415d80ee816b03ac05a80df1a9235846ac8cf71a4603be0f6863481d71fc43be87bd1096079c2998d610a0233da073cd2718ca33ec6b98d451b0603dc06f8a1a817f291481540ab8e7215642e68119028234a2037c4391c25014637386e50dd21bac0288527182e081c5228bea804f03bc013404b8e721cec39b8c8d1ada330470c8b8b02ba066c053402785aa009c36487370242039c092801f0dce1b14366873b0dca1b2c4f289750c7a360407583df054a460411d8677004200dc241804b017e05540558d3303a616ac7558bc91fcd012e37286eb0dce355c37483911772119c0a684b71a0a01bc025810f033105568258cd511bd053679a8160804f04840738125032e009c0aa82831c9e1b24332801f0d8a1b346c083df029a182c31e91810476365c6f281eb0322069471682b706da09f469f87db03a635d48fa8e6b130a34720d2c01f0dca1bac1d881d903aa38647358d1d0a0609ba0c8c6e70dca1bac5c08ad3040e28e20a6c6e513d209043588dbf0c2a39c2090c0e7024a06940a68121032105360cb8125029a090425191ec829b039c09286c90d8a18f40a641a5824a1b9c37289e523da128c09286e50dce2794090c6af23d9039e0528167032d02960908053803e1ba437786eb0dce029439c86c90d9a1cec39b84b71ab603ec08b8d290b56074c07381ff11ae3e743df81ad00a504963648737024a40cc25b85591d5a08a40d641998dce1b943758d57208e01bc3f28a61180503ae39d81e306ba03ac1698e510769065e0f1835d1c3105be0ca8d3e824b007c092823700d6109c7324125803e1ce437386c90d8a1b3439d86e50dd21cdc37580ef05aa049406a8191206606e425b85590b9a10ac8868ad11d5a164c0eb8f9d02c618e41a7835d021a3c1415284510326065c6ab839102de411c92487f50cea452c0328ba2832f10ac6b68b49191a365c0268928824b1b9c3728419024901be37386e500dd064637386e5024905be37386e5134904964f2814c804f034c06486c90e6e009c09241698412299a0b0c6e70dca103a09fc6e50ce9007e00f834f0e760ed4365813f003e151c8ee81e30892183459640f59ad236dc7148d9101be489200fc13f003e1b2c52940eb8dce1b94375821d01e9007e37386eb02c2087400f813f0dca03ac3a8835e81d703ac6bf416185a6089c372816101a6252c8c94161844e04fc3658f311b01007e373821902c2089c37386e50dd62c4c5438c3d040e05a46bf9181027e1b2436286cb1e62007a0b4c6e5189e1b9c61e86eb16262a1c103865302c20b4c09f86c90d9a1cdc36583b101d646045c48fe9172a0b346268f310e3903ae27d86cb0892151c0a780ea82c3089c36486e50e6e1bac93c816102d22c4c6278a8716ba2b0416b865325163134013867282d31b9c3728c3c82c31b9c10c413f827e056e37286e70cc504fe37386e513ca04fc3648737001e05320aac6e70dca1bac4aa414d8dca1aac3e38e70827f04fc39b86c9001d050e37286eb207a081c15c412d825a1a643458c3a827f01ac3558e711bb61b9c37286eb027e1a643458c3b1622285c04b889310c208fc347413f8dca2622096c3971865033636486e50e6e023c06680250cee379472d86ad1ce2199c7188976824b268c338409b81360d7a090ca170dce1b94557411380364ad43fa9227028d037604c886a81a30374068410585d644d2081c7590391014e11b87570ee625ec082810305de0d4c0298b24820b1dcc11b806b0e2206ac5c789c281971c4406541038ee60d4c4dd40fb814a2392073c297022d))) (q (ReplayFast.packedGroup 6 0x1cec374802319020f1c241847b15d206dc02840238046004c00e8c6f000e319412e800d084203ac01286430e7201540748bc3118212fc06a8193050616fc63085cd03ca076463a40558046108463e800718ca007463780130dce1b946288051032611bc3c391f5005640da028cc65003a31bc628828b0e6e1cec15586e70dd20d3437286eb1f4204744888c548047108463e83c309220034075800718ca0074637801308e2121c62880470f0e1e0c8fa88191af240dc22a8c910c164c4a006c007003a1cec39b82a30019006663285ef18f1003600c84a30026009400387390e761cdc5a8805500a203a400688f302360354011856103063cd202ac6e522f1014600e82e7195a328c1428ca8809741040094019884e004c32186e70d921b14372863713c9004e003801d0032109c2178439003e38f46468e051b2e393c0318777236e004c27d9021166e182c24b8499014a39aa009c01908723234003842f003e00747028d9700c61ddc8db80e700261724498801701d20394025828b1981004e21384391c9e10bc71e83bf1cd6125c20484070c16140c68e817703aa1b34009833b0d023f3a00cc019096a40ca00cc0070dce1b9400c8e651b2210a404586628033036407380070032014402a8431003e01740368777236e473402f801d00b637d46d08df1077e092403b405b84b6328405a8dab077e40dc81088ef081236cc27d8dbb0932023c02d8dc280bb001c07380d90032014402a8431003e01743bb806d8156411400e8d5100c7096c7e2405d886246dc02f805d1ba2375481088ef077e40dc27d8de1081237640ec8499011e34a40318de880bf36246c383bf206e408447784091b1a13ec6c98499011e016c6cc405da36e018400e81ef00ba37d46f883bf204201b427d850101e2341c19d928680bb096c07082ad02fd015600e8e051b2e1104727825b01c201040398777236e40dc72d805f1a75014600c80d9000e007421484211c0a365c00f825b01c201cc3bb8779239a485c6508dbf1bca0aa4332894100a239c43338e5a80a300742148e051e7a3bf423880471981006606c80e7000e007439c873b0e6e182c028842908422d247028d97003e096c07080730ef21df440e87bd00324d3c20f8e5b00460ef402a80a709c60f8c238847319820a8c68d40559cb61ce437486eb0d962bc40c98701198206846b68d3f0af607740dd8e6b1ec207645b14019800e0144210801f01b210a46cb801d1c0a096c07080730efe1fcc3bc92171692182c03080e70e721b24366873b0e6e13ec06684130142029c068805500de017472d8dbf078207b400c80f103fa00e2068cd97003a3814373873b0dca1cdc37582ab19820d7c07d8471008d01be00e8e0501c2096c02e8dbf055e0b2c06882831d9a330202ec24106564d22028c0d9000e007439c873b0e6e03bc7028d970882393c12d80e10082014427d80a10a2e029c72d805d00dd01460778441000e365c3058051096e111c11e86b1002503be305815a81d731f464286c90d8a1b3437287370d96127425184a1096212d4640867119121464272830d09fa2e6a06cc00718ca0074373873b0dca1cdc37580d9096e039415188e506bd03961a7802081b31b943738c8d0cc6001c6328c850d9601440728e47029e008205ac01d1bea32846d740ab803a04446bd408b8c1600747328c851bfa3924218804104b6038471b8073077e1ddc8db91cd0812126473386231b6e01de0f68b3e80bf379433282a880a7096c4918046804f007407080d91959007e00f8c79009a3192003c05f000d004e7298ff0800f001c1ca80e6800f0074373873b0e6e1bac00381f30155001e0098007004e1b9c372805300ee27940ab860b011501de0ab80250e721cec37286e918c231d4642832d03aa028427d8d75250a3174694819511a5014e009810d000e190c36486c52082186c31e4013800e1b9c37289e5000e00943218027003a1ce437386c90d8a1b943748053084e106c03b8639016a053c0098c6f1bfa341c6a88da101be095c7b28ded00b617340758e008027009c0038053084e01dc05a814f0d921b1432186390836009439c86e70dca1ba40098c8518b23184073805b0b9a3224075cc41017e170427f865117c9039e00e873b076d016e0ec8d2900c5004e013800700a6109c03b80b5029e1b2436286430c72182c01280e104d223ec3bb877f239a1fcc02d80e701c2007439d8737054e37746ce8d031a9a03a462b8f65037a004c6e6822516a613fc6f040e785060ab4165405b829e016c37386e90dd60ee4111812f03d6064c62b8cff1a9206f448640b58c16007462a8cdb19a61b9c375821d050607c203bc01d0dce1bac3198f0519e2087462a8cdb19c20acc35a828311b5014e321835d00a5010e30989e88057182c4f24007804e007439c86e70e761cdc00384291692323470280430056029c7828dbf0b3a1dfc3f9801d1c0a1b9c7828dbf055e093c07086eb063e0b2a015c0070852109c73280a109f6009c37386eb0056235c497402b803a10a42138e65014213ec5a4810d191a3814070860b00561e640b1835d1aea05bc6b6402b81e6022c68e4007804e1ce439d873700ee00ac220815d014e001c0ab8d1c8157384410e4007800e0c4c09a8d6c800f393c02980071f7236fa003c01d1c0a038476b87770e4e) (q (ReplayFast.packedGroup 6 0x49844178e750b1612dc031809f00fa01fc04580a9006610a43058ef1206e3bcc85384a70abe15c474881c31d49027e2198d3b0862108477d8f01206e182c12086ab0181024e2ac882f0b7e064c049809f086610c475a409f80fe3aca049c4b705c608c42c58283071a064c03a8b8b00a202a404f8f4b007a0a6c828905f0126416a04fc19305062e2c2c58a330862100c7a788d70536414c830905d01270ab4538408b8506419c77a8b8b13b23e0c020803d20fd01fe0ac8153085610f47de900521e6419c87a8e9505e602ca03ec7ab087a38fa03bc31300360b444f44073825220c401b825880df1a142c4805080db082417e4007800e18aa033c0071171018e003929480c3001c3b2405f800e135202ec0071491016e003929680b3001c5bd4055800e223a029c0070b950146003912e8097001c49e4047800e258a021c0071b3500f6003829c8057001c8884027800e1d0a011c0070dc500864f685510061007e0038150803b19ec2ed81ac8033001c09b400d8606003200bc217041e1a0c14a8e0307e5004e1ed8f2b1231003606b8c0f0ea205e2003c0070042056400b8013001a001c39c86e70e761b9439b843d085647b44f28e4f1a3a3f8c0534017803a001c0a983d28027003400980070dce1b9421d842b1cca47b44f2400d800e10f40068017000e008439b873b02b2057c0a98739014e399468e8f5b1cd50036003802100321b9c36581530d8a005c3f6815f0e721734049800d0d921b943748643085618f400f805513d10066010800702be006400680070dce1b9437486eb0046009c015842d084a365c71e84e301462b8a015c019004e02840068935021a0084003801d0e721b9c39d86e50e6e1bac0a9807f20620d7c60b82ab096e17340238c70804f008c003843d1cc9008e006801d0dce1cec37287370dd6008c6c882a306bd008e0138019001a0084003843302a602840869031004638cc2808d10804f10ac00340238dce1b9437484e30bde2f1200fcdb71cca1b2436286e51c9218f40214019800e10f40068021000e007439c86e70e761b9439b8159199e336c053825d14ea17bc2198ce0801b003400bc01706ba008200bc00700fe007439d8833068500360108007002e00340af801e801b0084003815f001a1ce439d810d0362005c08680070dce1b1437486cb087a10ac2198519004e059c50b8d75148a34646898d691cc638dc28192f9092e027a006c0170042001c36286cb003210f421d842b0a32008c00680279cd6399472784fd0141003637486e70dd6059c00640238e721b9c39d86e50dd21cdc67480a7017e1954293401f80321ba400386c50d9633a40a987ed100d00660ac8006802f008400387390245004e21e8006801b1d4410f825e800f007400380130c86003400b8441003e31bc6428c6500320974011401f801a004c32180170882001c00e801f1bfa35ec6f882630bde008e37386e50dd2279453a8a4708363e4a00fc00d0026190c00b8441000e007c37386e50dd2038413480730eee4734011802713ca182c20d8527096e00ac53a8391147e0f6c6c38ca11b5500ae38c8116804f008c0038017003e0384009826900e61dfc438800d0c86110401286e70d921b9437487370096182c82a841b004e1ad46cc8e410bde196405f806b096e19c47568520804f1b943474023800e005c00f80e1002609a4039877f0fe61ddc8e6800d0c8611046c88023004e1ad473389410cca0aa46ee402783f63772011c007001a364400986e70dca36dc4f2860b1941005e0068007002e321401380231cad009e00e8dfd1b221b9c39d86e90e6e0f1c241847b1a76014457482ab197a047402d4023801a005c642801d1bfa001c6c8804108423924009889d0c16012a00bc421003a008c029801700b2037c6a84017800e009c0098643084200345e180530046009401e804100c600ac3be87bd002d011e25082650baa12fa00bc19301d235842b693211c46005c725403d81c2064c0748061084200946c484911a8a23ec033877d1b061ef400b93211b25009e02380530046001c0098421004e016402e8d89194600f4015405d8e6e007439d82ab0dce1ba41a686e50dd601040318779242e00ac65a828b08de064c7d0811d1222338a015c6e70dca00ac44e4059800e004c00e86e70dca37d46bd8263008200ac653404780a6008c00380130842009400e86e70dca1ba423884b70962121c55380270372011c6fa8d7b04c6010428b8ca709f601566208645017d011e0138269008e36246518491007a01f444e85170566182c27e8d99158e364a023c04100c61ddc3bc8819242e011c65a889d09220f0c305860f08aa4c4c66140538046001c00e805508e211ec2438d8d1bf2014c65c40558046001c0098421001a0094321801d0dce1ba402a80e91786120c02c81931c8a36346fc84030082018c1de87770efa46dc3de8d791cbe128c25f80d50b7e06e47b08d6480ab1b9c374834d0046001c009801d0e761b9439b86eb055601547d0811d00ba35ec6568cdb172e086c0b4891080bb001c08e8737003a1cec15586e70dca1bac02e835f194501760098269000e04743728a0e80b7199437286e90dd60aa4145891119ad0156013801d032601446c68df9197209743b48c3f08dd014639c86e70e761ba41e38ae9036d008e00387390dce) (ReplayFast.packedGroup 6 0x4d6a056c155015a03641fc80e6815b055403481530eaa0fe4073864901590556217803082a70fe417a89e482a305045b9414d8abe16f20a5c55f08d505162af846c801b15dc00641438af600320a0c461001904fe0c3800c8277119400641398b52003209bc5ab001904d62d3800c82630614006412f89b20032096c581001904a62bf800c824b1cb4006412383c60afa080c01b0201048600d8164823b0e040c4411b80361a9208cc01b0599045e399830e8223006c3a54103803607a207ec01b04d903ee384832881ef023413240f580364862079c947047903c60e8893880ff0b6416b807e816f022c03f88b3016d03be2f681a71aad03ae05580a100fa01948cc403d807a00840354005800a273a03bc00500ed039e00285e281cb001410d40e1800a068a06fc005031d00fe002803e81b700142ab40d9800a2a7206ac005144503460028a96819f00148bb40cd800a435a065c0050b31030e00287c6818300148fe40bf800a446a05ec005121102e60028986816f00145b740b5800a2eaa059c005138d02b60028a6c8157001454340a7800a2382052c0051579028e0028c4e814300145d7409f800a2e5204bc00517f1024e0028b5c811700145b24087800a2e4203fc005163901f60028b1280f700145ac4075800a27ea035c005147d019e0028aa280c700145474061800a28aa02bc005137900f60028a4c805f00145af401d899a003200ac58900c100163ab8015000a443a00ac01d1ade005200ec01500c600bc33f801d0a5900be01e87570ee6018c3ab803d003a0054337802f0cf6176c8b4820300ae02b48bd8067004201ac03a80cb16561ffc1fc813b112e1c6c29288c5035901d6017809711264574916929a80d7019c6d8863080cf005405680570cde45a41018757007a00bc3c280670ff201ac3a891db13f22f4c7878bac80d700542ed8757003a1c441d0800d0ea246743e580b880cf48b44e182fc80af00744a283810cde45a41018757005e1d445ad895b188a476416b822d0ff61fdc44c87d302f900f6031902504ee18c200ec063002a19ec89b81a90c62265460e801c806b3bfc0f982a0802b0054318401786ba04f41194015896e018c00a857f0e5a02a413b8711218e005c04b889322ba005403180b703fe1d44017922d0d8608dc01a803d20c500d600b801500c602dc0358bfb128a030a00bc035002e32aa01ac0150afe018c39680a904ed005e00a857f00c61cb405480b703fe1d44035866f005e435400b86c3046e1bbc38d88930fc645748f289bf152600b45ad4017802a15fc031872d015202dc0ff875100d600bc01e86c3046e1bbc5c79062802b018c05b81ff0e22003400a9025041e00d400b8057067e1d4403187110eae26248ce8b5b0986244c77f85d71bb5015e05b8017005e01ac11b8001204a220a01ac063002a409400680b703fe1d443888097112621d401a80571932019c81e881111922c1a033c00d012e224c428915d005e48b43ab8c4b14b62e4c9089106806b018c05b801503fe018c07e8097112645748128751005e1c440008757218e46747a389f8802b005403180b70ab20e342c58e9724c2346c0d981d309cd00563a88063016e07fc3888015012e224c3ab8cab22d226243f189f901320a4413a8945172500563a8800d00c602dc8ed866f005e1c448b48757195626244fc8b5b089a02640338ddb1f7208b400a8f5f08d611b4069803522f6062c1c482ff1e6644d43e5406780c602dc8b491db001a1d44031806b0e221d5c655898913f2113404c865d056a3e22031c0051d1d00f62c28185070e06d44f5402f9122006c3ac802f04ee229a017c891204a006c7dd8005810e00f40ba8a1702ce025c44988610c9e04740ff85f30d7e457401e802f000a05c40814005942e059c04b889310c2193c08e81ff22ba0012021c72b0086019a01eca171cc2025c449886102ce193c01e8c7303fe0472020c001232500f63278caa807714fc0064037969e051464a402f805e45a2019c575001900be50b816703c6025c449840d0c6220fc43087110ea21d5c81e933500520ae40ff810d1c5e312c4c08bad02ea004c5e940099fd60032002c325061100060e580630b16156425a8e7524c20014321806b00121a0c0548add07aa2ffc32b80011dfe1f1a004c1cb0b1612dc1718231000a018c03580091aae0e442f18a7f166618fc103806508f2375a004c64307b207341c885e307b616643298a3e800b1564930858b096e018c480838d000a0f64004868301522b744a786d90dae1b6c32b90a70c0e2a849358a9b12090026002855924c220bc1a7858b096e0b8c73a84b5097a08c40e5806312020e340178009142e036c08b88d71d2e495401c81f703ea07cc01980010d9e443409690a90c7230c2019c38d0b163a5c031890100a200f414c8e1f1e6e01ec067896700461b0c3a886ed046e2e0c5c78b00805f07fc08b85e309c2081c01740099216178a002c4b705c615649308e750b1608c403185bf0506064c04980b30f761ee48fa9239238e01f403880751716276466e8051015200ec0048005008200cc2188403006e235c11d8f57053625ca019c08b006610a4305807f20f600f47bf407fa06e102405e807f20fa00f47c0407fa14e423c2af857111ae05ec811407d832616fc04980b30f72471c3dd91f50ab2)))) (q (q (ReplayFast.packedGroup 6 0x10c81e80cf002647146904043810a009e8c9806d01ce020405180b5233a19d4032903d00be2464420883d10e6452c04480271312174c22687470ec5009e8c9806d016a0204073919d0cea019481e80a3000242b402f8919107a452c044808b1916106c38492271082218c0658c830e5619fc021807b1fbe009c3548a350c8617dc0ff822f14ca021a045cf9b2346262422185e101890226073808100da017c48c883d0146320c01d8051191619fc37c8989153e174c0ff8761266a003403d82db010d017e26084c30076322a021c33105ba010c174805e808f262408890c6808b194c08c4039a0ea153c4638d3501fe049c26784d100721cfc082401f808a1c2c1388283003e0e14495800d0746473c172835d06820d1c09e876c808b09c401ac00b23250036022813f018e034c08e86e1232604a409b800c800b01c4002401387b60bec8e287fd1086004a002c279000a01ec8c980a30df600448ce80790986011c16b90ad019a0bc4044898901c2393445087f507b21d842eb85d300d2039c01a90b681130044002919d232601e4261838104f201ec023801501b60b5c856919d019a0bc407082b9114204041ec80e703f202c40014005928a011c3978381000a1d4c55b8089003619b2044c75301260ffc8c98e4d0ff606bc04489890cda39343fd886310d6447c04c853501cd02268c9801501b600b43364005808e0044040875b000901fe0779198808f464c05d80471a5101e6094812c80af17dc432886710721ffc03c88cf17d203948e9805680f31a448e98cc48063006c33a4011826636c42c3853700f200440108031099645447d784eb0136087407189ab015a3d5a030c2fd05f6006c16b806080f300c47219192806314ec01840778102020c02840538bae01a200bc0170cf6014a035ca99016a01ac6628111011501c693d80171df20e1c020805300561cf40388e171e6d01c600b8053008219ec22d8081131200ac00f816d0262036c863805b8cea006c10182fd233a49143fa40538e5e01748c9404793aa02f2013c7090bc23f7433b86a91f2a011a00bd1930082016c0158027002e01b42f0858b070e2edc2a18f1701d2047c0a78d1b01f606cc1cf80af00f1005e02d802b004e005c2c58181007e1724128403f807e173201cc62f0cee12a464b4017870e04c489a8387026204142c580170dc20bb40a1808f0ac200e2013c0410b160e1c3978687004d00fe692814c8013007400481431a6a04e490f402b808219f488c401f808245e200bc12f0276050a001c78501c6000a007c06d0bb619ec007400b80ee01b4090821500161a0c02884b500d202044c4809d003e215401f827f098600ac00b86d126a20f642748841106e11d406d402b8226361200bc4b5097a027400f802500da1a0c090820f042e3c0c0008215001603b4028806910aa00fc261827f1312052c86381ff07160204029802b0d62030c03880690bae02242848017022a02dc03f87610fea1daa076c2ed01d9027625a806d0d060144005814b000204848e485fd087a03cc22b806d0d060e2c0158295087210f409085f9042a014425a8001013a400c0448ea701f20d74544870e824301b43418051096a002c1c58001124a0272089c0c3120d0146092812900a103f60708146813b01b400580810d6201dc4c480c3029601c60388fbe80ef29ec036401f80da01dc0bb801f0252233404e8cd880ef01b400586830002020406186ab1ce6014414a812900ee409486340779f8226241788af1028a43f4038c44d01b501b625b80db01ce19d4034806d02ea006c04086a1218d01b6073866313ca01b433a801b010201c486380770252007c06186ab06c643ba03bc0690ba2020428e919c80e301948ce406d8cea039c034806d00e208140528693156d01b600d806d13ca198c073806901fa044c083838906c601da089c5d1014a01ec47e87d081fb0d640bb90ee80e301a44f280e71a96219c3f587d500da0e2433180810246320c512811300f6185403b812101fa01c416082411a1a0c1483641238036039c3498ab701420b1c07e880b045a01d40498175266a00a41ac80d502564372036c08101ce01a42e889e50136352c43387ff00da006c0a090c10ba21a9c0a0406d8136039c50292c300da0bec16b812282830294036903c8227029403d87150571037686383990ea600748bc8129010219d4070811323e21a5c4c487fb02da20dc0a184430282026423b80da80fb028c55b8277096e01f405580dd0141038e04c83fe80c7052466292c300c640f416380e282930bf43fe809905ed01b61048e5900d9051e85680871c16322a087c9890ea645e40a3807a813345e404c80da820f1d4c04940ef80fa043c03a408181de05248ce8081020e043c0a490c6820f041c0a483fe8103043401485a10ab2243c1b18080826b1d8c4c4412d826a2eda083c251021a03a207bc2030ce903a62c5838d036231ec07480f681df043406cd35d118d00ce0198143020e4d5a056c64300e602b4381872080e70fec1fc80e700e6194c33a407381ce464c012812d01b201cc07740d9a326039c219812d0572006c01283d900e640f40b880d8825b0ae401080b50866039c8c983d911820294102812d046242b2096c64317d2026441d87eb10160b04134894d04e639da019c12d006503664c49203021a) (q (ReplayFast.packedGroup 5 0x2c1459193218e19d4040801b05f900ee4c4866b10f61fac7ac803b1ede091433a403b85820a3a015c3f90bda137c0158f591f0a3e1c0268285077e0f9c7b7881b24f2488c8db80371f1e23bc2a98f8c806f00443e7402b87f217b400884df05120a1c840908320ee01241df927924460f9c40d91b70aa6421447787cf210d00a6001801507f201a446686ab018600a42a98e2a805326242eb80030042002c26f917b0052434c9118a7308d2013c662803d153201ac7e689450d2100a60018021005211a401592bd009d00ae001802109be00f454c82c7016900a600180210192034c86692bd1346013c7c88287153100560369192801705d400140058a96004408b40038006002c0424003800a4304001400b8cea27b400290c70006002c99a8029066207fc10a820d021a039c329919d002a30e4050816b098200dc04b400ba33a27b406d8003000a431c015821501ce194c0ff919300060204005816b0ea600ea015c003020e000c3a9803513da464c8cc80a1000a431c7d280e701aa02e400186530506020400085f1005601d4401803b02d6246419e850f040220f442286bf1312452c91387b5021219fc04f8051020606740b985690aca067c1b98445038202543ca403b8986130401d809680571adc35c833c802b1d4c0014005a32600ac0018753017e02040688381000a028429a801501ce26242e98027823602aa002c0030ea6001401383ff0082078c03e80928083000c3a9800522f2009c1ff8081015600b61018cb30059001601580030ea602fc04082f1001601bc075919d0cda039c00d8683000900ae015801b0cda000a015c0030ea6009c015919d23260ffc8bc92ef0ff606bc25b80db005a02aa015d19d232612dc0019193004e1d4c178807f01720ffc06d80eb01ce1a0c028807702162622013c041071a0bc400191930cda1d4c8bc80810b16006c10182c705fa1fec0d78221052602443df80f100b2009c060867b002a03ac073402782da464c0408017005604c44c4805b01b5004e3aa81da8007464c25b91930026000c13b8fa50015000e00991930102467481e800300161a0c070800580a2130c58688d103fe0f6479c4003800a1afc35e80a5207a004c8c98081233a19d407a87f50ffa489c42184e907b2009c00181f9216e014c4c4402781462ea40388e75021e021a001d1db00050016052903d031a40f48c98081000a0b6416b808700f6491c0f191cf215a05b40a44005816a4674052903d0026464c04080a305f61fd43fe914b0f66009c645800500f2021c2618d01261e0ffc3a28ba90269009e26086f90ec1004e8c98081233a02d407380cb004e) (ReplayFast.packedGroup 4 0x28a003c753016a001c429808a8027004c8bc402180060d3c00d80a71169004e00a801301b6464c010894503c6003c262808100560ffc06887e50b3600a4051402180060084012402b8016431a014c003001e13148c9858701021d4c61c854f0fbe036409384bb07de34942c98e1f0fca0342012c0130016331405980b50d2219d404c886a8027004c00ac0030462464a009c0310016431c0059193010211c400a867507fe000c008801301be464c238800f098a02040058203005a01840318c83014601ec3fd87f502da0b5c41b914b0ec23e6c2e780391311005686380f701a20ffc0b980628027000c8c985870022153c46c803e801f000c008802e800f000c00880a3191601ec262884e800b00d400a800300220fe40028643004a464c2a585630c8e2154267873f125e056445a4005802a001434493190185001600286ab001e464a002c003002a00148c980211d7e158a002c029000a10a400940058006008400a800b0bf64c644c491930b0e191c002804b00ba1b4c370801d00d6038c0038a128027000c010801500d200444f189890bae00ac55b80671532246c00e8647002500ae0348003002a278c4c485d700220454005802b0cd621dc43d886d0fd6185c01d803d218e03dc146403d800600544f1898900d2175c33588770ff2))) (q (ReplayFast.packedGroup 3 0xc00091930146021c00a807b01ba42b2007c00b218e001400789890bc2001c0009193010200540a8803122f219d41ff802d01b5003e0058007001d0046008854f0fbe04dc121400f8cca45e433a804701a1001e0018001003a04948c985870102002c1c590c702e202a44c480e70042174c003811b0ce9001e07380030572081c80992028003464c040800b000600440078013218e000400380190b361d4c07e4019800e464c0098001000605c44c4800b218e020405c80a300ea02ac04f801b008a020c07382bd0141001e0019193002605c44c4800b218e003c2c38081000a1cbc00c801f0152039c2e98007004e) (q (ReplayFast.packedGroup 2 0x39c04d854f09e601cc1ec805722f1001e00081250006464c0028381000e3c742c3854b001202340064007a326000c2c380050096000400e854f0fbe34942798137006e3fda002c0030002464c00880050bc2003c0018001003a04948c98587000e1c2c02a802319060054019813b1e11001e007800b000e) (ReplayFast.packedGroup 1 0x1ae002c00191930102161c000801d000a0e040258007128a19fc00b89c10cf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39372 : (runProg 6 (evenMask 217) (s39372,get4 s39372 0) p39372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h85 h87 h96 h100 h104 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s39372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7263,(R u1 Z3 1)⟩,⟨Z868,(R Z5064 u84 84),Z868,Z868⟩,⟨Z1758,(R Z5822 u127 127),Z1758,Z1758⟩,⟨Z2607,Z6522,Z2607,Z2607⟩⟩,⟨⟨Z194,Z3824,Z7545,Z194⟩,⟨Z1049,(R (R Z5189 u84 84) u127 127),Z1049,Z1049⟩,⟨(R u104 Z1954 104),Z6006,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2815 126),Z6737,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4260,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R Z5407 u127 127),Z1322,Z1322⟩,⟨Z2198,Z6184,Z2198,Z2198⟩,⟨(R u57 Z3034 57),Z6872,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z628,(R (R Z4726 u120 120) u127 127),Z628,Z628⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5575,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2380 126),Z6364,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3359,Z7010,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3641,Z7310,(R u65 Z22 65)⟩,⟨(R Z914 u84 84),(R Z5093 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5847 u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2645,Z6572,Z2645,Z2645⟩⟩,⟨⟨Z287,Z3883,Z7594,Z287⟩,⟨(R Z1123 u85 85),Z5277,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6044 u80 80),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2842,Z6769,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z478 76),(R Z4368 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1365,Z5462,Z1365,Z1365⟩,⟨Z2240,Z6232,Z2240,Z2240⟩,⟨(R Z3118 u128 128),Z6897,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z683,Z4928,Z683,Z683⟩,⟨Z1579,(R Z5737 u127 127),Z1579,Z1579⟩,⟨Z2425,Z6406,Z2425,Z2425⟩,⟨Z3425,Z7067,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,Z7363,(R u1 Z38 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5147 u84 84) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u100 Z1868 100),Z5864,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2665,Z6626,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),(R Z4123 u84 84),Z7631,(R u7 Z317 7)⟩,⟨Z1182,(R Z5312 u127 127),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6094,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z6804,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4608,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1387,(R Z5491 u120 120),Z1387,Z1387⟩,⟨Z2274,Z6288,Z2274,Z2274⟩,⟨(R u126 Z3209 126),(R Z6932 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4975,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5773 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z6444,Z2461,Z2461⟩,⟨Z3489,Z7172,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R Z7442 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z985,(R Z5170 u84 84),Z985,Z985⟩,⟨Z1905,(R Z5970 u80 80),Z1905,Z1905⟩,⟨(R u100 Z2706 100),Z6672,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4184 u84 84),Z7752,(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R Z5379 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,Z6138,Z2140,Z2140⟩,⟨(R u121 Z2963 121),Z6839,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4668,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u76 Z1430 76),Z5537,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2310,(R Z6322 u80 80),Z2310,Z2310⟩,⟨Z3319,Z6968,Z3319,Z3319⟩⟩,⟨⟨(R Z780 u12 12),(R Z5039 u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1733 u36 36),Z5798,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u121 Z2544 121),(R Z6482 u85 85),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3527,Z7223,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z7281,(R u1 Z7 1)⟩,⟨Z882,(R Z5068 u84 84),Z882,Z882⟩,⟨(R Z1788 u36 36),(R Z5831 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2612,Z6532,Z2612,Z2612⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,Z7566,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5201,Z1082,Z1082⟩,⟨(R u104 Z1965 104),Z6018,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2825,Z6751,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4308,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R Z5412 u120 120),Z1336,Z1336⟩,⟨Z2224,Z6192,Z2224,Z2224⟩,⟨(R u121 Z3058 121),Z6884,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z646,(R Z4730 u127 127),Z646,Z646⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5580 u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2388 126),Z6374,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,Z7025,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7325,(R u65 Z26 65)⟩,⟨Z919,(R (R Z5099 u84 84) u120 120),Z919,Z919⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5851 u120 120) u127 127),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2651,Z6586,Z2651,Z2651⟩⟩,⟨⟨Z294,Z4056,Z7599,Z294⟩,⟨(R Z1127 u85 85),(R Z5291 u127 127),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u71 Z2019 71),(R Z6054 u85 85),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2863,Z6773,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z482 76),Z4408,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1370,Z5473,Z1370,Z1370⟩,⟨Z2245,Z6240,Z2245,Z2245⟩,⟨(R Z3123 u128 128),Z6901,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z695,Z4935,Z695,Z695⟩,⟨Z1591,Z5745,Z1591,Z1591⟩,⟨Z2429,Z6416,Z2429,Z2429⟩,⟨Z3441,(R Z7072 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3727,Z7384,(R u1 Z42 1)⟩,⟨Z973,(R Z5152 u84 84),Z973,Z973⟩,⟨Z1876,(R Z5869 u120 120),Z1876,Z1876⟩,⟨Z2670,Z6638,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z322 71),(R Z4132 u84 84),(R Z7646 u85 85),(R u71 Z322 71)⟩,⟨Z1201,(R Z5324 u120 120),Z1201,Z1201⟩,⟨(R u57 Z2102 57),Z6104,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2951 121),Z6809,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,(R Z4618 u127 127),Z535,Z535⟩,⟨Z1391,Z5497,Z1391,Z1391⟩,⟨(R u76 Z2278 76),(R Z6298 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u64 Z3220 64),(R Z6937 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5011 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5780 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2485 104),(R Z6452 u85 85),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3501,Z7179,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,Z7490,(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R Z5174 u84 84),Z989,Z989⟩,⟨Z1920,Z5978,Z1920,Z1920⟩,⟨(R (R Z2740 u54 54) u61 61),Z6700,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4196,Z7764,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1277 121),Z5386,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6154,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6846,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4688,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5548 u120 120),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6334 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,(R Z6978 u85 85),Z3323,Z3323⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5046 u127 127),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u100 Z1739 100),(R Z5804 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2551 121),(R Z6490 u85 85),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3533,(R Z7231 u85 85),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R Z7293 u80 80),(R u1 Z14 1)⟩,⟨Z899,(R (R Z5072 u84 84) u127 127),Z899,Z899⟩,⟨(R u100 Z1792 100),(R (R Z5836 u120 120) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2620,Z6548,Z2620,Z2620⟩⟩,⟨⟨Z247,Z3858,(R Z7577 u85 85),Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5207 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6026,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2829,Z6756,Z2829,Z2829⟩⟩,⟨⟨Z460,Z4328,Z460,Z460⟩,⟨Z1340,(R (R Z5416 u120 120) u127 127),Z1340,Z1340⟩,⟨Z2232,Z6202,Z2232,Z2232⟩,⟨Z3071,Z6888,Z3071,Z3071⟩⟩,⟨⟨Z651,(R Z4905 u84 84),Z651,Z651⟩,⟨(R u126 Z1545 126),(R Z5584 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),Z6386,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,Z7036,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7334 u85 85),(R u65 Z30 65)⟩,⟨Z940,(R Z5108 u84 84),Z940,Z940⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5856 u127 127),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2657,Z6600,Z2657,Z2657⟩⟩,⟨⟨Z298,Z4104,Z7604,Z298⟩,⟨(R u7 Z1137 7),Z5301,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6064,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6782 u80 80),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z493,(R Z4544 u120 120),Z493,Z493⟩,⟨Z1376,Z5479,Z1376,Z1376⟩,⟨(R (R Z2266 u12 12) u36 36),Z6256,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u126 Z3197 126),Z6918,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z701 u80 80),(R Z4949 u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u96 Z1637 96),Z5755,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2438,Z6424,Z2438,Z2438⟩,⟨Z3454,(R Z7081 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7403 u80 80),(R u65 Z63 65)⟩,⟨Z977,(R Z5158 u84 84),Z977,Z977⟩,⟨Z1888,Z5954,Z1888,Z1888⟩,⟨Z2677,Z6648,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),(R Z4164 u84 84),Z7703,(R u71 Z329 71)⟩,⟨(R Z1207 u32 32),(R Z5337 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2119 121),Z6116,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z6816,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4632,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1396,(R Z5502 u127 127),Z1396,Z1396⟩,⟨(R u100 Z2282 100),(R Z6306 u80 80),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6948,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z745 71),Z5019,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5786 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R Z6462 u85 85),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3509,Z7186,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R Z7510 u85 85),Z141⟩,⟨Z1025,(R Z5178 u84 84),Z1025,Z1025⟩,⟨Z1924,Z5988,Z1924,Z1924⟩,⟨Z2766,Z6710,Z2766,Z2766⟩⟩,⟨⟨Z387,Z4224,Z7795,Z387⟩,⟨Z1288,Z5393,Z1288,Z1288⟩,⟨Z2180,Z6166,Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z6856,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z606,(R Z4707 u127 127),Z606,Z606⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5558 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2336,(R Z6348 u80 80),Z2336,Z2336⟩,⟨Z3331,Z6992,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z823 1),(R Z5050 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5812,Z1744,Z1744⟩,⟨(R (R Z2581 u54 54) u58 58),Z6502,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3548,Z7245,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7298 u80 80),(R u1 Z18 1)⟩,⟨Z910,(R Z5083 u84 84),Z910,Z910⟩,⟨(R u100 Z1797 100),(R Z5842 u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2637,Z6562,Z2637,Z2637⟩⟩,⟨⟨Z267,Z3866,Z7589,Z267⟩,⟨Z1115,Z5266,Z1115,Z1115⟩,⟨(R u7 Z1996 7),Z6036,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2836,Z6762,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z469 76),Z4344,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1349,Z5427,Z1349,Z1349⟩,⟨Z2236,Z6218,Z2236,Z2236⟩,⟨Z3091,Z6892,Z3091,Z3091⟩⟩,⟨⟨Z657,(R (R Z4918 u84 84) u120 120),Z657,Z657⟩,⟨Z1566,(R Z5716 u127 127),Z1566,Z1566⟩,⟨Z2407,Z6398,Z2407,Z2407⟩,⟨Z3413,Z7058,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7353,(R u65 Z34 65)⟩,⟨Z958,(R Z5113 u84 84),Z958,Z958⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5860 u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2661,Z6618,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z308 7),Z4114,Z7622,(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),Z5308,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6078,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z2940 57),(R Z6794 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4584,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1381,(R Z5485 u120 120),Z1381,Z1381⟩,⟨(R u100 Z2270 100),Z6272,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3205 126),Z6923,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z705,Z4962,Z705,Z705⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5766,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R Z2451 u127 127),Z6436,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3470,Z7126,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R Z7421 u80 80),(R u65 Z68 65)⟩,⟨Z981,(R (R Z5164 u84 84) u127 127),Z981,Z981⟩,⟨Z1897,Z5962,Z1897,Z1897⟩,⟨(R Z2690 u36 36),Z6664,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4176 u84 84),Z7739,(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5371,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),(R Z6124 u85 85),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),Z6832,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4646 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 Z1421 96),(R Z5506 u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6314 u80 80),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6958,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z751 71),Z5032,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5792,Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z6470 u85 85),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z7213,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3806,Z7529,(R (R Z165 u12 12) u36 36)⟩,⟨Z1041,(R (R Z5184 u84 84) u120 120),Z1041,Z1041⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5998,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R Z2771 u85 85),Z6718,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,Z7821,(R u65 Z415 65)⟩,⟨(R Z1312 u58 58),Z5401,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2188,(R Z6176 u80 80),Z2188,Z2188⟩,⟨(R u57 Z3030 57),Z6866,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z620,(R Z4720 u127 127),Z620,Z620⟩,⟨Z1496,(R Z5565 u127 127),Z1496,Z1496⟩,⟨Z2345,(R Z6356 u85 85),Z2345,Z2345⟩,⟨Z3352,Z6998,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5055 u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1752 100),(R Z5816 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2590,Z6510,Z2590,Z2590⟩,⟨Z3566,Z7255,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7264,(R u1 Z4 1)⟩,⟨Z875,(R Z5065 u84 84),Z875,Z875⟩,⟨Z1763,Z5826,Z1763,Z1763⟩,⟨Z2608,Z6524,Z2608,Z2608⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,Z7551,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R Z5190 u84 84) u120 120),Z1076,Z1076⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z6746,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4288,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,(R Z5409 u120 120),Z1325,Z1325⟩,⟨Z2207,(R Z6186 u85 85),Z2207,Z2207⟩,⟨(R u121 Z3046 121),Z6878,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z629,(R (R Z4727 u120 120) u127 127),Z629,Z629⟩,⟨(R u126 Z1533 126),(R Z5576 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2382 126),Z6366,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z7014,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3642,Z7312,(R u65 Z23 65)⟩,⟨Z915,(R Z5094 u84 84),Z915,Z915⟩,⟨(R u100 Z1846 100),Z5848,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2646,Z6574,Z2646,Z2646⟩⟩,⟨⟨Z290,Z3884,Z7595,Z290⟩,⟨(R Z1124 u85 85),Z5283,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6046,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2848,Z6770,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z479 76),Z4392,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1367,(R Z5463 u127 127),Z1367,Z1367⟩,⟨Z2241,(R Z6234 u80 80),Z2241,Z2241⟩,⟨(R Z3119 u128 128),Z6898,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z684,Z4929,Z684,Z684⟩,⟨(R u96 Z1580 96),Z5741,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2426,Z6408,Z2426,Z2426⟩,⟨Z3427,(R Z7068 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,Z7366,(R u1 Z39 1)⟩,⟨(R Z969 u87 87),(R Z5148 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1871,(R Z5866 u120 120),Z1871,Z1871⟩,⟨Z2666,Z6628,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z318 71),(R Z4124 u84 84),Z7632,(R u71 Z318 71)⟩,⟨Z1183,Z5318,Z1183,Z1183⟩,⟨(R u57 Z2089 57),Z6098,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6805,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4610 u120 120),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1388,Z5492,Z1388,Z1388⟩,⟨(R u76 Z2275 76),Z6292,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6933 u80 80),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4976 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5776 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2464 64),Z6446,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3491,Z7174,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R Z7444 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,(R (R Z5171 u84 84) u127 127),Z986,Z986⟩,⟨Z1911,(R Z5972 u80 80),Z1911,Z1911⟩,⟨(R (R Z2714 u84 84) u120 120),Z6690,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4186 u84 84) u127 127),Z7753,(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z5380,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨(R u121 Z2964 121),Z6841,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4672 u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5538,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6324 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3320,Z6969,Z3320,Z3320⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z5040,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R Z1734 u36 36),(R Z5799 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2547 121),(R Z6484 u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z7224,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,Z7288,(R u1 Z11 1)⟩,⟨Z887,(R Z5069 u84 84),Z887,Z887⟩,⟨(R Z1789 u36 36),Z5833,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2613,Z6536,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,(R Z7568 u85 85),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5204,Z1088,Z1088⟩,⟨(R u104 Z1966 104),Z6020,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2826,(R Z6752 u85 85),Z2826,Z2826⟩⟩,⟨⟨Z436,(R Z4312 u127 127),Z436,Z436⟩,⟨Z1337,Z5413,Z1337,Z1337⟩,⟨Z2226,Z6194,Z2226,Z2226⟩,⟨(R u121 Z3059 121),Z6885,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,(R Z4731 u127 127),Z647,Z647⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5581 u120 120),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2390 126),Z6376,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z7026,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,Z7329,(R u65 Z27 65)⟩,⟨Z922,(R Z5100 u84 84),Z922,Z922⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5852 u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2652,Z6592,Z2652,Z2652⟩⟩,⟨⟨Z295,Z4064,Z7601,Z295⟩,⟨Z1128,(R Z5295 u120 120),Z1128,Z1128⟩,⟨(R u71 Z2021 71),(R Z6056 u85 85),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6775,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z485,(R Z4412 u120 120),Z485,Z485⟩,⟨Z1372,Z5476,Z1372,Z1372⟩,⟨Z2248,Z6244,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6905 u85 85),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z696,(R Z4936 u127 127),Z696,Z696⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5750 u120 120),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2431,Z6418,Z2431,Z2431⟩,⟨Z3443,(R Z7073 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,Z7393,(R u1 Z44 1)⟩,⟨Z974,(R (R Z5154 u84 84) u120 120),Z974,Z974⟩,⟨Z1877,(R (R Z5870 u120 120) u127 127),Z1877,Z1877⟩,⟨Z2671,Z6642,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z324 71),(R Z4136 u84 84),(R Z7650 u85 85),(R u71 Z324 71)⟩,⟨(R Z1203 u32 32),Z5325,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2112 121),Z6108,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),Z6811,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z545,(R Z4620 u127 127),Z545,Z545⟩,⟨Z1392,(R Z5498 u127 127),Z1392,Z1392⟩,⟨(R u100 Z2279 100),(R Z6300 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u64 Z3221 64),(R Z6938 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z723 7),Z5012,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5781,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2491 104),(R Z6456 u85 85),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3503,Z7181,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,Z7491,(R u71 (R u65 Z125 65) 71)⟩,⟨Z990,(R (R Z5175 u84 84) u120 120),Z990,Z990⟩,⟨Z1921,Z5980,Z1921,Z1921⟩,⟨(R (R Z2741 u54 54) u61 61),Z6702,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4200,Z7766,(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5387 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6160,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6849,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4699 u120 120),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1447,(R Z5550 u127 127),Z1447,Z1447⟩,⟨Z2325,(R Z6340 u80 80),Z2325,Z2325⟩,⟨Z3324,(R Z6980 u85 85),Z3324,Z3324⟩⟩,⟨⟨Z811,Z5047,Z811,Z811⟩,⟨(R u100 Z1740 100),Z5805,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2556,(R Z6492 u85 85),Z2556,Z2556⟩,⟨Z3534,(R Z7235 u85 85),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R Z7294 u80 80),(R u1 Z15 1)⟩,⟨Z907,(R Z5079 u84 84),Z907,Z907⟩,⟨(R u100 Z1793 100),(R Z5837 u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2623,Z6554,Z2623,Z2623⟩⟩,⟨⟨Z259,Z3859,Z7578,Z259⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5221 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6028,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,Z6757,Z2830,Z2830⟩⟩,⟨⟨(R Z461 u12 12),Z4334,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,(R Z5417 u127 127),Z1341,Z1341⟩,⟨Z2233,Z6206,Z2233,Z2233⟩,⟨(R u64 Z3088 64),(R Z6889 u85 85),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z652,(R Z4913 u84 84),Z652,Z652⟩,⟨(R u126 Z1546 126),(R (R Z5585 u120 120) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z6390,Z2401,Z2401⟩,⟨Z3388,Z7054,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z7339 u85 85),(R u65 Z31 65)⟩,⟨Z941,(R Z5110 u84 84),Z941,Z941⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5857 u120 120),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2658,Z6602,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),Z4108,Z7612,(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5302 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2058 104),Z6068,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z6785 u80 80),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z509,Z4548,Z509,Z509⟩,⟨Z1377,(R Z5480 u127 127),Z1377,Z1377⟩,⟨(R (R Z2267 u12 12) u36 36),Z6260,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u126 Z3198 126),Z6919,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z702 u80 80),Z4950,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u96 Z1643 96),(R Z5758 u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2448 u127 127),Z6426,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3456,Z7096,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R Z7409 u80 80),(R u65 Z64 65)⟩,⟨Z978,(R Z5159 u84 84),Z978,Z978⟩,⟨Z1893,Z5956,Z1893,Z1893⟩,⟨Z2679,Z6650,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z331 71),(R Z4168 u84 84),Z7732,(R u71 Z331 71)⟩,⟨(R u96 Z1222 96),Z5338,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2121 121),Z6118,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),Z6817,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4636,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1398,(R Z5503 u120 120),Z1398,Z1398⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6308 u80 80),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6949,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z746 71),Z5022,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z5787 u120 120) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),(R Z6464 u85 85),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,(R Z7199 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3801,Z7512,(R Z162 u12 12)⟩,⟨Z1027,(R (R Z5180 u84 84) u120 120),Z1027,Z1027⟩,⟨Z1931,Z5992,Z1931,Z1931⟩,⟨(R Z2767 u85 85),Z6712,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R u1 Z389 1),Z4228,Z7801,(R u1 Z389 1)⟩,⟨Z1302,Z5397,Z1302,Z1302⟩,⟨Z2183,Z6168,Z2183,Z2183⟩,⟨(R u57 Z3021 57),Z6857,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,(R Z4708 u127 127),Z609,Z609⟩,⟨(R (R Z1472 u30 30) u61 61),Z5561,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,Z6350,Z2339,Z2339⟩,⟨Z3339,Z6993,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),Z5052,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,(R Z5813 u127 127),Z1746,Z1746⟩,⟨(R (R Z2582 u54 54) u58 58),Z6504,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3550,Z7246,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7299 u80 80),(R u65 Z19 65)⟩,⟨(R Z911 u84 84),(R (R Z5085 u84 84) u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1799 100),(R Z5844 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2640,Z6564,Z2640,Z2640⟩⟩,⟨⟨Z268,Z3868,Z7590,Z268⟩,⟨Z1118,(R Z5267 u127 127),Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z6038,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2837,Z6766,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z470 76),Z4356,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1358,(R Z5428 u120 120),Z1358,Z1358⟩,⟨Z2237,Z6224,Z2237,Z2237⟩,⟨(R Z3095 u58 58),Z6893,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z663,(R Z4919 u84 84),Z663,Z663⟩,⟨(R Z1574 u32 32),Z5723,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2413,Z6400,Z2413,Z2413⟩,⟨Z3415,Z7059,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3679,Z7358,Z35⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5114 u84 84) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5861 u120 120) u127 127),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2662,Z6620,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z314 7),Z4116,Z7627,(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5309 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2071 104),Z6080,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2941 57),Z6795,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z519,Z4590,Z519,Z519⟩,⟨Z1384,Z5486,Z1384,Z1384⟩,⟨Z2271,Z6280,Z2271,Z2271⟩,⟨(R u126 Z3206 126),Z6924,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4963 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5768,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2452 u127 127),Z6438,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3471,Z7133,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R (R Z7426 u80 80) u85 85),(R u65 Z69 65)⟩,⟨Z982,(R Z5167 u84 84),Z982,Z982⟩,⟨Z1899,Z5964,Z1899,Z1899⟩,⟨Z2694,Z6666,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4178 u84 84) u120 120),Z7740,(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5372 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6126,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),Z6835,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4648 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1423 76),(R (R Z5507 u120 120) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2287 76),(R Z6316 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6960,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z754 u80 80),Z5036,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1729,Z5794,Z1729,Z1729⟩,⟨(R u121 Z2538 121),(R Z6472 u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,Z7217,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3809,Z7539,(R (R Z166 u12 12) u36 36)⟩,⟨Z1044,(R Z5185 u84 84),Z1044,Z1044⟩,⟨(R u104 Z1951 104),Z6000,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2803 126),Z6720,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4250 u127 127),Z7822,(R u65 Z418 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5402 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨(R u57 Z3031 57),Z6867,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z621,(R Z4722 u120 120),Z621,Z621⟩,⟨(R Z1497 u85 85),Z5568,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2346,Z6358,Z2346,Z2346⟩,⟨Z3353,Z6999,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z853 65),(R Z5056 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1753 100),Z5817,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2599,Z6512,Z2599,Z2599⟩,⟨Z3568,Z7258,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7270,(R u1 Z5 1)⟩,⟨Z877,(R Z5066 u84 84),Z877,Z877⟩,⟨Z1765,(R Z5827 u127 127),Z1765,Z1765⟩,⟨Z2610,Z6526,Z2610,Z2610⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,Z7563,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1077,Z1077⟩,⟨(R u104 Z1962 104),Z6014,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2818 126),Z6748,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4292,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,Z5410,Z1328,Z1328⟩,⟨Z2220,(R Z6188 u85 85),Z2220,Z2220⟩,⟨(R u121 Z3047 121),Z6879,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z635,(R (R Z4728 u120 120) u127 127),Z635,Z635⟩,⟨(R u126 Z1535 126),Z5577,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2384 126),Z6368,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z7015,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7320 u85 85),(R u65 Z24 65)⟩,⟨(R Z916 u84 84),(R Z5096 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1848 100),(R Z5849 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2648,Z6576,Z2648,Z2648⟩⟩,⟨⟨Z291,Z3898,Z7596,Z291⟩,⟨(R Z1125 u85 85),(R Z5284 u127 127),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u71 Z2016 71),Z6048,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2850,Z6771,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z480 76),Z4396,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1368,(R Z5470 u120 120),Z1368,Z1368⟩,⟨Z2242,(R Z6236 u80 80),Z2242,Z2242⟩,⟨(R Z3120 u128 128),Z6899,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z685,Z4930,Z685,Z685⟩,⟨(R u96 Z1582 96),(R Z5742 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2427,Z6410,Z2427,Z2427⟩,⟨Z3428,(R Z7069 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,Z7368,(R u1 Z40 1)⟩,⟨Z971,(R Z5150 u84 84),Z971,Z971⟩,⟨Z1873,(R (R Z5867 u120 120) u127 127),Z1873,Z1873⟩,⟨Z2667,Z6630,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z319 71),(R Z4128 u84 84),(R Z7641 u85 85),(R u71 Z319 71)⟩,⟨Z1194,Z5321,Z1194,Z1194⟩,⟨(R u57 Z2095 57),Z6100,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),Z6807,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4612 u120 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1389,(R Z5493 u127 127),Z1389,Z1389⟩,⟨(R u100 Z2276 100),(R Z6294 u80 80),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u64 Z3217 64),(R (R Z6934 u80 80) u85 85),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4978 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z5777,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2473 64),Z6448,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3498,Z7175,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R Z7449 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z987,(R Z5172 u84 84),Z987,Z987⟩,⟨Z1914,Z5974,Z1914,Z1914⟩,⟨Z2719,Z6694,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4188 u84 84) u127 127),Z7757,(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R Z5381 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6144,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6842,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4676,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u96 Z1433 96),Z5540,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6326 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,(R Z6972 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R Z782 u32 32),(R Z5044 u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1735 u36 36),Z5800,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2548 121),(R Z6486 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z7225,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z7290,(R u1 Z12 1)⟩,⟨Z895,(R (R Z5070 u84 84) u120 120),Z895,Z895⟩,⟨(R Z1790 u36 36),(R Z5834 u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2616,Z6542,Z2616,Z2616⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3841,(R Z7569 u85 85),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5205 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1975,Z6022,Z1975,Z1975⟩,⟨Z2827,Z6753,Z2827,Z2827⟩⟩,⟨⟨Z440,Z4313,Z440,Z440⟩,⟨Z1338,(R Z5414 u127 127),Z1338,Z1338⟩,⟨Z2228,Z6196,Z2228,Z2228⟩,⟨(R u121 Z3060 121),(R Z6886 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z649,(R Z4732 u127 127),Z649,Z649⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5582,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2391 126),Z6378,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,Z7033,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7330,(R u65 Z28 65)⟩,⟨Z926,(R (R Z5101 u84 84) u127 127),Z926,Z926⟩,⟨(R u100 Z1854 100),(R Z5854 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2655,Z6594,Z2655,Z2655⟩⟩,⟨⟨Z296,Z4068,Z7602,Z296⟩,⟨(R u7 Z1132 7),Z5296,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z6058,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2874 u87 87) u120 120),Z6777,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z486,Z4416,Z486,Z486⟩,⟨Z1373,Z5477,Z1373,Z1373⟩,⟨Z2254,(R Z6248 u85 85),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6914,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z699 u80 80),Z4945,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u96 Z1633 96),(R (R Z5751 u120 120) u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2432,Z6420,Z2432,Z2432⟩,⟨Z3445,(R Z7074 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,Z7394,(R u1 Z45 1)⟩,⟨Z975,(R Z5155 u84 84),Z975,Z975⟩,⟨Z1879,(R Z5871 u127 127),Z1879,Z1879⟩,⟨Z2673,Z6644,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z326 71),(R Z4154 u84 84),(R Z7687 u85 85),(R u71 Z326 71)⟩,⟨Z1205,(R Z5326 u127 127),Z1205,Z1205⟩,⟨(R u121 Z2115 121),(R Z6112 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z6814,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4624,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1393,Z5499,Z1393,Z1393⟩,⟨Z2280,(R (R Z6302 u80 80) u85 85),Z2280,Z2280⟩,⟨Z3231,(R Z6942 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z725 7),Z5014,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5782 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6458 u85 85),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3505,Z7184,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,Z7499,(R u71 (R u65 Z126 65) 71)⟩,⟨Z992,(R Z5176 u84 84),Z992,Z992⟩,⟨Z1922,(R Z5984 u85 85),Z1922,Z1922⟩,⟨Z2746,Z6704,Z2746,Z2746⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4216,Z7767,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1280 121),Z5388,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z6162,Z2171,Z2171⟩,⟨Z3018,Z6852,Z3018,Z3018⟩⟩,⟨⟨Z599,(R Z4700 u120 120),Z599,Z599⟩,⟨Z1461,Z5555,Z1461,Z1461⟩,⟨Z2332,(R Z6342 u80 80),Z2332,Z2332⟩,⟨Z3325,Z6990,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z814 1),(R Z5048 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1741 100),(R Z5806 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2560,Z6498,Z2560,Z2560⟩,⟨Z3545,(R Z7236 u85 85),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R (R Z7295 u80 80) u85 85),(R u1 Z16 1)⟩,⟨Z908,(R Z5081 u84 84),Z908,Z908⟩,⟨(R u100 Z1794 100),(R Z5840 u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2632,Z6556,Z2632,Z2632⟩⟩,⟨⟨Z262,Z3861,Z7586,Z262⟩,⟨Z1113,Z5231,Z1113,Z1113⟩,⟨(R u7 Z1993 7),Z6030,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2831,Z6760,Z2831,Z2831⟩⟩,⟨⟨(R Z462 u12 12),Z4336,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1346,Z5423,Z1346,Z1346⟩,⟨Z2234,Z6208,Z2234,Z2234⟩,⟨(R u64 Z3089 64),Z6890,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z653,(R Z4914 u84 84),Z653,Z653⟩,⟨Z1553,(R Z5586 u127 127),Z1553,Z1553⟩,⟨Z2402,Z6392,Z2402,Z2402⟩,⟨Z3390,Z7055,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7342 u85 85),(R u65 Z32 65)⟩,⟨Z942,(R Z5111 u84 84),Z942,Z942⟩,⟨(R u100 Z1859 100),Z5858,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2659,Z6608,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z305 7),(R Z4110 u120 120),Z7615,(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5305,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6074,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2885,(R Z6791 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z514 u12 12),(R Z4552 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1378,Z5481,Z1378,Z1378⟩,⟨(R (R Z2268 u12 12) u36 36),Z6264,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u126 Z3199 126),(R Z6920 u85 85),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z703,(R Z4951 u127 127),Z703,Z703⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5759,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2449,Z6428,Z2449,Z2449⟩,⟨Z3458,Z7097,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R Z7412 u80 80),(R u65 Z66 65)⟩,⟨Z979,(R (R Z5162 u84 84) u120 120),Z979,Z979⟩,⟨Z1894,Z5958,Z1894,Z1894⟩,⟨Z2681,Z6652,Z2681,Z2681⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4170 u84 84),Z7735,(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5339 u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2123 121),Z6120,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),(R Z6825 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4640 u120 120),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1403,Z5504,Z1403,Z1403⟩,⟨(R u76 Z2284 76),(R Z6310 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6952,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5026 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5788 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),(R Z6466 u85 85),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3515,(R Z7200 u80 80),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3803,Z7520,(R (R Z163 u12 12) u36 36)⟩,⟨Z1032,(R Z5181 u84 84),Z1032,Z1032⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5994,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2769 u85 85),Z6713,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R u1 Z392 1),Z4236,Z7813,(R u1 Z392 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5399,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2185,Z6172,Z2185,Z2185⟩,⟨(R u57 Z3022 57),Z6861,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z615,(R Z4712 u120 120),Z615,Z615⟩,⟨Z1485,Z5562,Z1485,Z1485⟩,⟨Z2342,Z6352,Z2342,Z2342⟩,⟨Z3341,Z6995,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z845 65),(R Z5053 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1749 100),(R Z5814 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6506,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3563,Z7251,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7303 u80 80),(R u65 Z20 65)⟩,⟨(R Z912 u84 84),(R Z5086 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1805,Z5845,Z1805,Z1805⟩,⟨Z2643,Z6566,Z2643,Z2643⟩⟩,⟨⟨Z269,Z3875,Z7591,Z269⟩,⟨Z1119,Z5275,Z1119,Z1119⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6040,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2839,(R Z6767 u85 85),Z2839,Z2839⟩⟩,⟨⟨Z476,(R Z4360 u120 120),Z476,Z476⟩,⟨Z1363,Z5429,Z1363,Z1363⟩,⟨Z2238,Z6226,Z2238,Z2238⟩,⟨Z3105,Z6894,Z3105,Z3105⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4920 u84 84) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1577 u32 32),(R Z5724 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2417,(R Z6402 u85 85),Z2417,Z2417⟩,⟨Z3422,Z7060,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,Z7359,(R u1 Z36 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5145 u84 84) u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5862 u127 127),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2663,Z6622,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z315 7),(R Z4120 u127 127),Z7628,(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5310 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6086,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u57 Z2945 57),Z6796,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4596,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1385,(R Z5487 u127 127),Z1385,Z1385⟩,⟨(R u76 Z2272 76),Z6284,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3207 126),Z6928,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4964,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5771 u120 120),Z1659,Z1659⟩,⟨(R Z2453 u127 127),Z6440,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3472,Z7150,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R (R Z7432 u80 80) u85 85),(R u65 Z70 65)⟩,⟨Z983,(R Z5168 u84 84),Z983,Z983⟩,⟨Z1902,Z5966,Z1902,Z1902⟩,⟨(R u100 Z2695 100),Z6668,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4180 u84 84) u120 120),Z7746,(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),Z5373,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2131,Z6128,Z2131,Z2131⟩,⟨(R u121 Z2961 121),Z6837,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4664 u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5508 u127 127),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6318 u80 80),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3317,Z6961,Z3317,Z3317⟩⟩,⟨⟨Z773,Z5037,Z773,Z773⟩,⟨Z1730,(R Z5795 u127 127),Z1730,Z1730⟩,⟨(R u121 Z2541 121),(R Z6478 u85 85),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,Z7218,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3818,Z7540,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1046,(R (R Z5187 u84 84) u120 120),Z1046,Z1046⟩,⟨(R u104 Z1952 104),Z6002,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2806 126),Z6729,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4252 u127 127),Z7842,(R u65 Z421 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5405 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2194,Z6180,Z2194,Z2194⟩,⟨(R u57 Z3032 57),Z6868,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z623,(R Z4723 u120 120),Z623,Z623⟩,⟨(R Z1498 u85 85),(R Z5569 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2347,Z6360,Z2347,Z2347⟩,⟨Z3355,Z7001,Z3355,Z3355⟩⟩,⟨⟨(R Z859 u85 85),(R Z5057 u84 84),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u100 Z1754 100),(R Z5820 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2602,Z6518,Z2602,Z2602⟩,⟨Z3569,Z7259,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z7276,(R u1 Z6 1)⟩,⟨Z879,(R Z5067 u84 84),Z879,Z879⟩,⟨(R Z1787 u36 36),Z5828,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2611,Z6528,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,Z7565,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z5192 u84 84) u127 127),Z1079,Z1079⟩,⟨(R u104 Z1963 104),Z6016,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2821 u120 120),Z6750,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4304 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,(R Z5411 u127 127),Z1331,Z1331⟩,⟨Z2222,Z6190,Z2222,Z2222⟩,⟨(R u121 Z3048 121),Z6883,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z641,(R Z4729 u127 127),Z641,Z641⟩,⟨(R u126 Z1536 126),(R Z5578 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2386 126),Z6370,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z7021,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,Z7322,(R u65 Z25 65)⟩,⟨Z917,(R Z5098 u84 84),Z917,Z917⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5850 u120 120),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2649,Z6580,Z2649,Z2649⟩⟩,⟨⟨Z293,Z3958,Z7598,Z293⟩,⟨(R Z1126 u85 85),Z5288,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u71 Z2018 71),Z6052,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2851,Z6772,Z2851,Z2851⟩⟩,⟨⟨(R u76 Z481 76),Z4406,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1369,(R Z5472 u127 127),Z1369,Z1369⟩,⟨Z2243,Z6238,Z2243,Z2243⟩,⟨Z3121,Z6900,Z3121,Z3121⟩⟩,⟨⟨Z686,Z4931,Z686,Z686⟩,⟨(R u96 Z1585 96),(R Z5744 u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2428,Z6412,Z2428,Z2428⟩,⟨Z3430,(R (R Z7070 u80 80) u85 85),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,Z7379,(R u1 Z41 1)⟩,⟨Z972,(R Z5151 u84 84),Z972,Z972⟩,⟨Z1874,(R Z5868 u127 127),Z1874,Z1874⟩,⟨Z2668,Z6632,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),(R Z4130 u84 84),(R Z7643 u85 85),(R u71 Z320 71)⟩,⟨Z1195,Z5323,Z1195,Z1195⟩,⟨(R u57 Z2100 57),Z6102,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2950 121),Z6808,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z531,Z4616,Z531,Z531⟩,⟨Z1390,(R Z5496 u120 120),Z1390,Z1390⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6296 u80 80),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u64 Z3219 64),(R Z6936 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z720 7),Z5010,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5778 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2482 104),(R Z6450 u85 85),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3500,Z7178,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R Z7466 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z988,(R Z5173 u84 84),Z988,Z988⟩,⟨Z1919,Z5976,Z1919,Z1919⟩,⟨Z2735,Z6698,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),Z4195,Z7763,(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z5383,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6148,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6845,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4684 u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1436 76),Z5547,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6328 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3322,(R Z6973 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5045,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1736 u36 36),(R Z5801 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2550 121),(R Z6488 u85 85),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,(R Z7229 u85 85),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,Z7292,(R u1 Z13 1)⟩,⟨Z897,(R Z5071 u84 84),Z897,Z897⟩,⟨Z1791,(R Z5835 u120 120),Z1791,Z1791⟩,⟨Z2619,Z6544,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R Z7576 u85 85),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5206,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,Z6024,Z1977,Z1977⟩,⟨Z2828,Z6755,Z2828,Z2828⟩⟩,⟨⟨Z459,Z4316,Z459,Z459⟩,⟨Z1339,(R Z5415 u120 120),Z1339,Z1339⟩,⟨Z2230,Z6200,Z2230,Z2230⟩,⟨(R Z3069 u127 127),Z6887,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z650,(R Z4904 u84 84),Z650,Z650⟩,⟨(R u126 Z1544 126),(R Z5583 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),Z6380,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z7035,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R Z7333 u85 85),(R u65 Z29 65)⟩,⟨Z938,(R Z5106 u84 84),Z938,Z938⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5855,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2656,Z6596,Z2656,Z2656⟩⟩,⟨⟨Z297,Z4092,Z7603,Z297⟩,⟨(R u7 Z1135 7),(R Z5297 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z6060,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),(R Z6780 u80 80),(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z491,(R Z4420 u127 127),Z491,Z491⟩,⟨Z1375,(R Z5478 u120 120),Z1375,Z1375⟩,⟨(R (R Z2264 u12 12) u36 36),Z6252,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6915,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z700 u80 80),Z4946,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u96 Z1634 96),(R Z5752 u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2434,Z6422,Z2434,Z2434⟩,⟨Z3446,(R Z7078 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7401 u80 80),(R u65 Z62 65)⟩,⟨Z976,(R (R Z5156 u84 84) u127 127),Z976,Z976⟩,⟨Z1885,(R (R Z5872 u120 120) u127 127),Z1885,Z1885⟩,⟨Z2675,Z6646,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z327 71),(R Z4156 u84 84),Z7695,(R u71 Z327 71)⟩,⟨(R Z1206 u32 32),Z5336,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2117 121),Z6114,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),Z6815,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4630,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1394,(R Z5500 u120 120),Z1394,Z1394⟩,⟨(R u76 Z2281 76),(R (R Z6304 u80 80) u85 85),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3237 u61 61),(R Z6944 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z742 71),Z5015,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z5784,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z6460 u85 85),Z2507,Z2507⟩,⟨Z3506,Z7185,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,Z7500,(R u71 (R u65 Z127 65) 71)⟩,⟨Z994,(R (R Z5177 u84 84) u127 127),Z994,Z994⟩,⟨Z1923,Z5986,Z1923,Z1923⟩,⟨Z2757,Z6708,Z2757,Z2757⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4221,Z7768,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1282,(R Z5389 u127 127),Z1282,Z1282⟩,⟨Z2177,Z6164,Z2177,Z2177⟩,⟨(R u57 Z3019 57),Z6854,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z605,Z4704,Z605,Z605⟩,⟨(R (R Z1469 u30 30) u61 61),Z5557,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2334,(R Z6344 u80 80),Z2334,Z2334⟩,⟨Z3326,Z6991,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z817 1),Z5049,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z5809,Z1743,Z1743⟩,⟨Z2576,Z6500,Z2576,Z2576⟩,⟨Z3547,Z7241,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R Z7297 u80 80),(R u1 Z17 1)⟩,⟨Z909,(R Z5082 u84 84),Z909,Z909⟩,⟨(R u100 Z1796 100),Z5841,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2635,Z6560,Z2635,Z2635⟩⟩,⟨⟨Z265,Z3864,Z7588,Z265⟩,⟨Z1114,(R Z5234 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6032,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2833,Z6761,Z2833,Z2833⟩⟩,⟨⟨(R u76 Z467 76),Z4340,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1347,Z5426,Z1347,Z1347⟩,⟨Z2235,Z6212,Z2235,Z2235⟩,⟨(R u64 Z3090 64),Z6891,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z654,(R Z4915 u84 84),Z654,Z654⟩,⟨Z1564,Z5715,Z1564,Z1564⟩,⟨Z2404,Z6394,Z2404,Z2404⟩,⟨Z3412,(R Z7056 u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7349,(R u65 Z33 65)⟩,⟨Z943,(R (R Z5112 u84 84) u120 120),Z943,Z943⟩,⟨(R u100 Z1860 100),(R Z5859 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2660,Z6614,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z306 7),(R Z4112 u120 120),Z7621,(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5306 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6076,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u57 Z2939 57),Z6793,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4580 u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1379,Z5484,Z1379,Z1379⟩,⟨Z2269,Z6268,Z2269,Z2269⟩,⟨(R u126 Z3204 126),Z6922,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z704 u80 80),Z4957,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5760 u127 127),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R Z2450 u127 127),Z6434,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3469,Z7105,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R Z7413 u80 80),(R u65 Z67 65)⟩,⟨Z980,(R Z5163 u84 84),Z980,Z980⟩,⟨Z1895,Z5960,Z1895,Z1895⟩,⟨Z2684,Z6658,Z2684,Z2684⟩⟩,⟨⟨Z334,(R Z4172 u84 84),Z7738,Z334⟩,⟨(R u57 Z1239 57),(R Z5370 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z6122 u85 85),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2958 121),Z6829,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4644,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1409,(R Z5505 u127 127),Z1409,Z1409⟩,⟨(R u100 Z2285 100),(R Z6312 u80 80),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6957,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),Z5027,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5790,Z1706,Z1706⟩,⟨(R u57 Z2518 57),(R Z6468 u85 85),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z7208,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3805,Z7521,(R Z164 u36 36)⟩,⟨Z1038,(R (R Z5182 u84 84) u127 127),Z1038,Z1038⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5996,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R Z2770 u85 85),Z6717,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R u1 Z398 1),Z4240,Z7817,(R u1 Z398 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5400 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2186,(R Z6174 u80 80),Z2186,Z2186⟩,⟨(R u57 Z3029 57),Z6865,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z618,Z4716,Z618,Z618⟩,⟨(R Z1495 u85 85),(R Z5563 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2344,(R Z6354 u85 85),Z2344,Z2344⟩,⟨Z3351,Z6997,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z847 65),(R Z5054 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1750 100),(R (R Z5815 u120 120) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6508,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3564,Z7254,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7307,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R (R Z5087 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1817,(R Z5846 u127 127),Z1817,Z1817⟩,⟨Z2644,Z6568,Z2644,Z2644⟩⟩,⟨⟨Z270,Z3881,Z7593,Z270⟩,⟨Z1121,(R Z5276 u127 127),Z1121,Z1121⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6042 u80 80),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2840,Z6768,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z477 76),Z4364,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1364,(R Z5430 u127 127),Z1364,Z1364⟩,⟨Z2239,Z6228,Z2239,Z2239⟩,⟨Z3117,Z6895,Z3117,Z3117⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4921,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1578 u32 32),(R Z5735 u120 120),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2423,(R Z6404 u85 85),Z2423,Z2423⟩,⟨Z3424,Z7064,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7360,(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z5146 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1864 100),(R Z5863 u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2664,Z6624,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z316 7),(R Z4121 u84 84),Z7630,(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5311 u120 120) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u104 Z2080 104) u120 120),Z6092,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u57 Z2946 57),Z6802,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4602,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1386,Z5490,Z1386,Z1386⟩,⟨(R u100 Z2273 100),Z6286,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3208 126),Z6929,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4965 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z5772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6442,Z2454,Z2454⟩,⟨Z3473,Z7162,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R Z7436 u80 80),(R u65 Z71 65)⟩,⟨Z984,(R (R Z5169 u84 84) u120 120),Z984,Z984⟩,⟨Z1903,Z5968,Z1903,Z1903⟩,⟨(R u100 Z2700 100),Z6670,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4182 u84 84),Z7751,(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),Z5375,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨(R u121 Z2962 121),Z6838,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4667,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 Z1427 96),Z5534,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2295,(R Z6320 u80 80),Z2295,Z2295⟩,⟨Z3318,Z6965,Z3318,Z3318⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5038,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1731,Z5796,Z1731,Z1731⟩,⟨(R u121 Z2542 121),(R Z6480 u85 85),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,Z7221,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3823,Z7544,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1047,(R Z5188 u84 84),Z1047,Z1047⟩,⟨(R u104 Z1953 104),Z6004,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2807 126),Z6735,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4256,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,Z5406,Z1316,Z1316⟩,⟨Z2196,Z6182,Z2196,Z2196⟩,⟨(R u57 Z3033 57),Z6870,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,(R Z4724 u120 120),Z625,Z625⟩,⟨(R Z1499 u85 85),(R Z5571 u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u126 Z2377 126),Z6362,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,Z7009,Z3357,Z3357⟩⟩,⟨⟨Z864,(R Z5059 u84 84),Z864,Z864⟩,⟨Z1757,Z5821,Z1757,Z1757⟩,⟨Z2605,Z6520,Z2605,Z2605⟩,⟨Z3570,Z7262,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39372 ok39372)
