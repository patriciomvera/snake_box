import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s12071 : Store4 := (node (node (node (node (node (lf 155653) (lf 14966972619) (lf 9060139036) (lf 1130525563669954602)) (node (lf 3288473609) (lf 14967029966) (lf 131949851967540) (lf 1044942872669356040)) (node (lf 129205167038635) (lf 69826438324327) (lf 1080976068808933452) (lf 891820484265033796)) (node (lf 125908377182403) (lf 991329) (lf 138004682096648) (lf 125908377182403))) (node (node (lf 1335435) (lf 14698602707) (lf 9060728952) (lf 138002265882686)) (node (lf 119857170497674) (lf 128108474179749) (lf 8456503350) (lf 8191264172823892541452)) (node (lf 129753983254668) (lf 16175194345) (lf 117656200675414) (lf 129753983254668)) (node (lf 1035941177349128326) (lf 3227943) (lf 138004682096660) (lf 1035941177349128326))) (node (node (lf 319495) (lf 135254830145746) (lf 94566456131628) (lf 1130525565817438282)) (node (lf 6778429477) (lf 9076870067985174806694) (lf 1035930177333149754) (lf 5905973270)) (node (lf 12550824099) (lf 2056403) (lf 131949449314400) (lf 12550824099)) (node (lf 58829979623499) (lf 3178821) (lf 1130512368456482842) (lf 58829979623499))) (node (node (lf 81000833945388945089052676) (lf 1558297154224275530) (lf 8053506100) (lf 5905760264)) (node (lf 126455515504774) (lf 61030076604459) (lf 8053850184) (lf 7305793449980110340134)) (node (lf 69823216705591) (lf 1693419988264484952) (lf 134701314785288) (lf 69823216705591)) (node (lf 13758931085) (lf 3506533) (lf 134701314867238) (lf 13758931085)))) (node (node (node (lf 548883) (lf 16040845519) (lf 9060679734) (lf 16844832816)) (node (lf 115460667555987) (lf 7181492323) (lf 6443040822) (lf 122052099637256)) (node (lf 8633913990596238000266) (lf 110621361578709332299202606) (lf 963886876543598676) (lf 8633913990596238000266)) (node (lf 1026937276964839618) (lf 3326217) (lf 137998104920076) (lf 1026937276964839618))) (node (node (lf 1597603) (lf 1531270608053633044) (lf 6443040796) (lf 138004682096702)) (node (lf 2080595991) (lf 9003074085041038983332) (lf 981886979388538938) (lf 882796790993436692)) (node (lf 4228243499) (lf 974899) (lf 119854821277786) (lf 4228243499)) (node (lf 57729259987013) (lf 3457325) (lf 16442064918) (lf 57729259987013))) (node (node (lf 4899086345) (lf 53332287348821) (lf 94564443029548) (lf 134705744511064)) (node (lf 94569074278532) (lf 8121032807) (lf 112158239719496) (lf 7305658340891777351716)) (node (lf 1387137825643986964) (lf 1728691) (lf 1080989262948466788) (lf 1387137825643986964)) (node (lf 129207314784459) (lf 3195211) (lf 1130534358689366042) (lf 129207314784459))) (node (node (lf 112159649513604) (lf 14832853205) (lf 8053653556) (lf 891802890870751240)) (node (lf 3288653833) (lf 9224435015574619766954) (lf 125352379449416) (lf 8560181054193896308774)) (node (lf 5033746499) (lf 2056429) (lf 16844718088) (lf 5033746499)) (node (lf 1695823) (lf 3457387) (lf 1130511269750145062) (lf 1695823)))) (node (node (node (lf 1204357) (lf 1966284) (lf 963886877550231636) (lf 138001997414448)) (node (lf 10256777044239291965446) (lf 15369789603) (lf 116554675683382) (lf 76969035333644)) (node (lf 26941055131661) (lf 132507192058063) (lf 116556689047636) (lf 26941055131661)) (node (lf 1026937276964839556) (lf 3244303) (lf 1130534357749841932) (lf 1026937276964839556))) (node (node (lf 4630585349) (lf 1098999269653364932) (lf 8053850140) (lf 1103509465208782916)) (node (lf 6375858207) (lf 108203214782563847118798886) (lf 954865384040333370) (lf 108856349163540)) (node (lf 7449600047) (lf 2056437) (lf 1080983765792981082) (lf 7449600047)) (node (lf 57729259986953) (lf 3473717) (lf 16442392598) (lf 57729259986953))) (node (node (lf 352267) (lf 66526963769431) (lf 8412670155297269645356) (lf 76967156219912)) (node (lf 1026915284114751620) (lf 7047258185) (lf 1053958868151468104) (lf 891802890870849572)) (node (lf 11437512780695877238806) (lf 8523817079) (lf 131949852033136) (lf 11437512780695877238806)) (node (lf 8634058123378647646346) (lf 3490133) (lf 134701180649508) (lf 8634058123378647646346))) (node (node (lf 1433739) (lf 1826911) (lf 119855223881780) (lf 891803990382395400)) (node (lf 1333122666856742920) (lf 15906726061) (lf 954875279242330188) (lf 891820483057057840)) (node (lf 8338874188302428700867) (lf 137455329968348) (lf 134703462531080) (lf 8338874188302428700867)) (node (lf 6375989319) (lf 3252619) (lf 134701315194918) (lf 6375989319)))) (node (node (node (lf 1204359) (lf 14430150867) (lf 117656804851798) (lf 134705744511024)) (node (lf 50031738740763) (lf 1603338648727339044) (lf 119855223881782) (lf 1044912086343385100)) (node (lf 95119232770189) (lf 1076488969238724782) (lf 8412697199984778100822) (lf 95119232770189)) (node (lf 98531217785703672605851654) (lf 3162391) (lf 16442064916) (lf 98531217785703672605851654))) (node (node (lf 13221601413) (lf 48934106488855) (lf 128651317035036) (lf 1130525565549002822)) (node (lf 11476983971) (lf 9076870068535266394278) (lf 981886981804605498) (lf 127550328864788)) (node (lf 3288702993) (lf 2056439) (lf 126451891093600) (lf 3288702993)) (node (lf 57730333745161) (lf 3359035) (lf 1130496975293464602) (lf 57730333745161))) (node (node (lf 1663115) (lf 66526426865737) (lf 94566053838892) (lf 5905743880)) (node (lf 127005338427555) (lf 132506789404901) (lf 117655797940296) (lf 8560181053094384680996)) (node (lf 137451504287914) (lf 7986798679) (lf 16441851912) (lf 137451504287914)) (node (lf 13758980293) (lf 3318163) (lf 134701180977188) (lf 13758980293))) (node (node (lf 1695919) (lf 69825364451415) (lf 8456503348) (lf 5905973256)) (node (lf 90068884478223274941366282) (lf 15906676941) (lf 112158239883340) (lf 111056580591664)) (node (lf 55531042054213) (lf 1040505) (lf 16845045768) (lf 55531042054213)) (node (lf 1695943) (lf 3187075) (lf 138000118300714) (lf 1695943))))) (node (node (node (node (lf 155659) (lf 16040714443) (lf 9060139060) (lf 1130531061228175402)) (node (lf 1543675923) (lf 122610177982670) (lf 8456699956) (lf 108857557303304)) (node (lf 6862972516324592599178) (lf 61030076833871) (lf 1080976069211586636) (lf 8560181070686570725444)) (node (lf 125908377247941) (lf 925793) (lf 1130493675819008012) (lf 125908377247941))) (node (node (lf 1597579) (lf 14698569923) (lf 8053489692) (lf 16442392638)) (node (lf 119859250946186) (lf 9003074085041039229124) (lf 126452293746742) (lf 999876089399148556)) (node (lf 1433647) (lf 16175177961) (lf 1026938371241181270) (lf 1433647)) (node (lf 1035945575395639430) (lf 3260711) (lf 137999044263958) (lf 1035945575395639430))) (node (node (lf 581639) (lf 135254360342726) (lf 94566053494828) (lf 1130531063375659082)) (node (lf 55528894341157) (lf 1908841) (lf 1053944575440011322) (lf 747682206444732442)) (node (lf 12550824083) (lf 2056371) (lf 131949851967584) (lf 12550824083)) (node (lf 58829979607107) (lf 3227975) (lf 1130514567479771162) (lf 58829979607107))) (node (node (lf 81000834017446539126980612) (lf 9224371956933029675210) (lf 102263037575220) (lf 891797393312530440)) (node (lf 1035923583015338118) (lf 1630363545429098538) (lf 8456503368) (lf 882796792335859750)) (node (lf 11732696719070832476190) (lf 2056427) (lf 137999849668616) (lf 11732696719070832476190)) (node (lf 14832738445) (lf 3539301) (lf 137999849750566) (lf 14832738445)))) (node (node (node (lf 548899) (lf 16174932173) (lf 981886982677020730) (lf 134703328297008)) (node (lf 46732801187861) (lf 15504023779) (lf 8053653558) (lf 127550328864776)) (node (lf 8633913991695749628042) (lf 132507192090855) (lf 981901275455766612) (lf 8633913991695749628042)) (node (lf 954875284410613892) (lf 3178765) (lf 137998105034764) (lf 954875284410613892))) (node (node (lf 7158066364012550996100) (lf 1531272257522401300) (lf 8053653532) (lf 1103490773510832196)) (node (lf 4228112411) (lf 1892455) (lf 102261024423994) (lf 891803990382395412)) (node (lf 7449468971) (lf 811091) (lf 119855223930970) (lf 7449468971)) (node (lf 40136939708425) (lf 3375413) (lf 16844718102) (lf 40136939708425))) (node (node (lf 9740205138888510980100) (lf 48934106603593) (lf 94566053642284) (lf 134706147213400)) (node (lf 125355869642914) (lf 7047274569) (lf 963886874261880904) (lf 747687704002871332)) (node (lf 169328347742228) (lf 9224480056518695862450) (lf 125352782266468) (lf 169328347742228)) (node (lf 8043708269824413548682) (lf 3457357) (lf 1103473179177041956) (lf 8043708269824413548682))) (node (node (lf 918828891447050372) (lf 14832853197) (lf 112158642372660) (lf 90165859352584)) (node (lf 7046750217) (lf 16175177963) (lf 126451891093576) (lf 909818390100131878)) (node (lf 13356277955) (lf 2056413) (lf 16442179592) (lf 13356277955)) (node (lf 5302214727) (lf 3285391) (lf 1103490771497566246) (lf 5302214727)))) (node (node (node (lf 1335429) (lf 5839167571) (lf 116557293027412) (lf 138002265882672)) (node (lf 84023517546408279781031942) (lf 15772475619) (lf 116556286296118) (lf 882782497342128140)) (node (lf 26941055082509) (lf 132507192058031) (lf 1026937271326900308) (lf 26941055082509)) (node (lf 1630279) (lf 3260687) (lf 137999044263956) (lf 1630279))) (node (node (lf 1409392645) (lf 134155184283844) (lf 8456503324) (lf 1130531062973005892)) (node (lf 11208532131) (lf 131407277777063) (lf 963872583295090746) (lf 107758045659156)) (node (lf 11745452199) (lf 2007267) (lf 119855224127578) (lf 11745452199)) (node (lf 57730333745221) (lf 3506485) (lf 138003608223766) (lf 57730333745221))) (node (node (lf 1155211) (lf 66526426882121) (lf 954857687056285740) (lf 891789696731021320)) (node (lf 125355869642884) (lf 8121098345) (lf 116556286296136) (lf 90165859450916)) (node (lf 34638576050203) (lf 8121147495) (lf 137998104625160) (lf 34638576050203)) (node (lf 8634058124478159274122) (lf 3539285) (lf 1103489671851704356) (lf 8634058124478159274122))) (node (node (lf 1695883) (lf 53332690034775) (lf 125351037239348) (lf 91265370996744)) (node (lf 1400875) (lf 16175177957) (lf 963882478497087564) (lf 107758045659184)) (node (lf 1613893) (lf 8523735103) (lf 138001997414408) (lf 1613893)) (node (lf 7449731143) (lf 3408249) (lf 1130525563401519142) (lf 7449731143)))) (node (node (node (lf 1335431) (lf 14698586323) (lf 1053962168901124186) (lf 138004279394352)) (node (lf 85232590957989897410068490) (lf 1603338648727093284) (lf 126450683084854) (lf 1071933684510261260)) (node (lf 129753983303844) (lf 1974385) (lf 981902374564741206) (lf 129753983303844)) (node (lf 98531217821735768159698950) (lf 3227927) (lf 134703328296980) (lf 98531217821735768159698950))) (node (node (lf 13221798021) (lf 52232641372183) (lf 8456699932) (lf 1130531063107223622)) (node (lf 1351717) (lf 8781695141208057757862) (lf 102262635233338) (lf 891803990382395414)) (node (lf 3691421747) (lf 2023651) (lf 126452293746784) (lf 3691421747)) (node (lf 12101532526851584983048) (lf 3277119) (lf 137999044444186) (lf 12101532526851584983048))) (node (node (lf 1155085) (lf 66526963769417) (lf 94566456492076) (lf 127550328307720)) (node (lf 95668720124038) (lf 15638249700) (lf 119855223881800) (lf 1044925280483475492)) (node (lf 137451504287898) (lf 7986798647) (lf 16844505096) (lf 137451504287898)) (node (lf 14832738507) (lf 3514795) (lf 1103509463061299236) (lf 14832738507))) (node (node (lf 113261375733894) (lf 105785658223678075989245982) (lf 125352379449396) (lf 5906087944)) (node (lf 90068884532267569981440010) (lf 15906676909) (lf 112158642536524) (lf 122052099637296)) (node (lf 55531042086981) (lf 1040497) (lf 138003608223752) (lf 55531042086981)) (node (lf 1827023) (lf 3219847) (lf 1130511270018580522) (lf 1827023))))) (node (node (node (node (lf 286731) (lf 14966972615) (lf 116557292929078) (lf 1130534359763107882)) (node (lf 1812111379) (lf 6913040483) (lf 102262634922038) (lf 1044943972181000200)) (node (lf 8633859947400709554314) (lf 61030076833839) (lf 112158642733132) (lf 1044942872669519940)) (node (lf 125907840311429) (lf 3252619) (lf 1130494775330652172) (lf 125907840311429))) (node (node (lf 1335443) (lf 14698569875) (lf 8053506076) (lf 138003608223806)) (node (lf 981886983751221386) (lf 9003074085041039229092) (lf 128651317035062) (lf 747687700647411732)) (node (lf 3288719403) (lf 132507124990184) (lf 117656200872022) (lf 3288719403)) (node (lf 1035945575865442438) (lf 3457321) (lf 137999849668630) (lf 1035945575865442438))) (node (node (lf 1368199) (lf 135254830145734) (lf 8043618180232095678508) (lf 1130534361910591562)) (node (lf 125905692565667) (lf 66527500755045) (lf 1053944575842664506) (lf 84668301312026)) (node (lf 169328347856932) (lf 1859795) (lf 8456700000) (lf 169328347856932)) (node (lf 99740291233317385855918090) (lf 3342663) (lf 1130525562596212762) (lf 99740291233317385855918090))) (node (node (lf 81000834017453136398098442) (lf 9224371956933029675162) (lf 116553870278708) (lf 84668301131784)) (node (lf 3288653861) (lf 9224444023324234498250) (lf 1035953265466703944) (lf 891803991590617126)) (node (lf 1597507) (lf 2056411) (lf 138000118136840) (lf 1597507)) (node (lf 121509793800333) (lf 3359079) (lf 137999849865254) (lf 121509793800333)))) (node (node (node (lf 1106053) (lf 1687756) (lf 117656804573256) (lf 138001863180336)) (node (lf 10182981046450943836164) (lf 15772459235) (lf 112158239719478) (lf 738667307118788620)) (node (lf 1417261) (lf 132507192090831) (lf 1053958868151566420) (lf 1417261)) (node (lf 1026932878448541828) (lf 3162383) (lf 1130512367516958732) (lf 1026932878448541828))) (node (node (lf 872488965) (lf 134155184283858) (lf 117655797940252) (lf 1130512371275055172)) (node (lf 6375596059) (lf 61029808136231) (lf 102263037689914) (lf 91265370996756)) (node (lf 4228243495) (lf 679987) (lf 1026940570264436826) (lf 4228243495)) (node (lf 57730333745223) (lf 3391797) (lf 16844832790) (lf 57730333745223))) (node (node (lf 106507) (lf 66526426882133) (lf 918828890037256236) (lf 1130531064717836382)) (node (lf 1026915284114751620) (lf 7584161893) (lf 116554675683400) (lf 8560036937906308562980)) (node (lf 34638307581975) (lf 2007269) (lf 126452293894246) (lf 34638307581975)) (node (lf 8634004080183119200394) (lf 3490125) (lf 1130494776941264932) (lf 8634004080183119200394))) (node (node (lf 112161729912970) (lf 14832804045) (lf 116554675683380) (lf 1044925280483049480)) (node (lf 3288637449) (lf 15906726117) (lf 131949449314376) (lf 999890383050309670)) (node (lf 13624713411) (lf 2007277) (lf 16844832776) (lf 13624713411)) (node (lf 6375989323) (lf 3309935) (lf 1130512369261789222) (lf 6375989323)))) (node (node (node (lf 1597573) (lf 6107603027) (lf 116557293224020) (lf 16442392624)) (node (lf 1269787) (lf 1876069) (lf 117655797940278) (lf 891789696731086860)) (node (lf 1351106279510458404) (lf 1080995317913796814) (lf 1053958869493825620) (lf 1351106279510458404)) (node (lf 56630687899719) (lf 3293455) (lf 134701180551188) (lf 56630687899719))) (node (node (lf 4630618117) (lf 1761367) (lf 125352379449372) (lf 1130514570432561222)) (node (lf 11476967587) (lf 128108608413863) (lf 8486484160886587736122) (lf 108857557303316)) (node (lf 16040452267) (lf 2007251) (lf 125352379449440) (lf 16040452267)) (node (lf 48933166948361) (lf 3522869) (lf 138004682096662) (lf 48933166948361))) (node (node (lf 1269899) (lf 53332287332425) (lf 963864886311043116) (lf 91262015406088)) (node (lf 6912663591) (lf 7584161865) (lf 116556688949320) (lf 7305793448880598712356)) (node (lf 1414164371814629418) (lf 8121147447) (lf 16441835528) (lf 1414164371814629418)) (node (lf 1679437) (lf 3440987) (lf 1103490771363348516) (lf 1679437))) (node (node (lf 1433735) (lf 69825498701915) (lf 128649974775860) (lf 107756703318024)) (node (lf 58827831877675) (lf 16175177933) (lf 1035940071327137868) (lf 108857557303344)) (node (lf 46734412161093) (lf 8523604031) (lf 138002265882632) (lf 46734412161093)) (node (lf 7449862223) (lf 3449251) (lf 1130534359494672422) (lf 7449862223)))) (node (node (node (lf 1597575) (lf 14295916739) (lf 9060679776) (lf 138004682096688)) (node (lf 120409073868947) (lf 128108474425509) (lf 128649974775862) (lf 8191102043237306908684)) (node (lf 129753983303820) (lf 62129856913457) (lf 1026938369496318038) (lf 129753983303820)) (node (lf 127008023044291) (lf 3277079) (lf 134705744510996) (lf 127008023044291))) (node (node (lf 73735) (lf 1108007568553951430) (lf 94564442865708) (lf 1130534361642156102)) (node (lf 3557138469) (lf 9076843046387410583718) (lf 102263037886522) (lf 91265370996758)) (node (lf 3959857203) (lf 2023635) (lf 128650914381920) (lf 3959857203)) (node (lf 12101532535098123517960) (lf 3350935) (lf 137999044558874) (lf 12101532535098123517960))) (node (node (lf 42334217805837) (lf 1794139) (lf 1026915281094344748) (lf 107756703105032)) (node (lf 1035923583015338118) (lf 16108036326) (lf 125351037239368) (lf 891803990382477350)) (node (lf 137451504222362) (lf 16577781975) (lf 137999044263944) (lf 137451504222362)) (node (lf 13758980237) (lf 3375461) (lf 1130534359360454692) (lf 13758980237))) (node (node (lf 1140957193) (lf 14967062742) (lf 128651317035060) (lf 891820483057057800)) (node (lf 102816082665643) (lf 15906480301) (lf 1026932873280389196) (lf 127550328864816)) (node (lf 97926681079912863791333380) (lf 1040481) (lf 134705744510984) (lf 97926681079912863791333380)) (node (lf 1958095) (lf 3416479) (lf 1130512369530224682) (lf 1958095))))) (node (node (node (node (lf 286739) (lf 16040714439) (lf 128652189450294) (lf 16442179632)) (node (lf 1812127763) (lf 7181475939) (lf 116553870278710) (lf 111056580591624)) (node (lf 8633913991695816810634) (lf 69826438324303) (lf 963886874932985940) (lf 1044943972181147718)) (node (lf 125908377182341) (lf 3178761) (lf 1130496974353940492) (lf 125908377182341))) (node (node (lf 1597587) (lf 1531272257522515988) (lf 102263037575196) (lf 138004279394366)) (node (lf 15944730714125) (lf 9003074083391570215076) (lf 8456699958) (lf 91262686642196)) (node (lf 4228259887) (lf 974931) (lf 1026940568519573594) (lf 4228259887)) (node (lf 48933166964805) (lf 3195179) (lf 138000118136854) (lf 48933166964805))) (node (node (lf 1630343) (lf 1108007568553951430) (lf 954857684640268332) (lf 134705073340504)) (node (lf 125905692565637) (lf 7047274597) (lf 102263038083130) (lf 7231871364596804927524)) (node (lf 169328347856916) (lf 1859763) (lf 1035953266674679908) (lf 169328347856916)) (node (lf 99740291233317385788735498) (lf 3490121) (lf 1130531060154433562) (lf 99740291233317385788735498))) (node (node (lf 94567463469188) (lf 9224362949183415074970) (lf 6443040820) (lf 882795691481792520)) (node (lf 2617548809) (lf 9224444023324234498218) (lf 1080989262411497544) (lf 8191246172719034187814)) (node (lf 4765294659) (lf 2056379) (lf 16442064904) (lf 4765294659)) (node (lf 8707854107422429315212) (lf 3457383) (lf 1103489671985922086) (lf 8707854107422429315212)))) (node (node (node (lf 1138821) (lf 1966286) (lf 9060483144) (lf 134703462531120)) (node (lf 10256777031044682629126) (lf 15369789635) (lf 112158642372662) (lf 747674506507747340)) (node (lf 26941055131685) (lf 132507192090799) (lf 116556286394452) (lf 26941055131685)) (node (lf 1026937276495052932) (lf 3211535) (lf 1130525561656688652) (lf 1026937276495052932))) (node (node (lf 2483101701) (lf 134154714497220) (lf 119855223881756) (lf 134703328460868)) (node (lf 4228112407) (lf 108203214782563847118798918) (lf 918836586618650682) (lf 107756703318036)) (node (lf 7449468967) (lf 2023669) (lf 1035947769519194202) (lf 7449468967)) (node (lf 48933166964745) (lf 3424565) (lf 138002265882646) (lf 48933166964745))) (node (node (lf 221195) (lf 53332287348809) (lf 954857685445673004) (lf 1130534363252768862)) (node (lf 125355399856260) (lf 8121032805) (lf 1026937269984591944) (lf 882795691481890852)) (node (lf 11437512784544503578662) (lf 2007253) (lf 128651317149802) (lf 11437512784544503578662)) (node (lf 8634058124478226456714) (lf 3391829) (lf 1130496975964553252) (lf 8634058124478226456714))) (node (node (lf 81605370723245044590002182) (lf 121510666338508) (lf 116556286296116) (lf 882796790993436680)) (node (lf 7046832137) (lf 15906726093) (lf 8456699976) (lf 1044926379995103270)) (node (lf 13624729795) (lf 2007261) (lf 138001863180296) (lf 13624729795)) (node (lf 7449731147) (lf 3482023) (lf 1130514568285077542) (lf 7449731147)))) (node (node (node (lf 1138823) (lf 6107619411) (lf 117656804655190) (lf 138003608223792)) (node (lf 50031738724379) (lf 1603338648727339076) (lf 1053962166686400566) (lf 76971719688204)) (node (lf 1351104630041640972) (lf 1080995317913600174) (lf 116556689244244) (lf 1351104630041640972)) (node (lf 98530627489893313900199942) (lf 3178773) (lf 134701314785300) (lf 98530627489893313900199942))) (node (node (lf 11074117765) (lf 52232775720983) (lf 128650914381852) (lf 134703462678598)) (node (lf 12013838499) (lf 131407143297191) (lf 8634058113476532584506) (lf 1044943972181000212)) (node (lf 16040452263) (lf 2007219) (lf 125352782102624) (lf 16040452263)) (node (lf 57729259970569) (lf 3359031) (lf 1130494776270176282) (lf 57729259970569))) (node (node (lf 1400971) (lf 66526963769429) (lf 1026915279752134700) (lf 108856348934152)) (node (lf 88859811120685952352403462) (lf 8121032777) (lf 117654187327560) (lf 8560172045895129923620)) (node (lf 1414162721943142426) (lf 8523800679) (lf 16844488712) (lf 1414162721943142426)) (node (lf 182524098150412) (lf 3277151) (lf 1130514568150859812) (lf 182524098150412))) (node (node (lf 1695879) (lf 69825498701911) (lf 8053850164) (lf 108856349163528)) (node (lf 90067113590792198824411146) (lf 16175177901) (lf 1053954470105055308) (lf 1044943972181000240)) (node (lf 55530505183301) (lf 69826438225983) (lf 16442392584) (lf 55530505183301)) (node (lf 1695947) (lf 3539321) (lf 138000118186026) (lf 1695947)))) (node (node (node (lf 1204363) (lf 14295916691) (lf 9060728928) (lf 138001997414462)) (node (lf 102264984453258) (lf 125909316706469) (lf 8053850166) (lf 8191120057635816423436)) (node (lf 1062944631225090188) (lf 7584210993) (lf 117655798022230) (lf 1062944631225090188)) (node (lf 963883583311200390) (lf 3195163) (lf 138004279394324) (lf 963883583311200390))) (node (node (lf 188423) (lf 122060220809414) (lf 94566053478444) (lf 134703731114058)) (node (lf 6778363941) (lf 9076870068535266164902) (lf 1035930176930496570) (lf 108856349163542)) (node (lf 3959873587) (lf 2056419) (lf 128651317035104) (lf 3959873587)) (node (lf 1663051) (lf 3547567) (lf 1130511268944838682) (lf 1663051))) (node (node (lf 80999653353768227677749252) (lf 52232909840411) (lf 94566456688684) (lf 108856348950536)) (node (lf 126455045701766) (lf 16108036324) (lf 128649974775880) (lf 91265371078694)) (node (lf 1126002723126591642) (lf 16577773782) (lf 134701180551176) (lf 1126002723126591642)) (node (lf 14832738501) (lf 3457381) (lf 1130496976098770982) (lf 14832738501))) (node (node (lf 3288473613) (lf 14967062734) (lf 131949449314356) (lf 107758045659144)) (node (lf 129204361732267) (lf 1957999) (lf 1053954471044661324) (lf 107758045659198)) (node (lf 125907840311491) (lf 991345) (lf 138004279394312) (lf 125907840311491)) (node (lf 13893198023) (lf 3383707) (lf 1130514568553513002) (lf 13893198023))))))
set_option maxRecDepth 524288 in
private def p12071 : Prog := (q (q (ReplayFast.packedGroup 6 0xa400a816502da018424e85b50bf617dc01881ab0102161c037805b071a04741fc838b0782018c0be8113052a0332030c07100b20d941b1802f00f2074c014812306ce0184084806502c71c9c2f44065821a005c19c836306ca01c438b81f5015a0d9c1a080dd06ee1c9c03284bd04e6091c2594065809e00f4037838d07f20e2c1b1805906ca073c0ea809700ca173c2c28589055a0c7a06ec5f501d21872030c0170c0a018403e8586805f01c402c801703ea02b4027803d06ca0d8c0b1802f008a12742da872500de1c2c0fb85fb01ba074a0b1c05906c60d9c03e85870216006c39a402f802e04bc1b1836500e201640fa80ad009e00f41b3806f071a0fe41c5802f00c2042c0148582805b00b4031406186ee005c0fa804f015a04bc01e806f071a0fe41c5833906c60d940388717067e0b0402c83670b6a177c15684c1012e161c0fb802d0b720182017c059009e0d941b183670c0a041c085810d005202d40e885dd03aa077401780630b2101c612f862104be01c42ff83850246005c32281f5015a013c01e815306ee184c040806f072602661f583bb02c501c61c2825f0c2601c41d28098863f01bc1ca83d907da0c7c1844385802e097c32283850bfe04ac0fa80ad009e00f4256806f0102184a256c01704be0e142ff862107260fac1dd84ad0c890e1612f8384895b04ac056874e870b0d8c1b38057074a042c2f780b501ce175a03ac05904060d941b18642802f005c03a813706e7185c18ac0e90be501d60fe801706c60c5c190861701de193200bc635026e048c03c807104be02b400b804f06ca0d8c1b98717039e1c9c0ec81d302ca17a418a832100ea0e1431681b70c750e160d881ab0c650c561b1831505560e142f680e90c210e1601e81f1070a12b22f4c08100fa1622256c03d078606640d585e901d21832255c0e90bbd0dce09b8613013303a42f7407586ce12b413a84aa80bf0d8c1b380570216006c02b807a80030004025401780be005c03a875d0c49005e312836306ce054c3ae86010036005c085405f812e0264027803d06e618d409181350b5e17e43a9860900fa00b4088851500bd18d60fe836506c618d402c864383a6007403d463583fa0d8c18b832104be184c077864286e7097c1b2836306ce054c31a801b002e007403a807702160dca3aec1530c021d6e02b81350e9918d612f81530eb616d402b81350eba18d40fc807a8ebb0d9c02b8363026a042c01483650406074a3adc15304be025c04c804f007a0d941b1819303e207f43ad85ff0b0e01640e7807d005a01ec0ea8061024614523adc1fd067e0ce41b18057074a04d418b831906420af23abc1c30c211d0e393858e8b5f18942c5825f0ead161e300858704be1d0a2d6c5ad0b5e03ee07d81c6856f054c1b18367056d16d63a5825f0c010cc6028836506ce16d425c809b010e0cc22dac5b502a6169c3008377047609ea2dcc1d5039d028e05185b90b91071e17081c68e4b04a439240dd87220fc41e18165005200f40d580dd03311d6611a84c5810e023a1b9c1d30bfd0ade17083730989070e1b182b681f704a40a980090016026c0e180fa8eaf1c9c3104755824a049c2fc475386ca0d8c0f681f10c421c5c30f412f8ea604bc09885e48ea717d409686288ea31c9c2c8473b8e7619023a7c37702a6058a3a3c2e1096d1d1617085f88e871c9c2ff41258252049430442b7856e0c62396c36506c61d1a392c1310c09037615580dc83eb07d4392471b8c1205342d545bd80ae1cb22dac5c902a618121e2c0b502390ef61de83c48b271c6c2e145158e8601ba252c5f702a6182224ec0570749125e1c084e2887309cc29b43a586c60d9c1d24407856a06921d2c0b90266042a198c5b306ee16d2122c3ef0749028e05182450e52164a122c24508ea05841b5833106c60d0421c847d045a022c28a40a386ca0d8c1b384a5092e101c051849d04ea1c342e2424586c60d9c3a2824488eb1ca42de43fd86fa11d21e7c3fd079d170e09e81448b7316e417085c28e2b1c542ae474d83fa01ea104c20904fd1d1e0f881ed0e8d160e0fb81d28227044c2c185868e970d941b185ff0e2e17f22e7c36506c6073c2c681d5005a01821d0c3f10741044e08981110b9d1d261b283630aea1c5c2b947478bde1c5c2f64093807e01bc399809287730ffc1dc458d86ca0d8c02c8717039e07742c64583821e160a3a2c37909851d0e1c683f907151c9e0fb8726870b0e143a0c39100dd1cfe02080430bd91c9e029836506c61c9a39ec6130e2e184239dc7170c711ce61b2870c8e6f016439ac1f700f51cce1cd83f10721014602780510b710e661fc83988e63046c033472f82421cb605a810a8e5700dc033472986ce0d941d1c05501450e761ce83eb07451c9e0ee81ce81a71c3432740cb8196004c069472586ca0d8c0f881ed0c7a1c5c322471d8e3a1c8e1bc87218702116a38fc0150052032238ec45f06fa116238cc71907711c6e1f983ad87fa0eb21dbc3ff076d1c661ff83aa87eb07ec03d43af87ea0eba0afc0b7016a057a38bc05903fe05bc0e9415f86ce057a122c36306ce131211fc245067a08fa38ac57504be15ea385c05902da1c2a389c1f90e23011c0b581a08e1f07e4107470d83f609fa385c1d903ee072a384c1f9033d087e10e821f0055038e05c813301c5) (q (ReplayFast.packedGroup 6 0xd941b38715005e154a016c0010ac9002e00083650ac6156c2c087150af6053400540178a2a018a005c3770931002612f800106ca0d9c0e1856c80030024000847480130d94005802d093a005c091804902260022024c36306ca1c5c02c800106ce014402485c080a30d8c1b2805906ce0124000803d06ca16ec2d180510b9202040f9806f07220fc41e181f7025205940b685bf0356065c11a823b05061712024c0a5004e160a005c049005a1274394800a805b1ca401640498e5207f400083630b7600b409b8319056603bc2e3402d800216ec00080e90b6d005e09287550bed002e00080a2801302bc05885b28003000404080090e72182430e861706ee000400b83650092136a004c001010207f4004860902a6000400b836506ce012425440018002005c1b2836306ce002c01681f500be054c25b84b9060e034a02fc001005a07d40668624805b002c00081e9005a0114084813700ea017c30f81eb0c41017e0f4801704f500b61b2870d00be0c54016405f800200b4074872c805f0444222402d80020d94016837503da1c3430b402d800207c439c8616801700041b2800b03ea00b40f981ef0e1a0d941b1873a805b0d94069400b8002002c016874b03da00bc300402d83e21ce4300400b83d2017a004c05f0bed00060008017009e00f41b28363015a018424e875500de0e3c1fd839f074e0f24032807d001200b4314861f0e2e18840e982e1038e071400581d501f20434088806d0b1500b615b8755015a013c0a9809b000e021404380f7022216342d685a0801301f403280ad009e00f40008061093a1d54037838f07f60f241c683f90716005c1b28363001218a40b4862100b21c9c0fb802d0b15002603e8065015a013c01e800100c212743aa806f07220fc41e1838f07f60f241cf801706ca0d8c1b38153096e12e404d8009010a02542d08373060201c40cd8235050502561b38365002e054c25c81fb00e20ddc2d0407d80ca02b4027803d0002018424e875500de0e441f8839b002e0d941b486050bf201f415b85fd048e0a0c104837701220c94301831d0a610246022840680fb018424e85f900ca02b4027803d00021d54037839307d60f5c1c783fb073e005c04a83650e1a0cc2032c00100c20d8c09b806500fa07f418c82b301de189a03ec137008a005c1b2836702a6102c3a64065826e12741b181fd06320acc077860280c300040558065015a013c01e8061025e01bc1ca83d907da0e4c1f583d707220fc41cd801700fa17d42f68091008e07e40b185f280cb0184000819300ca02640a980aa81330ce419f82c1002e0d941b18367096e12e425a830101b9019600080ab002e018419c833f03260b04056804f007a04bc037839307d60f5c000836500fa17d42ef80650132073c2f9406580f2019203ec0e900010186056800100fa049403040ab81d2179203ec1fd0002017c2554061802e013c01e836506ce01bc1c783fb073e0e9c07485e502a6102c04d800701ee0434088810f0b0a1cac2e64001802e013c01e86090156000430e813100de0e3c1c88393072a0fec1f883eb07b20e7c1d383c907360f5c1f680610c220dd403e849d01f617da03ec1f9008e182430e81310156005c2f1807d0c2e058e0b18377046a1c3c18d830905560692030c6090156013c01e80010c3a04c4037838f07f60f2400b836500c212742fb831f0e1a01c2030c7390559000630480ab06c607f4030849d026e1d5c2fb831700020c840d8861a80c307f430480ab002e013c01e836506ce01842f1806f07220fc41cd805f00fa12940be861686eb0d941b1873c80fb0d94141823500f90ab60c98339067e0b041b286090bc6187430b8377055a14ba000c04f007a0494037838f07f60e7c1c683f9070e03cc00b84a500010c7e30483730c3902b639c80ac84f70d941b3827a856f07ec0fe82b7063e0dd41b9820886eb07e430f437386ca0d9c0a9837709710c7e0fe81f90c790ade0fc85fc84f7054c205807a848f08d401e84c50b4d08261b2836306ce18e4300864f0e2e054c3a3864080e3005c027864f0c0201c4320816982d2071a056c0ab015a18920e9c36506c6015c3a2841a839f0ddc0b1852f032a136a0e1c15302fb0dd425c40018002026a0b1c37704f504ae0378733011d04a61b28363024f01640e94123826e01d2089c20104fd042609b81c2819b0d940f4827e81330d9413f4091807a0d942f682050b4a1d64141407d807a1c6c04885aa80cb015c1b18367021602d407685cc802f1ce400b4061824e04b42f1405f826a017a017c3650411005e00b802f00c20194312807180fa013c055807080fb01f43a140718c9e04ac1b183650e2e18e40f98059007a01bc1c683f90716185c39381f7005a163a032c02f00c2180402c83a506e5018601786410c4a005c017864f00c2127415b860080c30dcc017c01700e200bc04c8061005e005c03880990c5204ac02c81f5015a013c01e836506c601bc1c683f90716182403285ae805b04440164099815a013c0a98163025207d401e806f019a0e4c1bb8098819b07d4094803d00de0e341fc838b0c3a01641b283630ea2019608881f7005b16e4016406180fa16ba017c02f00c212742fc4061805e17940748608805f01c402c801703ea02b4027803d06ca0da41b1802f00f2048c0e781d303aa) (ReplayFast.packedGroup 6 0xb4c16a837b06f2150216ac2d30a860dfc2a242d386fa0e0c1c0855084e30054067426584ae096426f425187e60eb41e78147065a089a124c25104b6132a11dc23b0e32170a11cc0c7020d05a60b4837b06fe120a11bc4bd06f212ea0e9c25504ae13a20e5c1350649062e05c8133021505a6240837908fd04c612a825704921362094c50f06f2144208bc43102030de421940df88ee02a61bc8478814f095412b8468801b0bc400640a387160e3204cc2ed04c902360618116810702cc031407d804a004406740778166037a023c2d505a613a2022c21b025100ce0b5816880330c7c0748082801b040408d4001808a0064000800d035e1af407486c0801b19840d3865d001a028c1c840018032007403e81af03560ddc0008077041a0c6c1b8804503be1b8c37f814d081100761c082be801b01dc023801d001a08fc019818b026209fa03ec07d003208e403b820d072200ce13d8033011901f62bb80450ce6026c03e8077041a0c6c33d8371029a09b420284010116100a00cc01900ee011c05480a70dea06e404c86f6814f02a400c8047008a072c05381b901d21ba20e5c0770133083419d8047013201dc0ef81d28153006402380450412029c0da80e90dc1029e0238045071d020e07386d0803301f411b80470d060064019c25504b2107200cc047014e0064329857101320034034805105fa066200cc0470cbe020c00c86630152072c01940a782620236209825b082900ce01980a7011908de02380a30d0507fe08781b1868a03da051c24f04a6107203ec07d014609c40ff8077041a077c13681b1008e196435a81ab0d6506c618e8375082101f6051807d04e207fc0238045046e0e4c0d8827103fe08dc00081ab06ee0cc20d8c27103fe08dc022839503621bf407486ee872b09c40ff8237008e01141c9c6f5071f03a43724237872206bc0238045046e1afc07486ba835b06b40d9867c80fb011c03e86570aaa19640d6838f0cb50e4620b825b08310e3e03b81d2871b0e3438081b90e050e360da81b70e0d0e2e0d581b1035e1c121c3c14b070b0b9414d4377867618ba1bac253049610521b9c685034e1a0219dc01d001a0d3c1a6818e8147028c15fc41d06f2107a051c0a30cb2096c075c37d0841028e05180eb036206bc35c40eb8146011c02286ab01d61ada15dc2bf06760aea051c0a306e509ee136827a86e7011402386ab01d21ac2051c0a303560cc400e800d069e0d340c7859a866301dc106820f008a0cc435480e90d5d0cc60ef81ce8547086413682a2810f02a4043401980320282051c07706ca09fc051432981860a6a193c2fb06e10c7e36480ed0db90c7618e824904aa103218ec40f0496105a154c0e501ce19e2153c2a705510c6e03b820f05ea083218cc28b05790a5e1b38370850f0a1c14b4317864e0ca415b4315834a0f82184c28705320a9e15383e2860f0bcc1b842e986160c92173c29905cb065c1d842ad80a6015c15642e18276051a15bc227028e0ace0e283d2855b0bdc08e422180b201541108122825700e40354087810e04aa0ffc047047d04ae01f812a822307fc08842a9850a0a620c8c17d07b905be1758370822305bc0884189831200540c842a7838a0512098c269043604c2152c21b01ed0a8e0c180f68507086407c427b843204c2133c183020d099614680e284c70a44015424785220a3c015423b827a055a119c0b5020908c600880c8845f00e4034422d8526038a104c2090dea06d43784209835606bc37941f585fa079a0f8c1f9022107b6146810e83d701e410641e984da04c2047c08f073a01020e9c1cf041d07460fc820c839f0c8c1b841cd83c601a20e5c08f07320e5a0e3c26d06e106660f1837081af05ac0c7404d876e0eaa00bc04d002d012e0008714807b00f4025404380860662020c04101ad023e01f808e838b0efc1da41c387b60f420d2c3db0799068e1ed83c683430fbc1f4419f87de0f9a0cdc3ef0795065e1f783de82fb0ffc1f2409183f202420b4c0470e11059602c81ca80d7014c0354163869a0a920aec0590399056e02c81d082b30d8c17340df808a037a070c04501c1042e02b810a8207015c081410580ae04120a9c36702b504c61a7822c82530d94132412586c60ba2091c36504cd044e1b282628223011c0d0406980a601a2036c05300d9043e1a682a282130d341544107869a0a9a07dc34f046503e61a7822e81ef0d3c11840e386c60b9206ec36702b9036e1b3815881430154050409f80aa027a069c0470345033602381a48163011c0cf40ab80021d22052c04501c5028e000857a813700042bc4099800215ca04ac0010add0216000856280fb00042ab40758002154a038c0010afd01be1d8806787de0ea2032c2f906e1017e01b805180a6019a004c729001100be246802d86f2123a004c06100be00b40a98009093a01440048065002600ba028c00106ca16043868050805f1274017805306d20194059873080cb04dc031c04501b500be000856906ca0da408e870d005d00b6004849d00590026004806180021572004c00900bf00042b6400986ca1c3400440518002159438a83730af5002e00085688013002400540498002160200dc05706d20d8c1b3872f020d00261b183670012015c09a810b00361d32004c0010aea00b41b2870d000200242bd402f8002))) (q (q (ReplayFast.packedGroup 6 0x894167804705ae139a112c3fb059a011a107c20f0a3d03de10f80f684470de41bf850283cb0d941a58225044600aa04ec1e5045d022604e822501110a9e1ce85368513164c1b041c7869e071a12bc25904ae112213cc289056108e60e98120845b03cc14940d788c6109c04584b080ff00ec15080d6802f01fc00b414985660522110c09f0245083e1bc852083db0df429241cf84ee14ca0d8c34f041d038e17580e282df0bdc090416785da07b20a6c2eb045904fe1ad813e81b30bdc06c8120828b0a14158413783060e6a06cc0cb019e0bdc1e240af827a0512049c2c5054d023e17b83e681070e0427d404384ee1512020c1e3039d00f61c0803d06c100fe1b1816e807b0d442954031869a0c9a003c0f502a9001634880310d2219440038691000a1a5415a80770ca203b434640058ca2001434880ed007a1a32002c03f026e1a6c34880d90ca203b434680410d26001434b404180760a84067403f8d22194407680830d1900f603b803183621a3a003c0ef0d310016018816703e6069c1558043077a0e2401e8690800702bc01f814d00061d0404983a1000e0102001c003000a023a10cc37904f106c60748650823f04a418e808b063d014e02981b1023d083e10c835c83af0be4136818307dd06c60078021019d045602e81d680df0f640378114830b0be40c2418785f2043a092c26d030606c413340a785f6061c11c405985220314133403d810200f2000c001069e029c092838104410006200832f069e0db419a80010262090c1208205066615f40da863100b2083c389831306490cce1a780a702620cbc19a8241048608141a6836d05b60ad420484070bce083406b81e1007604842e5840304aa0cca203c34f080e09240748607029a16a2203c335065e0d3c0988243069a0b6c15a840688130cd4197834f0262090c1a682db056a06d4203c5590ac20d3c124814d0ad502fe23d80bf087d101623980bf0879100e06080bd08ad0c560eb831505350cce05e834d069e03042284221899a022c21441d383c208ba092c34f080a134a039c34f014e0d341e880c30a26074c29a405986de0d34199834f06da015c007802300a601640398221024a063c093820c8803100c20082cf05a21016234808b08550c4e189874c880710041a6840304b2095429a4403869a13a42008257069a1372200c34d069e100428982d7099d10061a782cf05a2134a0abc13d01ea055a158c35b05610c361868324829f030409d8308827f035409f814e87cf0d3c1b2826906e105560b0813f02a90a4e14983e686170be4084422d861608b21ffc135021503360fc80cc81f709b407d43fd817a02fc23d43fb89da0b442a443f98cda06bc36c40d184ba0282030c72900c102e601d802b03020342031c0b90266018a0a9c2ed02a50fc617b811a861b04dc07042bf81160b82068c03b01a1038e0fb830d01c5015602a873482b30ad43884153851a0562022c269008903ae1a48152803b007407582be87d70bdc19243e785d60f9a133c2f904cd021e17d83ea809f013c043426584ca134412d850c87df014c02c81e68353028c33f81a90d15092e1478181021d0926124824a87db056c00443eb852203140b143e986160c4c085427784f209dc294411581ea045210ec181043a03da1f3c30b02b101e605a807882db01640b643e583f60a021dac03b021d0ba617982d905d102de1a380b7076908c6012823087bf1bac34380e90df105b60b6802a820707dc0b2407980f2040a1edc37904990926124825b07b505061a4834702810f5e1eb845e861f0a341798099024a02d418741a983521a0a0aec15d02450f6e243848904ae122a1ecc0bd0b850f5e2a780f5098d0c3e092830f02050f4e2248257088d0f46225845904aa114a1e7c1fb04190f3610681fd064909de13b851a8797130c18084be849b0f341e5824c8497092c24943cd89de145c12a85448797096412b84e28793035429c4145870a05120a0c17102810f1e0bd817909910f0e0bb84e284530acc11443c18186030422042b181aa0ac21dfc0c307250eee295837907490ade09d8215056d0ed6087803b0191080609d82b882bb08040ae431b85e60c6a126c51104b61352125c49f04aa122a053c0a708d211dc12a846e814f092c053825b08c9092e233825908d909262488259091104c6125813104920ed206dc14101b5092e1dd824d04950eee283850f04a61332126c24d04b2135a125c4e10496147a1dac509049e134a1d4c35106aa0d4c25143a780aa015c06e41418282050c0154127824e079a183c34d060d0af60b6815c857302f40a24207857a0ae410380b085ab0bdc14b427584ea0b521d2c52906fa14ca13cc27904ea147a1cfc34f05ea09b414b439d84f214721cdc2f305160b64087435d86ba0d2a1ccc3810a6d0e5e277837d09c1098e01d818e830b04240b1818504c50e561a68296863f0e4418f431d81520c72035c03700d50e4e09d814481530e040544391870204021c7c4f906fa14121c6c54b06fa14d21c5c3fd08f90cb61f083e3038a070c19681488707046c1bbc11d06eb00dc034432d865a08a2094c12906fa0e0428b433b83ee083219bc3310a9e0df429e433187020de429f431f88760df4218431d89060df423b431b85160b640b142f1866e036a093c1f7024d0b5613b851885a7) (ReplayFast.packedGroup 6 0xab406f8431010a00c400f808b025201240ae80a701f10126150809d02dd007e35686550d4e06d407686a905421a92008c2ad05f60fac043801b001204b40bd80490062059c00881fd003e073407b401b87d607f4106400d855a003416c831307d5003608082ad069a037c04682c300a200341ba8143041a07440f580c7018a0a8414e801b01c607dc08581410232029c1a5828306bd014600480510233019c1c4408d81be04641a983eb05fe023405d812f0252022c0a583b1038a067c1fb814f0012077c15d816706c2099413c8248829f0bec1e6412f85f6046e0a883cc80cf019c094411986f214ea03bc077014a0fc2087c17705a203041c281b0821b0abc216410984ce066a01bc3b502c500ae1508037005504161c58301090502d61ab83590a4902ae147810680a7014c17a826b01560e5406540ad816a02b2055c26b05ea0e5405540fd884610dc21a814f084902b60e5810481570bd4135829700a600a404ac5950002176203ac555000215da029c2f504d60d941b8830700a60bc407e82a680b7016c18a4061861a1b32024c00903bd00a608d8028806b09ec10640178b3e16741b8400b818a031c0f24009867e0bec005810f03b20022005c36b06ca0d8c1b381d5021a05b40c58109018a0a8408c83ff03ea04bc0df871701561cfc04a8061001601d402481f3006a02b400b410986860cfc19c834105f604240f0812082db0bec08e87270011058600f807b014203f406e4109869a041c1b4834a817f022c084409b84ba09f2014c02907fa1172014c0c1017d009e1c48009002a009c01481bf02da02ac04a81a70135013609d80d5009a080209fc161027d01be05e806e8057031c062802a838f071c112852283af07c405141c7844a075a0c2c171030a069c33a41ad80220be20cbc21f01f1061617786d08307066c0c1830a82f7021c01580c70309057617d8291018a041a053c345014e087a02cc0590a0105160e086a082130cb414d40f3835a1532011c00f0045020e041863681af00a4138402d859e00b4054814f030d00b61988093038e00b2049c0a906f2093406b402d857603cc111810901e6003405d802d0276024c109814507020c2427b414586760532016c0f300590426079837908d503ce15d8379001a02a405d8381030e0e4c1d8819707860a6a06bc31f045e04a2057c2c70289025e134815c811b0bec0844083835618ba033c259045d003615d800d06f202a40cd82b107020cdc0a784a0801b0b4c1bc808d0152019c1f8800d01e6020c04780af018208ec1c08391012e0eea057c3810979020e04180d7018202bc0bd812881af035c25880c102f60e1a046c19b0561019e15d819b04a60ac41bc8721070211e427d84a104020b4c0a783b10a7e019c14980f3011a0174219427585ca0ca2129c19b06f20ac41c08187063a14ec1e0835c84a300641778668848f0de41c0837f04a614820cdc24703360f6a117c08b062e09441b04229811608a415f419b83360bec169822f02dd091e0cd82d307e2018c154422f845e09d20cdc38106f2116c1bf8379070213ec12380a905760b4c1bc8381030e02f410083b1048a066c18f831b063203c406a853a863306d408a42478e460b4c18d82bb01520e04123836107e60eb41008186848f0d4c1aa849a83cb091c0f242ef803219c4072867680cb09ac0324213870213d200ec21300390abe22a805d09e505d60ba83248047008c0c783ee838f0bbc0e342778796131a0c8c285055e064414c4037869200da0bac2770a2605d40bc84fc84ef05dc0bc84f0838f0d8c0e341d7887214b20e7c38f06f2020a0d6c37d0a71010e13b8043039e09cc29241a985e6041a051c1a9014606b40eb42f9804e063a0c6c4a706fa127a01dc03b03190b2e33881a70cdd054e149815305b50aa616582a90cd603a436942cb8dbe0b2c365426d83b60cea10ec21d0ce5082610480e9043b1b8c0d586e483af028c1b94171836a06bc10480ed0da901661bd850480a30be40e34037868e05c200ec12503ae060c13682f9043a049c01b801d00b2014213ac10700af0d1407c405385ee015c029421383060a920aec21b02ba01120d8c0c10725038614581b081b707ac070401f803e036a0ffc21303fd0616096818482ff0ac41c6412d851e05fa001c12d0005095e1e883d304ae096c227422584ea08920a1c2f706ee0fc206dc0270022036c07e807a8113050c04442fd85fa071a15dc2d706fd00ce01982ba85930c44106418786f20e04250417f82fe061a103c28b063205ac10342398306061a084c239021102de1a380b702c50a9e105807a83bf077c1834225854e149a109c2cf05ae0b2208dc3810449033e08d80cf02390526109808b0292089a1c4c39706ff0de424b40cf806e033a1aec13b01250b2616484e481ef0ffc08e401d803a03da0f2c01d03c90d4600e8736848f007412340b9803a02e2189c01d06250cce00e875a81b7007406d4055803a01520a0c01d028105b600e816c830b00740c24327803a0fd203dc01d00f500ae00e802a843f007410f432589a60f1c27442ed81ca1582152c2690549059612e8164859b0bf409042cb81da19ca162c05d062907fe0ff854705a213aa0ffc2cb058e13a20a8c2f9030609b40ff404d809a0542159c2910166058a158c379073108962018404808f)) (q (ReplayFast.packedGroup 6 0xa00dc1950711005609e813b00e9000600082f7079a004c0048001012605fc00a833705860a1c1f081a303120e240a1802b03a204c403182090379005600081eb0012006c16d83510299000600482f7002a007c0b780d70002076c010814d05b6011a010c2f70012007c0b7811d0176004c1c4817f06660fac1618097063a04a40bc80be8003000401e8365024d007e10582f703ba078c01e83650e52000c13f804a802b004c0048039002a074c06c401380260bf41a081e880270084047800905ee050c00f83cd00c600f416d803b02de027403480f900260cf41a283e903a20b0201dc00900a607ac0a685bc8043023c1c4800900860e7c0a1806303a2008406b807d0076028407580f8804305bc04e8020801b00340f6400b801a002a054c00d01bd029e00680c48023003400840a5801a0432051c00d0209025e00680fc812b00340794059801a0162049c00d02e902460068276811b00341eb4089801a1252042c00d09e5020e006846081030034292407f801a151203dc00d094d01d6006848480e700342214071801a1152033c00d0849016e10d800280a7035c081404783ae0e22022c2a5000500fe0898002806b0114001402d81820e24168817705360f840d18295006a0e2416880c102ee00fc36b8295005a0b7c191805b024100fe060838905a20a54016805303a605bc16f403583aa0e240c981f9008e06ec01f8035031100fe36b82b5007e1b3a016c0c107120b440bb829b07c2069414a80cb005a043c21281150885014e1c483f90db5011e38982db0dad00fe07486c6804302141548251030a05c40d380208003000401f404380020b52020c001052d00f6000837080630acc03183830191003600682d2805b029c01882bb012500361c4800d05760c740338390801f09ac001400d814e00b4007800d051a042401e82a10e3e0a941908103013100f6053800d001e0a3408482a101f50036053801d001e029c0cd82a1001a0a0c123400d814e00b40cd800d03d608ca006c0a705e600b400782c305b20ea40cd80bb001a02a411880a101b900360008269052e0032007c0a7005a0bcc05b803d06360e6c09b82bb001e08c405c80b300e203841648032807b029c179824b0712060c0f8803d053e028a01ec0a705e608e41e6402d8012029a011c1770711000e00183a4802f0b441c4400386f200f2000c003071201d40dc832f069e04c419a802d0486005c0fd8001036a166c2cc807f02b201cc04a40038aee00b41a6834f0046081400186150c5e05ac0448710800718540118389036e19240018111056a0392001c0230712011c0db8649008216c411a83210c9602041a6863f05b607bc15582b50be2000c3114041805a0814140402380460f3c016402387120dbc1a6834f06da008c02080530356183c02180ed0ba9010e0d5802d064e183c07480430bd5014e1a7834d06da0dbc011802d0c160c9c07680e90ba6179c021c13300f5010601681fb008e0104029827e808300b40fd827f03b20d3c1a681ad06de0cd4110402d86de0d34197834f066a02d41c480e3008208f4021818903b2044c0164043810606d40d7862a808301041c480b5012e010c052808d01220392046c0b50712025c02181f901620d3404640a5865e0d3c19a80a481630cbc19a82410161039607485f0812f010405a834d069e1c4c0b5808984c6025a020c389016a0d341a78615035e06e4044860f0c3205ac03f85d10072010204bc0ef01da025c15a85da81c70cbc1a78335014a191a067c1af0711031e0da8388816b0cbc1a783350aee02961208130812f025c052855f01d2172a052c0ed05d9025e2b385d101ce178203dc34d06da02cc03d4047808e0d3416f80170c9102262b381b50c1501ce072859680830e241a7804100e5005e1b7836d0002005a03dc0cf0195010e02181b9036a18c2021c62f036e1922016c34d008600b40e34047869a011a024c1790711001e1ec83ab0772001a020c259025100e61318038801b1c7c118809f012d002e06a84608013012400483eb026a0ab4153801b0013002c004801e8017010402480c700f6057416c80a5001a002c15682fb069a0dc4386826d032e09bc10580b507460df4126803d07be022412f86650d8603a436240898d121bec07486ec808301ec00582fb069a05bc0838345067e0dc402080f904dd01ee15081d302dd012617d83f1023a0dd402482fb023a0d34004804080cb061c0c6404985f604741a683cd00120662005c00b06ca0d34032802b879e074411f400b86ca0d340328143055a002c14680e301fe01ea005c365069a01940a1806305f60dc404782ad02620f3402482d902ba0d7c0f580cd04da042c04482a9069a00ac00540ab830202aa054c0a905120e0411b40df89fe113407a84ae818b127c24a824f091500f626d8533007a00b4296403d8a660b5c062803d07e60eb424c80df01760e4c23840df8a660b5c062819b08e210bc11781250a150316299825b0a5502d61d38160814f00b4158408d833a0b6a045c0d50dcd021e13a83be807306240c78039059901361ad804c810b087416581b5035e1b82010c0e50ccd003e010800f019101de1be823680a30a140d880c1058e0b9a018c1250335009e1a980b4803f0d8c1b2802707d900461e4849e801b004416c800d093e03cc06a807709c2) (ReplayFast.packedGroup 5 0x2d3005e00140008003073e002419b814d037e00840038217002a0c72004c001002600140018137005205fc1cf801700d1000e001817f0002004c00b80228007001416c82f30002004c18d800905d202b41cd812b051600dc01882310192081c019800f067a0c4415e8003007a026c0134007800200240064003803e000a002c059000200140088125000e000400c8035001607ac02a4019800200241f240078022001c00280010032015c0d44019800200240028007013600f417980110156034c092812b012a000400480db00321a8c34e80d5014d00660008009014a006400d808a8023001c002801100021c7c1508045003a00941cf832100860262012c01d0002001400380110542011438f830f01f6009200ac001001200f413083d5075e005415c402580a6059403c8152803b000400280110542011438f801d005601ac012402780ba0cdc34f80630d41009619b80010012026c01e805d028a073a008c007000a0004179811a801f0104012801e8017016c01f400785ba001410881510001001616981ff0002004c04a817f050a00a414c83e3038a0f740be80cb05b6001417a82eb066e001c05180af0105001e0008009004e0144025830100360642002c0950002002406680610db2002c00d83930111000608f800505a6000418e82f50022003c02080470766070c1d583b9076e005418f81290e3a02f40038227045605241958173009205fc01d839b066e019c04a830301220c04182806f02ae01ec09c804f0099001e16982490072093411b813f000e017a008c2d3063a04a40008065005a0042002c2d3000201b408f800500bb1c7418f805d039d019e19b83b103420b8c38e808d01ea01da02fc155012a08b419b403b80420a34007810700be079a001c09f000500b601c82b68023045c094821505c20adc11483b1048a05cc0248257007200ec063817f017a03c41cd8010801300240bf8017005a016600082d2805b0024065800902fe09ec0338169005a0162033c27b001205fc00980238e3a073c033831f00460b12034c31d002a0c22033c31d05a6030c017c0010e390066017806680130b4c151806905b2036c004828305421c7403280950586035418e80bd04020ec412280f10d96033c0e8801880d30bcc15183cc804b0094068815e80c70704054405180a201ea029c20302c900be039805d005d012e044808500e2008c0434047802a051a01fc01f007d0036006820e808707dc0b2403d843201fc1398080807706cc1c4403984aa0e22015c25d02b5000e091800280430724001401f84d2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12071 : (runProg 5 (evenMask 217) (s12071,get4 s12071 0) p12071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h92 h96 h100 h104 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u12 := (R u76 Z546 76)
  have u75 := (R u92 (R u80 (R u76 Z578 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z584 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z589 76) 80) 92)
  have u108 := (R u92 (R u80 (R u76 Z591 76) 80) 92)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u92 (R u80 Z1638 80) 92) 96)
  have u94 := (R u96 (R u92 (R u80 Z1644 80) 92) 96)
  have u88 := (R u96 (R u92 (R u80 Z1649 80) 92) 96)
  have u128 := (R u96 (R u92 (R u80 Z1651 80) 92) 96)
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
  have good : Claims4 f s12071 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z2018 71),(R (R Z4062 u78 78) u91 91),Z6484⟩,⟨(R u7 Z340 7),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R Z5416 u90 90) u127 127),(R Z6861 u68 68)⟩,⟨Z1058,Z2836,(R Z5750 u124 124),(R Z7799 u108 108)⟩,⟨Z1746,(R u64 (R u62 Z3276 62) 64),(R Z6028 u68 68),Z1746⟩⟩,⟨⟨(R u65 Z29 65),(R u121 Z2121 121),(R (R Z4730 u124 124) u127 127),(R Z6580 u95 95)⟩,⟨(R (R Z647 u78 78) u79 79),Z2602,(R (R (R Z5493 u91 91) u112 112) u127 127),Z7024⟩,⟨(R (R Z1128 u88 88) u94 94),(R u104 Z2910 104),(R (R Z5801 u112 112) u127 127),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z1814 u100 100),Z3501,(R Z6168 u74 74),(R Z1814 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2238 u75 75) u108 108),(R (R Z5207 u90 90) u127 127),Z6664⟩,⟨(R u20 Z879 20),Z2665,(R Z5580 u127 127),(R (R (R Z7244 u75 75) u88 88) u108 108)⟩,⟨(R u121 Z1279 121),(R u121 Z2959 121),(R (R Z5850 u112 112) u124 124),(R u121 Z1279 121)⟩,⟨Z1879,Z3632,Z6268,Z1879⟩⟩,⟨⟨Z269,(R (R Z2316 u46 46) u61 61),(R (R (R Z5325 u90 90) u91 91) u124 124),(R (R (R Z6760 u68 68) u75 75) u108 108)⟩,⟨(R (R Z968 u84 84) u91 91),Z2735,(R (R (R Z5691 u100 100) u112 112) u124 124),Z7605⟩,⟨Z1566,(R (R Z3095 u28 28) u58 58),(R Z5978 u68 68),Z1566⟩,⟨(R u104 Z1963 104),Z3782,(R Z6406 u88 88),(R u104 Z1963 104)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u71 Z2023 71),(R (R Z4362 u91 91) u124 124),(R (R Z6500 u88 88) u95 95)⟩,⟨(R (R Z436 u74 74) u75 75),(R u57 Z2518 57),(R (R (R Z5447 u91 91) u100 100) u112 112),(R (R Z6878 u68 68) u108 108)⟩,⟨Z1074,Z2850,(R Z5759 u124 124),Z1074⟩,⟨(R Z1759 u100 100),Z3359,(R Z6060 u88 88),(R Z1759 u100 100)⟩⟩,⟨⟨(R u65 Z33 65),(R (R Z2161 u46 46) u58 58),(R (R (R Z4995 u78 78) u100 100) u112 112),(R Z6600 u95 95)⟩,⟨(R u7 Z716 7),Z2612,(R Z5524 u100 100),(R Z7099 u74 74)⟩,⟨(R u7 Z1143 7),(R u57 Z2941 57),(R (R Z5821 u112 112) u124 124),(R u7 Z1143 7)⟩,⟨Z1821,Z3531,(R (R Z6190 u75 75) u88 88),Z1821⟩⟩,⟨⟨(R u20 Z160 20),Z2243,(R (R Z5251 u100 100) u112 112),(R Z6694 u108 108)⟩,⟨(R (R Z911 u84 84) u90 90),(R u20 Z2675 20),(R (R Z5661 u100 100) u124 124),Z7494⟩,⟨(R (R Z1313 u30 30) u58 58),(R u121 Z2963 121),(R Z5860 u124 124),(R (R Z1313 u30 30) u58 58)⟩,⟨Z1905,Z3663,Z6292,Z1905⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R u126 Z2380 126),(R (R (R Z5361 u90 90) u100 100) u124 124),(R Z6799 u68 68)⟩,⟨(R u20 Z976 20),Z2770,(R (R Z5696 u100 100) u124 124),Z7616⟩,⟨(R u1 Z1672 1),(R u126 Z3197 126),(R (R Z5988 u68 68) u88 88),(R u1 Z1672 1)⟩,⟨Z1977,Z3806,Z6420,Z1977⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),Z4554,(R Z6508 u88 88)⟩,⟨(R Z518 u12 12),(R u121 Z2542 121),(R (R Z5466 u91 91) u112 112),(R (R Z6890 u74 74) u88 88)⟩,⟨Z1079,Z2857,(R (R Z5773 u112 112) u127 127),Z1079⟩,⟨(R Z1764 u100 100),Z3385,Z6100,(R Z1764 u100 100)⟩⟩,⟨⟨(R u1 Z39 1),(R Z2187 u74 74),(R (R (R Z5040 u78 78) u112 112) u124 124),Z6622⟩,⟨(R u7 Z725 7),Z2635,(R Z5550 u127 127),(R (R Z7121 u74 74) u88 88)⟩,⟨(R u7 Z1149 7),(R u121 Z2950 121),(R Z5836 u127 127),(R u7 Z1149 7)⟩,⟨Z1828,Z3568,(R (R Z6218 u75 75) u108 108),Z1828⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2248,Z5271,(R (R Z6713 u68 68) u74 74)⟩,⟨(R Z915 u90 90),(R u20 Z2682 20),(R Z5668 u100 100),(R Z7515 u88 88)⟩,⟨(R Z1365 u28 28),(R u57 Z3019 57),(R (R Z5872 u124 124) u127 127),(R Z1365 u28 28)⟩,⟨Z1922,Z3713,(R Z6358 u88 88),Z1922⟩⟩,⟨⟨(R u71 Z325 71),Z2401,(R (R Z5396 u90 90) u127 127),(R Z6811 u68 68)⟩,⟨(R (R u20 Z994 20) u28 28),(R u126 Z2807 126),(R Z5715 u124 124),(R Z7705 u88 88)⟩,⟨Z1706,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6002 u68 68),Z1706⟩,⟨(R u7 Z1995 7),Z3854,(R Z6434 u108 108),(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z2112 121),(R Z4614 u124 124),(R Z6526 u88 88)⟩,⟨Z615,(R (R Z2582 u54 54) u58 58),(R (R Z5487 u91 91) u127 127),(R Z6899 u74 74)⟩,⟨Z1108,(R Z2877 u127 127),Z5790,Z1108⟩,⟨Z1788,Z3422,(R (R Z6126 u74 74) u88 88),Z1788⟩⟩,⟨⟨(R u65 Z68 65),Z2198,(R (R Z5053 u78 78) u127 127),Z6644⟩,⟨(R u65 Z849 65),Z2661,(R Z5565 u127 127),(R (R Z7168 u74 74) u108 108)⟩,⟨(R u20 Z1194 20),(R u121 Z2954 121),(R (R Z5845 u112 112) u124 124),(R u20 Z1194 20)⟩,⟨Z1838,Z3589,Z6248,Z1838⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z2256,(R (R Z5296 u112 112) u124 124),(R (R (R Z6744 u68 68) u74 74) u108 108)⟩,⟨Z956,Z2693,(R (R Z5678 u100 100) u124 124),Z7550⟩,⟨(R (R Z1495 u94 94) u95 95),(R u57 Z3032 57),(R (R Z5962 u68 68) u75 75),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u104 Z1951 104),Z3756,(R Z6386 u108 108),(R u104 Z1951 104)⟩⟩,⟨⟨(R u71 Z332 71),Z2413,(R (R (R Z5402 u90 90) u112 112) u127 127),(R (R (R Z6835 u68 68) u88 88) u108 108)⟩,⟨Z1046,(R u126 Z2815 126),(R (R Z5736 u112 112) u124 124),(R (R Z7719 u88 88) u108 108)⟩,⟨Z1726,(R u64 (R u62 Z3265 62) 64),(R (R Z6016 u68 68) u108 108),Z1726⟩,⟨(R u104 (R u71 Z2010 71) 104),Z3866,(R Z6460 u95 95),(R u104 (R u71 Z2010 71) 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u71 Z2019 71),(R (R Z4254 u90 90) u91 91),Z6488⟩,⟨(R u1 Z389 1),(R (R Z2453 u79 79) u127 127),(R (R (R Z5417 u90 90) u124 124) u127 127),(R (R Z6865 u68 68) u108 108)⟩,⟨Z1070,Z2837,(R Z5751 u127 127),Z7801⟩,⟨Z1755,(R u64 (R u62 Z3278 62) 64),Z6048,Z1755⟩⟩,⟨⟨(R u65 Z30 65),(R u121 Z2126 121),(R (R (R Z4950 u78 78) u90 90) u124 124),(R (R Z6586 u95 95) u108 108)⟩,⟨(R (R Z649 u78 78) u79 79),Z2607,(R (R Z5502 u91 91) u127 127),(R Z7031 u108 108)⟩,⟨Z1129,(R u104 Z2916 104),(R Z5806 u127 127),Z1129⟩,⟨(R Z1815 u100 100),Z3503,(R Z6172 u75 75),(R Z1815 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2239 u75 75) u108 108),(R (R Z5220 u91 91) u124 124),Z6668⟩,⟨Z882,Z2666,(R Z5582 u124 124),(R Z7328 u108 108)⟩,⟨(R u121 Z1280 121),(R u121 Z2960 121),(R (R Z5851 u112 112) u127 127),(R u121 Z1280 121)⟩,⟨Z1888,Z3645,Z6272,Z1888⟩⟩,⟨⟨Z270,Z2342,(R (R Z5339 u90 90) u127 127),(R Z6772 u68 68)⟩,⟨(R Z969 u91 91),(R (R Z2741 u54 54) u61 61),(R (R (R Z5692 u100 100) u112 112) u127 127),(R Z7608 u108 108)⟩,⟨(R Z1577 u32 32),(R u126 (R u121 Z3155 121) 126),(R Z5980 u68 68),(R Z1577 u32 32)⟩,⟨(R u104 Z1965 104),Z3783,(R Z6408 u88 88),(R u104 Z1965 104)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u104 Z2059 104),Z4392,(R Z6502 u88 88)⟩,⟨Z459,(R u121 Z2535 121),(R (R (R Z5452 u91 91) u100 100) u124 124),(R (R Z6879 u68 68) u108 108)⟩,⟨Z1075,Z2852,(R Z5767 u127 127),Z1075⟩,⟨(R Z1760 u100 100),Z3372,(R Z6068 u95 95),(R Z1760 u100 100)⟩⟩,⟨⟨(R u65 Z34 65),(R (R Z2162 u46 46) u58 58),(R (R (R Z5000 u78 78) u100 100) u124 124),Z6602⟩,⟨(R u7 Z719 7),Z2613,(R (R Z5525 u100 100) u112 112),(R Z7100 u74 74)⟩,⟨(R u7 Z1145 7),(R u57 Z2945 57),(R (R Z5822 u112 112) u127 127),(R u7 Z1145 7)⟩,⟨Z1822,Z3563,(R (R Z6192 u75 75) u88 88),Z1822⟩⟩,⟨⟨(R Z163 u12 12),Z2244,(R (R Z5256 u100 100) u124 124),(R Z6698 u108 108)⟩,⟨(R (R Z912 u84 84) u90 90),(R u20 Z2676 20),(R Z5663 u100 100),(R Z7497 u108 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2964 121),(R (R Z5862 u124 124) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z1919,Z3675,Z6350,Z1919⟩⟩,⟨⟨(R Z296 u72 72),(R u126 Z2382 126),(R (R Z5372 u90 90) u127 127),(R (R Z6802 u68 68) u108 108)⟩,⟨(R u20 Z980 20),(R u126 Z2800 126),(R (R Z5700 u100 100) u124 124),(R Z7619 u108 108)⟩,⟨(R u65 Z1689 65),(R u126 Z3198 126),(R (R Z5994 u68 68) u95 95),(R u65 Z1689 65)⟩,⟨(R u7 Z1990 7),Z3823,Z6422,(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z2086 57),(R Z4562 u112 112),(R Z6512 u88 88)⟩,⟨Z519,(R u121 Z2544 121),(R (R Z5471 u91 91) u124 124),(R Z6893 u74 74)⟩,⟨Z1088,Z2858,(R Z5777 u124 124),Z1088⟩,⟨Z1765,Z3386,(R Z6108 u74 74),Z1765⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z2188 u74 74) u108 108),(R (R (R Z5041 u78 78) u112 112) u127 127),Z6624⟩,⟨(R u65 Z840 65),Z2646,(R Z5558 u127 127),(R (R Z7148 u74 74) u108 108)⟩,⟨(R u71 Z1167 71),(R u121 Z2951 121),(R (R Z5837 u124 124) u127 127),(R u71 Z1167 71)⟩,⟨Z1832,Z3569,(R Z6224 u75 75),Z1832⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z2250,(R Z5275 u124 124),(R Z6724 u68 68)⟩,⟨(R (R Z916 u84 84) u90 90),(R u20 Z2684 20),(R (R Z5670 u100 100) u124 124),(R (R Z7518 u88 88) u108 108)⟩,⟨Z1461,(R u57 Z3020 57),(R Z5956 u68 68),Z1461⟩,⟨Z1923,Z3715,Z6370,Z1923⟩⟩,⟨⟨(R u71 Z326 71),Z2402,(R (R Z5397 u90 90) u112 112),(R (R Z6814 u68 68) u108 108)⟩,⟨Z1023,(R u126 Z2809 126),(R Z5723 u124 124),(R (R Z7708 u88 88) u108 108)⟩,⟨Z1712,(R u64 Z3220 64),(R Z6004 u68 68),Z1712⟩,⟨(R u7 Z1996 7),Z3859,Z6440,(R u7 Z1996 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z2115 121),Z4636,(R Z6528 u88 88)⟩,⟨Z625,(R (R Z2586 u54 54) u58 58),(R (R Z5489 u91 91) u112 112),(R Z6900 u74 74)⟩,⟨(R (R Z1124 u88 88) u94 94),Z2878,(R Z5794 u124 124),(R (R Z1124 u88 88) u94 94)⟩,⟨Z1791,Z3425,(R Z6138 u74 74),Z1791⟩⟩,⟨⟨(R u65 Z71 65),Z2207,(R (R (R Z5056 u78 78) u124 124) u127 127),Z6648⟩,⟨Z864,Z2662,(R (R Z5570 u112 112) u124 124),(R Z7220 u75 75)⟩,⟨(R u57 Z1239 57),(R u121 Z2955 121),(R (R Z5846 u112 112) u127 127),(R u57 Z1239 57)⟩,⟨(R Z1841 u40 40),Z3610,(R Z6252 u88 88),(R Z1841 u40 40)⟩⟩,⟨⟨Z247,Z2259,(R (R Z5297 u112 112) u127 127),(R (R Z6746 u68 68) u74 74)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R Z5686 u100 100) u127 127),(R Z7562 u108 108)⟩,⟨(R (R Z1496 u94 94) u95 95),(R u57 Z3033 57),(R (R Z5964 u68 68) u75 75),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u104 Z1952 104),Z3763,Z6394,(R u104 Z1952 104)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z2427,(R (R Z5406 u90 90) u124 124),(R (R (R Z6852 u68 68) u95 95) u108 108)⟩,⟨Z1049,(R u126 Z2816 126),(R (R Z5737 u112 112) u127 127),(R (R Z7727 u88 88) u108 108)⟩,⟨Z1729,(R u64 (R u62 Z3266 62) 64),(R Z6020 u68 68),Z1729⟩,⟨(R u104 (R u71 Z2012 71) 104),Z3868,Z6464,(R u104 (R u71 Z2012 71) 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u71 Z2021 71),(R Z4330 u91 91),Z6492⟩,⟨(R u1 Z392 1),(R u57 Z2509 57),(R (R Z5429 u91 91) u124 124),(R Z6867 u68 68)⟩,⟨Z1072,Z2838,(R (R Z5752 u124 124) u127 127),(R Z7813 u108 108)⟩,⟨Z1757,Z3322,Z6052,Z1757⟩⟩,⟨⟨(R u65 Z31 65),(R u121 Z2128 121),(R (R (R Z4964 u78 78) u91 91) u124 124),(R Z6592 u95 95)⟩,⟨(R Z651 u79 79),Z2608,(R (R Z5505 u91 91) u127 127),(R Z7082 u74 74)⟩,⟨(R u7 Z1132 7),(R (R Z2926 u88 88) u128 128),(R (R Z5816 u124 124) u127 127),(R u7 Z1132 7)⟩,⟨(R Z1816 u100 100),Z3512,(R Z6184 u75 75),(R Z1816 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2240 u75 75) u108 108),Z5227,Z6672⟩,⟨Z897,Z2668,(R Z5583 u127 127),(R (R Z7349 u88 88) u108 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2961 121),(R (R (R Z5852 u112 112) u124 124) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z1895,Z3651,Z6284,Z1895⟩⟩,⟨⟨Z271,Z2344,(R (R Z5353 u90 90) u100 100),(R (R Z6775 u68 68) u108 108)⟩,⟨(R u20 Z971 20),Z2766,(R Z5693 u100 100),(R Z7614 u108 108)⟩,⟨Z1659,(R u126 (R u121 Z3156 121) 126),(R Z5984 u68 68),Z1659⟩,⟨Z1968,Z3784,(R Z6416 u95 95),Z1968⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),(R Z4478 u100 100),(R Z6504 u88 88)⟩,⟨(R Z462 u12 12),(R u121 Z2538 121),(R (R Z5462 u91 91) u124 124),(R Z6887 u74 74)⟩,⟨Z1076,Z2854,(R Z5770 u112 112),Z1076⟩,⟨(R Z1761 u100 100),Z3382,Z6076,(R Z1761 u100 100)⟩⟩,⟨⟨(R u1 Z36 1),(R (R Z2185 u74 74) u108 108),(R (R Z5027 u78 78) u124 124),Z6604⟩,⟨(R u7 Z720 7),Z2632,(R (R Z5531 u100 100) u127 127),(R (R Z7103 u74 74) u108 108)⟩,⟨(R u7 Z1146 7),(R u57 Z2947 57),(R Z5827 u127 127),(R u7 Z1146 7)⟩,⟨Z1826,Z3564,(R (R Z6200 u75 75) u95 95),Z1826⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2245,(R Z5266 u124 124),Z6704⟩,⟨(R Z913 u84 84),(R u20 Z2679 20),(R (R Z5665 u100 100) u112 112),Z7499⟩,⟨Z1358,(R u126 (R u121 Z2996 121) 126),(R (R Z5868 u124 124) u127 127),Z1358⟩,⟨Z1920,Z3677,Z6352,Z1920⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R u126 Z2391 126),(R (R Z5375 u90 90) u112 112),(R Z6804 u68 68)⟩,⟨(R u20 Z982 20),(R u126 Z2803 126),(R (R Z5705 u100 100) u124 124),(R Z7627 u108 108)⟩,⟨(R u65 Z1692 65),(R u126 Z3204 126),(R (R Z5996 u68 68) u95 95),(R u65 Z1692 65)⟩,⟨(R u7 Z1992 7),Z3824,Z6424,(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z2089 57),(R Z4582 u124 124),(R (R Z6518 u88 88) u108 108)⟩,⟨Z599,Z2560,(R (R Z5479 u91 91) u124 124),(R Z6894 u74 74)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z2872 u127 127),(R Z5785 u127 127),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1773,Z3388,(R Z6114 u74 74),Z1773⟩⟩,⟨⟨(R u1 Z42 1),Z2189,(R (R Z5045 u78 78) u124 124),Z6632⟩,⟨(R u65 Z843 65),Z2649,Z5561,(R (R Z7154 u74 74) u108 108)⟩,⟨(R u71 Z1171 71),(R u121 Z2952 121),(R (R Z5841 u112 112) u124 124),(R u71 Z1171 71)⟩,⟨Z1833,Z3570,(R Z6232 u75 75),Z1833⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2253,(R Z5283 u124 124),(R (R Z6735 u68 68) u74 74)⟩,⟨(R u20 Z926 20),(R u20 Z2685 20),(R (R Z5671 u100 100) u127 127),Z7539⟩,⟨(R (R Z1469 u30 30) u61 61),(R u57 Z3022 57),(R (R Z5958 u68 68) u74 74),(R (R Z1469 u30 30) u61 61)⟩,⟨Z1924,Z3737,Z6374,Z1924⟩⟩,⟨⟨(R u71 Z328 71),Z2404,(R (R Z5399 u90 90) u112 112),(R (R Z6831 u68 68) u88 88)⟩,⟨Z1032,(R u126 Z2812 126),(R Z5733 u112 112),(R (R Z7714 u88 88) u108 108)⟩,⟨Z1723,(R u64 Z3221 64),(R Z6008 u68 68),Z1723⟩,⟨(R u7 Z1997 7),Z3861,Z6448,(R u7 Z1997 7)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z2117 121),(R (R Z4666 u112 112) u124 124),(R Z6532 u88 88)⟩,⟨Z644,Z2590,(R (R Z5490 u91 91) u112 112),Z6968⟩,⟨(R (R Z1126 u88 88) u94 94),Z2885,(R Z5796 u112 112),(R (R Z1126 u88 88) u94 94)⟩,⟨Z1805,Z3427,(R Z6162 u74 74),Z1805⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2236 u108 108),(R (R Z5201 u90 90) u112 112),Z6652⟩,⟨(R u20 Z875 20),Z2663,(R (R Z5571 u112 112) u127 127),(R (R Z7223 u75 75) u108 108)⟩,⟨(R u57 Z1242 57),(R u121 Z2956 121),(R (R Z5848 u112 112) u124 124),(R u57 Z1242 57)⟩,⟨(R Z1844 u40 40),Z3613,(R Z6260 u95 95),(R Z1844 u40 40)⟩⟩,⟨⟨Z267,Z2295,(R Z5301 u124 124),(R (R Z6756 u68 68) u75 75)⟩,⟨(R Z966 u84 84),(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R Z5687 u100 100) u112 112),(R Z7581 u88 88)⟩,⟨(R (R Z1497 u94 94) u95 95),(R u121 Z3058 121),(R Z5968 u68 68),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u104 Z1954 104),Z3775,Z6400,(R u104 Z1954 104)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R Z5414 u90 90) u127 127),(R Z6856 u68 68)⟩,⟨Z1051,(R u126 Z2818 126),(R Z5741 u124 124),(R (R Z7728 u88 88) u108 108)⟩,⟨Z1735,(R u64 (R u62 Z3267 62) 64),(R Z6022 u68 68),Z1735⟩,⟨(R u104 (R u71 Z2013 71) 104),Z3875,Z6468,(R u104 (R u71 Z2013 71) 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z2022 71),(R Z4356 u91 91),(R (R Z6498 u88 88) u95 95)⟩,⟨(R u1 Z398 1),(R u57 Z2512 57),(R (R Z5444 u91 91) u100 100),(R (R Z6870 u68 68) u108 108)⟩,⟨Z1073,Z2839,(R Z5754 u112 112),(R Z7828 u108 108)⟩,⟨Z1758,Z3351,Z6056,Z1758⟩⟩,⟨⟨(R u65 Z32 65),(R (R Z2159 u46 46) u58 58),(R (R Z4978 u78 78) u127 127),(R Z6596 u95 95)⟩,⟨Z657,Z2611,(R (R (R Z5508 u91 91) u124 124) u127 127),(R (R Z7096 u74 74) u88 88)⟩,⟨(R u7 Z1137 7),(R u57 Z2940 57),(R Z5817 u112 112),(R u7 Z1137 7)⟩,⟨Z1820,Z3519,(R Z6188 u75 75),Z1820⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2241 u75 75),(R Z5248 u100 100),(R Z6690 u108 108)⟩,⟨Z909,(R u20 Z2670 20),(R (R Z5586 u124 124) u127 127),Z7493⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2962 121),(R Z5855 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z1897,Z3658,Z6288,Z1897⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z2346,(R (R (R Z5356 u90 90) u100 100) u112 112),(R Z6798 u68 68)⟩,⟨(R u20 Z973 20),Z2767,(R Z5695 u100 100),Z7615⟩,⟨(R u1 Z1663 1),(R u126 (R u121 Z3157 121) 126),(R (R Z5986 u68 68) u88 88),(R u1 Z1663 1)⟩,⟨Z1975,Z3789,Z6418,Z1975⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),(R (R Z4486 u100 100) u112 112),(R Z6506 u88 88)⟩,⟨(R Z515 u12 12),(R u121 Z2541 121),(R (R Z5463 u91 91) u127 127),(R Z6888 u74 74)⟩,⟨Z1077,Z2855,(R (R Z5772 u112 112) u124 124),Z1077⟩,⟨(R Z1762 u100 100),Z3384,Z6092,(R Z1762 u100 100)⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z2186 u74 74) u108 108),(R (R Z5035 u78 78) u127 127),(R Z6614 u108 108)⟩,⟨(R u7 Z722 7),Z2634,(R Z5540 u124 124),(R (R Z7120 u74 74) u88 88)⟩,⟨(R u7 Z1148 7),(R u121 Z2949 121),(R Z5831 u127 127),(R u7 Z1148 7)⟩,⟨Z1827,Z3566,(R Z6212 u75 75),Z1827⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2247,(R Z5270 u112 112),Z6708⟩,⟨(R (R Z914 u84 84) u90 90),(R u20 Z2681 20),(R Z5666 u100 100),(R Z7514 u88 88)⟩,⟨(R Z1363 u28 28),(R u126 (R u121 Z2997 121) 126),(R (R Z5871 u124 124) u127 127),(R Z1363 u28 28)⟩,⟨Z1921,Z3708,Z6356,Z1921⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z2396 u78 78) u112 112),(R (R Z5380 u90 90) u124 124),(R Z6810 u68 68)⟩,⟨(R u20 Z989 20),(R u126 Z2806 126),(R (R (R Z5707 u100 100) u124 124) u127 127),(R Z7628 u108 108)⟩,⟨(R u65 Z1698 65),(R u126 Z3205 126),(R Z6000 u68 68),(R u65 Z1698 65)⟩,⟨(R u7 Z1993 7),Z3830,Z6428,(R u7 Z1993 7)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u57 Z2095 57),(R Z4594 u112 112),(R Z6524 u88 88)⟩,⟨Z609,(R (R Z2581 u54 54) u58 58),(R Z5484 u91 91),(R (R Z6897 u74 74) u108 108)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z2875 u127 127),(R (R Z5788 u124 124) u127 127),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1787,Z3412,(R Z6118 u74 74),Z1787⟩⟩,⟨⟨(R u65 Z67 65),Z2196,(R (R Z5052 u78 78) u124 124),(R Z6638 u108 108)⟩,⟨(R u65 Z845 65),Z2658,Z5562,(R Z7156 u74 74)⟩,⟨(R u71 Z1174 71),(R u121 Z2953 121),(R (R Z5842 u112 112) u127 127),(R u71 Z1174 71)⟩,⟨Z1834,Z3572,Z6244,Z1834⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z2254,(R Z5292 u112 112),(R (R Z6741 u68 68) u74 74)⟩,⟨Z943,(R u20 Z2686 20),(R (R Z5673 u100 100) u112 112),Z7544⟩,⟨(R (R Z1472 u30 30) u61 61),(R u57 Z3029 57),(R (R Z5960 u68 68) u74 74),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z3754,Z6380,(R (R (R Z1950 u40 40) u46 46) u54 54)⟩⟩,⟨⟨(R u71 Z329 71),Z2407,(R (R (R Z5401 u90 90) u112 112) u124 124),(R (R Z6832 u68 68) u88 88)⟩,⟨Z1044,(R u126 Z2813 126),(R Z5734 u112 112),(R Z7716 u88 88)⟩,⟨Z1724,Z3231,(R (R Z6014 u68 68) u108 108),Z1724⟩,⟨(R u104 (R u71 Z2007 71) 104),Z3864,(R Z6452 u88 88),(R u104 (R u71 Z2007 71) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z2119 121),(R (R Z4670 u112 112) u127 127),(R Z6576 u95 95)⟩,⟨(R (R Z646 u78 78) u79 79),Z2596,(R (R (R Z5492 u91 91) u112 112) u124 124),Z6979⟩,⟨(R Z1127 u94 94),(R u64 Z2887 64),(R (R Z5800 u112 112) u124 124),(R Z1127 u94 94)⟩,⟨(R Z1813 u100 100),Z3443,(R Z6164 u74 74),(R Z1813 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2237 u75 75) u108 108),(R (R Z5206 u90 90) u124 124),(R Z6658 u108 108)⟩,⟨(R u20 Z877 20),Z2664,(R Z5579 u124 124),(R (R Z7241 u75 75) u88 88)⟩,⟨(R u57 Z1248 57),(R u121 Z2958 121),(R (R Z5849 u112 112) u127 127),(R u57 Z1248 57)⟩,⟨Z1871,Z3620,Z6264,Z1871⟩⟩,⟨⟨Z268,Z2310,(R (R Z5312 u124 124) u127 127),(R (R Z6757 u68 68) u75 75)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z2718 u84 84) u100 100) u124 124),(R (R Z5689 u100 100) u112 112),(R (R Z7584 u88 88) u108 108)⟩,⟨(R Z1498 u94 94),(R (R (R Z3069 u91 91) u124 124) u127 127),(R Z5974 u68 68),(R Z1498 u94 94)⟩,⟨(R u104 Z1961 104),Z3780,Z6404,(R u104 Z1961 104)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R Z5415 u90 90) u124 124),(R (R Z6859 u68 68) u108 108)⟩,⟨Z1053,Z2825,(R Z5748 u124 124),(R (R Z7772 u95 95) u108 108)⟩,⟨Z1744,(R u64 (R u62 Z3275 62) 64),(R Z6024 u68 68),Z1744⟩,⟨(R u71 Z2016 71),Z3881,Z6472,(R u71 Z2016 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12071 ok12071)
