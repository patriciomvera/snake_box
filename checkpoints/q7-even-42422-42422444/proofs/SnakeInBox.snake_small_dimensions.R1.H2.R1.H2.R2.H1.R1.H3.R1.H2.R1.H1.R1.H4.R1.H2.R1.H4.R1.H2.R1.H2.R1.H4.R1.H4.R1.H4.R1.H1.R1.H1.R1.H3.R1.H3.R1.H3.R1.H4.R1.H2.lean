import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s37240 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227907) (lf 1071957875780075532) (lf 90117)) (node (lf 12953297041) (lf 963875882433953856) (lf 12953297041) (lf 12953297041)) (node (lf 1548445) (lf 963864884029259820) (lf 1548445) (lf 1548445)) (node (lf 105785658228184424395685918) (lf 1026943867054456908) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 9740205143286557491204) (lf 3457325) (lf 8191237164420267802660) (lf 9740205143286557491204)) (node (lf 12282355879) (lf 1080992560946429963) (lf 12282355879) (lf 12282355879)) (node (lf 15235375299) (lf 1080962874132234292) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 9372026971011221946454) (lf 15504007335) (lf 15504007335))) (node (node (lf 1450129) (lf 3391845) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 9371909843336049639448) (lf 7449485359) (lf 7449485359)) (node (lf 5167947789) (lf 8043744286519220420662) (lf 5167947789) (lf 5167947789)) (node (lf 110621361578709332567834670) (lf 1103496267982045206) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268893333) (lf 1008889888475185176) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 1053928081825824796) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 9371972915721065496640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 7305658325498614562824) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1138823) (lf 3195149) (lf 828759098391920660) (lf 1138823)) (node (lf 2886000675) (lf 9060384844) (lf 2886000675) (lf 2886000675)) (node (lf 11732696719620923834398) (lf 8043744281021662281772) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 8265145767599913156766) (lf 1117021358502264908) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 81000833945388945089052676) (lf 3309887) (lf 7674728331454972461094) (lf 81000833945388945089052676)) (node (lf 1450149) (lf 9371648634557661675544) (lf 1450149) (lf 1450149)) (node (lf 125357547602052) (lf 8634058110177997701172) (lf 125357547602052) (lf 125357547602052)) (node (lf 16711999717) (lf 9150666044325327929434) (lf 16711999717) (lf 16711999717))) (node (node (lf 14161207443) (lf 3244399) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 7895981168451274506268) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 8855464076158700388406) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485231) (lf 1103496269726875696) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269787) (lf 85770967351324) (lf 1269787) (lf 1269787)) (node (lf 11437512780695877238806) (lf 9150566931048665137180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 136347495530568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957162926262) (lf 999900281473581064) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1409392645) (lf 3227927) (lf 6493992586751244533782) (lf 1409392645)) (node (lf 55528894341157) (lf 139646433067019) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 9371981911925203976236) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1080983764853276756) (lf 7181475939) (lf 7181475939))) (node (node (lf 647199) (lf 3293511) (lf 7674728336952530599984) (lf 647199)) (node (lf 129204227498147) (lf 8486313005409049673752) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035941177349128326) (lf 864791189114060854) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245347) (lf 9372026978707803340900) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 9150395794262824747036) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 1144019866924679232) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248952559) (lf 1103503968455868496) (lf 17248952559) (lf 17248952559))) (node (node (lf 1279038238836817932) (lf 981879282806915079) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416639157) (lf 9150666010240467468316) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 1117018059967332424) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 6051198665889813790732) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 828753601236353050) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 1026940571136852058) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595545776) (lf 8633941016587685855284) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1603336999258325028) (lf 1117019159478976596) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695919) (lf 3424597) (lf 936859785516154954) (lf 1695919)) (node (lf 130304007577771) (lf 83568521478168) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416439491) (lf 1008906378532192310) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906726117) (lf 1103492968507588616) (lf 15906726117) (lf 15906726117))) (node (node (lf 84023517438318590189256710) (lf 100064618266635) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 8412580074508629049372) (lf 12282405043) (lf 12282405043)) (node (lf 5839151171) (lf 1080969471202066496) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 7674512142180183867400) (lf 2007251) (lf 2007251))) (node (node (lf 1302679) (lf 100064618512438) (lf 1302679) (lf 1302679)) (node (lf 16711688377) (lf 8486322023603420708908) (lf 16711688377) (lf 16711688377)) (node (lf 794653) (lf 136347495596108) (lf 794653) (lf 794653)) (node (lf 1153061708313116862) (lf 7305586270103599759372) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 828744804740546580) (lf 155659)) (node (lf 15100747921) (lf 5100863495) (lf 15100747921) (lf 15100747921)) (node (lf 12685058221) (lf 1035922479140929580) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862875) (lf 1117015860944044108) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1138699) (lf 3244337) (lf 828755801064947750) (lf 1138699)) (node (lf 8486322024707295297670) (lf 6346382606463792283672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042021443) (lf 981883680853753908) (lf 55531042021443) (lf 55531042021443)) (node (lf 16577781959) (lf 8855446081551400173658) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 8634103130781108699160) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 9371909859828724056118) (lf 6376005711) (lf 6376005711)) (node (lf 110621361574202983892762670) (lf 1103490771363348516) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12416393367) (lf 1116976279532273688) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424759956) (lf 963856087936303132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134471) (lf 9371999937318829768768) (lf 14430134471) (lf 14430134471)) (node (lf 7986798679) (lf 7305676339897124077576) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204363) (lf 3326221) (lf 891813891221798932) (lf 1204363)) (node (lf 12013838499) (lf 119852807847947) (lf 12013838499) (lf 12013838499)) (node (lf 12953575583) (lf 8265123224305089069100) (lf 12953575583) (lf 12953575583)) (node (lf 9371950412022486253726) (lf 1144050653250650188) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 95118293082253) (lf 3440961) (lf 828759099868315690) (lf 95118293082253)) (node (lf 12416589961) (lf 774702703892070424) (lf 12416589961) (lf 12416589961)) (node (lf 56629748359235) (lf 8486511179185817124916) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040039) (lf 8855473106447699329120) (lf 2040039) (lf 2040039))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 35737416605713) (lf 9150359765465805717532) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 9371981917422762115126) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 134704134553680) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671595675) (lf 1026906483658555403) (lf 10671595675) (lf 10671595675)) (node (lf 105015777091735) (lf 8634085118581622439964) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950489) (lf 123151745450056) (lf 16711950489) (lf 16711950489)) (node (lf 25233924214) (lf 7453367386077380771848) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 6494019608349008805910) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 123154631229524) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 21475369008) (lf 9372062976718496792620) (lf 21475369008) (lf 21475369008)) (node (lf 15772459235) (lf 1035951066443415636) (lf 15772459235) (lf 15772459235))) (node (node (lf 1187975) (lf 3162443) (lf 882809992917844030) (lf 1187975)) (node (lf 8633859947400709554314) (lf 7084369463003828371480) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 9150449851752004452406) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307900334251) (lf 9150666053121420951658) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 702645114753925252) (lf 3539321) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 132504104607917) (lf 819740899725983772) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353743) (lf 1008911876090331200) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177905) (lf 6493884492663606050824) (lf 16175177905) (lf 16175177905))) (node (node (lf 10537312397) (lf 1053936877918584843) (lf 10537312397) (lf 10537312397)) (node (lf 106115288719513) (lf 810742495758942252) (lf 106115288719513) (lf 106115288719513)) (node (lf 120410684874907) (lf 1144040757645852744) (lf 120410684874907) (lf 120410684874907)) (node (lf 1720444884026638398) (lf 828743704692031500) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 319495) (lf 3227943) (lf 936849887898239002) (lf 319495)) (node (lf 125906229436549) (lf 1144034160575987723) (lf 125906229436549) (lf 125906229436549)) (node (lf 5570601027) (lf 981883680853655604) (lf 5570601027) (lf 5570601027)) (node (lf 15906676901) (lf 1144042956669141076) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288473613) (lf 3359063) (lf 7674737355146901635140) (lf 3288473613)) (node (lf 103915460010125) (lf 1080947480969445400) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053955576127045770) (lf 1080963973643862070) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906676909) (lf 1103463281961631756) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782161559) (lf 123154362793995) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499315) (lf 9371810766343270563868) (lf 1499315) (lf 1499315)) (node (lf 14430134467) (lf 9371909865326282195008) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 7231799291609604079624) (lf 2023603) (lf 2023603))) (node (node (lf 12819095707) (lf 981884780365135883) (lf 12819095707) (lf 12819095707)) (node (lf 12819259563) (lf 864785691555921964) (lf 12819259563) (lf 12819259563)) (node (lf 12839366270349736509468) (lf 1026938369496236108) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 17249067233) (lf 828753600296828940) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 828752501322055700) (lf 548883)) (node (lf 1008893188419813520) (lf 9060384840) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 35738356211759) (lf 981879282807242796) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862815) (lf 1080989262411497548) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 614411) (lf 3391797) (lf 882806693175001126) (lf 614411)) (node (lf 1368229) (lf 702645109854011416) (lf 1368229) (lf 1368229)) (node (lf 55531042086981) (lf 1053941275965423668) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 8634103167064992415834) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3422740499) (lf 3457383) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 9371981900930087698456) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 8634058111277509328950) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735783) (lf 1103478676869480486) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268876937) (lf 810733698323546123) (lf 10268876937) (lf 10268876937)) (node (lf 1499191) (lf 1035913683047972892) (lf 1499191) (lf 1499191)) (node (lf 14967038103) (lf 5637767240) (lf 14967038103) (lf 14967038103)) (node (lf 16712130775) (lf 7231916385199915925512) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597587) (lf 3260687) (lf 7305793440084505690132) (lf 1597587)) (node (lf 15235080355) (lf 125351037075467) (lf 15235080355) (lf 15235080355)) (node (lf 140200686117023) (lf 8855419034664868462636) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843423) (lf 1035945568885194836) (lf 1843423) (lf 1843423))) (node (node (lf 774698310208405636) (lf 3178821) (lf 7674728333653995716650) (lf 774698310208405636)) (node (lf 828759099600830600) (lf 9371720692151699734552) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98530627489893313900199942) (lf 9371954894725486215220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355549855972) (lf 9371999954911015813216) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681342992) (lf 810733699665920028) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750412361) (lf 9372026953419035902006) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 1103490773510832196) (lf 1974385) (lf 1974385))) (node (node (lf 14698127515) (lf 1080949681804935196) (lf 14698127515) (lf 14698127515)) (node (lf 135802505322647) (lf 8855464061865049227292) (lf 135802505322647) (lf 135802505322647)) (node (lf 16644751512) (lf 131948912214088) (lf 16644751512) (lf 16644751512)) (node (lf 2039993) (lf 7453376393276635529224) (lf 2039993) (lf 2039993)))) (node (node (node (lf 11074084997) (lf 3195163) (lf 891813891356016662) (lf 11074084997)) (node (lf 15369281699) (lf 126450682986507) (lf 15369281699) (lf 15369281699)) (node (lf 12953575609) (lf 8264961099116549947444) (lf 12953575609) (lf 12953575609)) (node (lf 15504007363) (lf 1144037459110920276) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302667) (lf 3293515) (lf 909834889216999492) (lf 1302667)) (node (lf 24741897609229) (lf 8855256894083166552088) (lf 24741897609229) (lf 24741897609229)) (node (lf 1477224663142154308) (lf 1026920777310076982) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131407411765419) (lf 1103463281693196296) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 810733705035423876) (lf 3359103) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 132504104607889) (lf 8855256896282189807644) (lf 132504104607889) (lf 132504104607889)) (node (lf 131955422773392) (lf 1116998268757835840) (lf 131955422773392) (lf 131955422773392)) (node (lf 974947) (lf 7674476113383164837896) (lf 974947) (lf 974947))) (node (node (lf 1302559) (lf 98965375254580) (lf 1302559) (lf 1302559)) (node (lf 136901614297241) (lf 8486313016404165951532) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410617757850) (lf 1144050653250650184) (lf 120410617757850) (lf 120410617757850)) (node (lf 141304358756543) (lf 7453151215494289850380) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1368199) (lf 3162411) (lf 828755800930730020) (lf 1368199)) (node (lf 56628540203047) (lf 1053965465221333003) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 1144013269854912564) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 8265123247394833252438) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5436219409) (lf 3195229) (lf 8191291225207982391364) (lf 5436219409)) (node (lf 8707655931444491223180) (lf 1026904284635758616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 981884780365381686) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 1103472078591655956) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7896026202252887867526) (lf 819738704125280280) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466515) (lf 1116978477548503068) (lf 1466515) (lf 1466515)) (node (lf 981902380672499858) (lf 8634058116775067467840) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1108019663920054450) (lf 7305604282303086018568) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14966841503) (lf 1080963973643681803) (lf 14966841503) (lf 14966841503)) (node (lf 104466222563498) (lf 9371810775139363586092) (lf 104466222563498) (lf 104466222563498)) (node (lf 69825498701911) (lf 1144031961552699468) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249018049) (lf 7674611223571009454092) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 7305658332095684329492) (lf 1138821)) (node (lf 1008911880117485712) (lf 125353386082376) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 69823350956063) (lf 1053936877918912556) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612367) (lf 1080990361923141708) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1663115) (lf 3359031) (lf 999900283486847014) (lf 1663115)) (node (lf 12416508041) (lf 8486204919017992585240) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 8043744285419708792884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 8855473103149164445786) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013707411) (lf 3441003) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 6715389547731715719196) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 8412724203990356328502) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485287) (lf 134702523875376) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12416393365) (lf 85766739034123) (lf 12416393365) (lf 12416393365)) (node (lf 34638307581975) (lf 1144000075715477532) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 125351037075528) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 882806691161735176) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 872488965) (lf 3227925) (lf 8191246162823429537812) (lf 872488965)) (node (lf 1351717) (lf 131948912148491) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 9371954890327439704108) (lf 17114325167) (lf 17114325167)) (node (lf 2105569) (lf 1008926169741606996) (lf 2105569) (lf 2105569))) (node (node (lf 647185) (lf 3162439) (lf 891813893100847152) (lf 647185)) (node (lf 90068884478223274941366282) (lf 810731500911099928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768159698950) (lf 9371981916323250487348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 9371981942711529554020) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 83418980732527781374738436) (lf 3473779) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 8264952078723155656732) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 1035933474257174592) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792661942320) (lf 1103496271203270726) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 8043492070650799079562) (lf 94563100622859) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076626847213796245654) (lf 9150620974244193681436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087627) (lf 1144031961552699464) (lf 6376087627) (lf 6376087627)) (node (lf 2007229) (lf 8191291192222633558024) (lf 2007229) (lf 2007229)))) (node (node (node (lf 13221601413) (lf 3326235) (lf 7305793441184017317910) (lf 13221601413)) (node (lf 11611185285) (lf 131948912214027) (lf 11611185285) (lf 11611185285)) (node (lf 12953559217) (lf 864790090139303988) (lf 12953559217) (lf 12953559217)) (node (lf 8634112179769926238370) (lf 1117018059967332436) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433735) (lf 3244369) (lf 909835988728627270) (lf 1433735)) (node (lf 1351106279510458380) (lf 9371810764144247308312) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99739700883462732043010058) (lf 1144014369366540342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458493610) (lf 1103478674856214536) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650343447) (lf 3473791) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187619) (lf 864776895462899740) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 1008911876090396736) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 828743704423596040) (lf 679987) (lf 679987))) (node (node (lf 4228112407) (lf 981883684142137396) (lf 4228112407) (lf 4228112407)) (node (lf 12416622745) (lf 819749695282135084) (lf 12416622745) (lf 12416622745)) (node (lf 745549) (lf 125351037141068) (lf 745549) (lf 745549)) (node (lf 140203773386943) (lf 6051207673089068548108) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 40133852274697) (lf 3309867) (lf 936849888569327652) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 1053967664244621323) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624729795) (lf 1008905279020564532) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 9150566962934502342742) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14026940557) (lf 3318163) (lf 8191291226307494019142) (lf 14026940557)) (node (lf 1433647) (lf 1116976278525345816) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1053942375477051446) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897071) (lf 1103472078725873686) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13745439023113) (lf 83567984181259) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 981870486714155036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 9371954901322555981888) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 7010501413119470108680) (lf 2023543) (lf 2023543))) (node (node (lf 15101075615) (lf 105558217064459) (lf 15101075615) (lf 15101075615)) (node (lf 104465551409306) (lf 1035922479140896812) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825364418639) (lf 1053962166686400588) (lf 69825364418639) (lf 69825364418639)) (node (lf 9482770504547611443392) (lf 882806691430170636) (lf 9482770504547611443392) (lf 9482770504547611443392)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 7305793435686459179020) (lf 155653)) (node (lf 15100780689) (lf 981890280943468608) (lf 15100780689) (lf 15100780689)) (node (lf 12953559221) (lf 981879282807177260) (lf 12953559221) (lf 12953559221)) (node (lf 105785658223678075989245982) (lf 1035951066443415628) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 9740205143287027277830) (lf 3522861) (lf 7674737337554715590692) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 1144042956669141003) (lf 15503581351) (lf 15503581351)) (node (lf 8338874188302428700867) (lf 1116991671688069172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577847527) (lf 9372062999808240975958) (lf 16577847527) (lf 16577847527))) (node (node (lf 1712273) (lf 3424613) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 8265123213309972791320) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 8265105215404137693238) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 1103478676735262756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715094462613) (lf 1035911486239457304) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973625493) (lf 1080949679992700956) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 8855473088855513284672) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800679) (lf 7674593206973476683784) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1204359) (lf 3244301) (lf 7674638249566820237332) (lf 1204359)) (node (lf 3422871587) (lf 5637767179) (lf 3422871587) (lf 3422871587)) (node (lf 11732696719070564040734) (lf 8265105209906579554348) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9371954918371161194654) (lf 1144042956669141068) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 7674737338654227218470) (lf 81000834017446539126980612)) (node (lf 12416491657) (lf 6641602569237720039448) (lf 12416491657) (lf 12416491657)) (node (lf 125357547602052) (lf 8855419039062914973748) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892581) (lf 9372026973210245202010) (lf 1892581) (lf 1892581))) (node (node (lf 12013756563) (lf 3260783) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 8043555121041219354652) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 9371972910223507357750) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452495) (lf 1103512762401538096) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10404098780955983101962) (lf 85767544340491) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11437512784544503480342) (lf 9371927859933582409756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711950551) (lf 139646433067080) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 1071957875511640072) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 7305649325995941199894) (lf 2483134469)) (node (lf 55528357404677) (lf 119855827861588) (lf 55528357404677) (lf 55528357404677)) (node (lf 175926223028272) (lf 8855491092258906521644) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1117012562409111636) (lf 7181492323) (lf 7181492323))) (node (node (lf 647215) (lf 3342663) (lf 7674737344151785357360) (lf 647215)) (node (lf 15772000427) (lf 8855247886883911794712) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 864791189650931766) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407546245323) (lf 9150639029324633423974) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 99516071190661) (lf 3449251) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879686289) (lf 9371756723147742019612) (lf 11879686289) (lf 11879686289)) (node (lf 101553901283135817486237712) (lf 105558754033728) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194321) (lf 5460866824533992112136) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537361557) (lf 981879285827190828) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974297) (lf 9372026939125384740892) (lf 101717107974297) (lf 101717107974297)) (node (lf 50033349713947) (lf 1144039658134208584) (lf 50033349713947) (lf 50033349713947)) (node (lf 1720444884563640414) (lf 6124985642184786214924) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1105927) (lf 3309861) (lf 7305676349792728727578) (lf 1105927)) (node (lf 99517413499013) (lf 1080983764853276683) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 9371810779537410097204) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 1144040757645852756) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7600842271574581133446) (lf 3473749) (lf 999913478834339920) (lf 7600842271574581133446)) (node (lf 130303739125925) (lf 981868287690899480) (lf 130303739125925) (lf 130303739125925)) (node (lf 129207314800843) (lf 1026920777310109750) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726061) (lf 1103496267042521096) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517546408279781031942) (lf 9060286475) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482931) (lf 8486367050803601473564) (lf 1482931) (lf 1482931)) (node (lf 5839151123) (lf 1116998268757901376) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 8191020976244990836744) (lf 2007219) (lf 2007219))) (node (node (lf 1564831) (lf 100061195714571) (lf 1564831) (lf 1564831)) (node (lf 9150449853405433594008) (lf 9150404810258172526636) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 696397) (lf 139646433132620) (lf 696397) (lf 696397)) (node (lf 1148553160883421374) (lf 6272586616372495335436) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 7674521155976508391444) (lf 286731)) (node (lf 15101075609) (lf 9060319304) (lf 15101075609) (lf 15101075609)) (node (lf 12685058205) (lf 1116987273641558060) (lf 12685058205) (lf 12685058205)) (node (lf 123710025195679) (lf 1144037459110920268) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 106507) (lf 3309873) (lf 828759099599880230) (lf 106507)) (node (lf 11879637157) (lf 6715317487938654404632) (lf 11879637157) (lf 11879637157)) (node (lf 46734412161093) (lf 1008905279020630068) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 9150593986731289870426) (lf 16577781927) (lf 16577781927))) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 9371972893730832941080) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 8265123229802647207990) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 1103496268921569316) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253527) (lf 774704900767711243) (lf 1253527) (lf 1253527)) (node (lf 9002839869819446395028) (lf 981870486714220572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134423) (lf 9150666030031676768320) (lf 14430134423) (lf 14430134423)) (node (lf 7986798647) (lf 7453250292487068925960) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335435) (lf 3162383) (lf 936849887495585812) (lf 1335435)) (node (lf 15235063971) (lf 123151745384459) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 8412697176895033917484) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 981902372551442516) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3473729) (lf 882806693443436586) (lf 95118293049477)) (node (lf 1515697) (lf 774702704428941336) (lf 1515697) (lf 1515697)) (node (lf 56630687899719) (lf 8634085131775761973300) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974501) (lf 9371981940512506298464) (lf 1974501) (lf 1974501))) (node (node (lf 29139004465171) (lf 3375473) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446957) (lf 9371720694350722990108) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 9150639002936354357302) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762365821102) (lf 134705074077790) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 120407194837147) (lf 1035913685531148316) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 8855446047466539712540) (lf 101717107859607) (lf 101717107859607)) (node (lf 16644833494) (lf 125351037141064) (lf 16644833494) (lf 16644833494)) (node (lf 3080313) (lf 7674728314962298044424) (lf 3080313) (lf 3080313)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 7305703369191469744150) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 125353386082388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691421881) (lf 819754093060210740) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 1053965465221333076) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302673) (lf 3195211) (lf 891817192172601406) (lf 1302673)) (node (lf 1417261) (lf 819738700165857304) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 9371810780636921724982) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900137643) (lf 9372026982006338224234) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 810733705035423890) (lf 3187075) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 132503030833297) (lf 8043600157037493141532) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 1026926274868248640) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952529) (lf 828739306377019400) (lf 17248952529) (lf 17248952529))) (node (node (lf 12684861589) (lf 1144008871808172043) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184567) (lf 810742496027377708) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489244874) (lf 1080992560946430024) (lf 122060489244874) (lf 122060489244874)) (node (lf 141304358953199) (lf 7010429357724455305228) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 581639) (lf 3260711) (lf 7305793443383040573466) (lf 581639)) (node (lf 8412526040113556504708) (lf 1026943869403299936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033746499) (lf 1008905279020531764) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 1117024657037197396) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957261) (lf 3408215) (lf 8191246189211708604484) (lf 5435957261)) (node (lf 130303739076749) (lf 1143997876692156440) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173398212746) (lf 1116992771199696950) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1080994218402152620) (lf 1103472078054785036) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118209782145171) (lf 125353386082315) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 85767007830044) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 8265123235300205346880) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 7305586267904576503816) (lf 1859795) (lf 1859795))) (node (node (lf 14966579355) (lf 1008906381149601846) (lf 14966579355) (lf 14966579355)) (node (lf 12819259547) (lf 864785692092792876) (lf 12819259547) (lf 12819259547)) (node (lf 1826911) (lf 1035945568885194828) (lf 1826911) (lf 1826911)) (node (lf 17249067201) (lf 828755799320117260) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 548899) (lf 3178761) (lf 7231862348601457147924) (lf 548899)) (node (lf 1008911880251736216) (lf 5637734411) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 35738356211743) (lf 1008900880974118956) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245099727) (lf 1117018059967332428) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1155211) (lf 3424565) (lf 891813892429758502) (lf 1155211)) (node (lf 12416589991) (lf 702645110390882328) (lf 12416589991) (lf 12416589991)) (node (lf 55530505150469) (lf 1080962874132299828) (lf 55530505150469) (lf 55530505150469)) (node (lf 127008828350631) (lf 8855464095949909688410) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5570224147) (lf 3539303) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 8855491081263790243864) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 8855419040162426601526) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 134702523793446) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416393365) (lf 819740897712504843) (lf 12416393365) (lf 12416393365)) (node (lf 34638307680295) (lf 1053928081825890332) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577650887) (lf 117653516157000) (lf 16577650887) (lf 16577650887)) (node (lf 16712130743) (lf 7305703361494888349704) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597603) (lf 3293455) (lf 7674728321559367811092) (lf 1597603)) (node (lf 12013887651) (lf 126450682920971) (lf 12013887651) (lf 12013887651)) (node (lf 12819292335) (lf 9371927868729675431980) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 1080981565829988436) (lf 15101321425) (lf 15101321425))) (node (node (lf 774704907479523466) (lf 3195205) (lf 7453376411968333201450) (lf 774704907479523466)) (node (lf 1400875) (lf 6715425574329711493144) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 8855464075059188760628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 9372026976508780085344) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 810733699934355484) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434569) (lf 105558217130048) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 1103496271069052996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671579283) (lf 1144000075715018763) (lf 10671579283) (lf 10671579283)) (node (lf 7010591510958326464662) (lf 9371972895929856196636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354475983000) (lf 136347495596104) (lf 136354475983000) (lf 136354475983000)) (node (lf 2105589) (lf 7674737322161552801800) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13221568645) (lf 3244315) (lf 936849887629803542) (lf 13221568645)) (node (lf 125905692565667) (lf 128651921014868) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575601) (lf 8412535051706494795828) (lf 12953575601) (lf 12953575601)) (node (lf 15504007331) (lf 1035953265466703956) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433739) (lf 3342667) (lf 936856486981271620) (lf 1433739)) (node (lf 26941055082509) (lf 864774696976515096) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477224663142154248) (lf 1035927976699035702) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 129207851638955) (lf 1103464381204840456) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 9150404801462079504412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069898670224) (lf 1144019866924712000) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 5534689829625983565832) (lf 974899) (lf 974899))) (node (node (lf 2080595991) (lf 98965106884660) (lf 2080595991) (lf 2080595991)) (node (lf 12953526453) (lf 9150395803058917769260) (lf 12953526453) (lf 12953526453)) (node (lf 999919527894007962) (lf 117653516222540) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204310388959) (lf 7674512144379207122956) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1630343) (lf 3195179) (lf 828759099465662500) (lf 1630343)) (node (lf 10846928735012479320070) (lf 1080987064931844192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713411) (lf 98961684267060) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 8486484176279750525014) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 3211615) (lf 8781587035567761784900) (lf 9731940489)) (node (lf 8707709976289488486540) (lf 1035911484024717336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448843) (lf 1008906378532257846) (lf 5436448843) (lf 5436448843)) (node (lf 62129856929871) (lf 134702523645972) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7896026205551489900678) (lf 864774700399067160) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482805) (lf 1144000075715379228) (lf 1482805) (lf 1482805)) (node (lf 5704933445) (lf 8855419045659984740416) (lf 5704933445) (lf 5704933445)) (node (lf 2040053) (lf 6272631650169745866760) (lf 2040053) (lf 2040053))) (node (node (lf 10671595673) (lf 1116992772206690358) (lf 10671595673) (lf 10671595673)) (node (lf 104466222563482) (lf 94563100852268) (lf 104466222563482) (lf 104466222563482)) (node (lf 53332690001951) (lf 1008926169741606988) (lf 53332690001951) (lf 53332690001951)) (node (lf 17248952545) (lf 828759097855049740) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 7674593213570546450452) (lf 1204357)) (node (lf 1335331) (lf 128649974579207) (lf 1335331) (lf 1335331)) (node (lf 69823216672815) (lf 1080958476085788716) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612319) (lf 1117019159478976588) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1155085) (lf 3424567) (lf 1071957877524906022) (lf 1155085)) (node (lf 1515687) (lf 8633778871607937433624) (lf 1515687) (lf 1515687)) (node (lf 15302435010) (lf 8265123228703135580212) (lf 15302435010) (lf 15302435010)) (node (lf 135805189808295) (lf 9371981937213971415130) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161191059) (lf 3457387) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 774704902646890524) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 8634085132875273601078) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994831) (lf 1103489672657010736) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1253513) (lf 85767007469575) (lf 1253513) (lf 1253513)) (node (lf 65424633159703) (lf 8043744272225569259548) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 126450682921032) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 891813890416492552) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 7674755343157132083220) (lf 1409359877)) (node (lf 29140078338083) (lf 136348502523980) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325151) (lf 8634103141776224976940) (lf 17114325151) (lf 17114325151)) (node (lf 17248821457) (lf 1026940568519524436) (lf 17248821457) (lf 17248821457))) (node (node (lf 385035) (lf 3211591) (lf 936849889374634032) (lf 385035)) (node (lf 10994736874783047434250) (lf 810731501447970840) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 127008023044291) (lf 8855491096656953032756) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545428901930) (lf 8855491123045232099428) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460911) (lf 8412526031313100505116) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192777) (lf 1053947873035092032) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792661942320) (lf 1103503967784779846) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1286173) (lf 94563637493767) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 9371981903129110954012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087579) (lf 1117012562409111624) (lf 6376087579) (lf 6376087579)) (node (lf 1941693) (lf 8781587002582412951560) (lf 1941693) (lf 1941693)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 7674728322658879438870) (lf 11074183301)) (node (lf 15369347237) (lf 136347495596043) (lf 15369347237) (lf 15369347237)) (node (lf 12953526449) (lf 8043645206227906461748) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 1144039658134208596) (lf 1876069) (lf 1876069))) (node (node (lf 1695879) (lf 3293521) (lf 936857586492899398) (lf 1695879)) (node (lf 1351104630041640972) (lf 83567984574488) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291179273090748661770) (lf 100061195894838) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 134702523547656) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 47830836387863) (lf 3506559) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187603) (lf 864776895999770652) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 1026926274868314176) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 7010429355525432049672) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6375596055) (lf 1080962874132037643) (lf 6375596055) (lf 6375596055)) (node (lf 16711622837) (lf 819749695819005996) (lf 16711622837) (lf 16711622837)) (node (lf 745501) (lf 126450682986572) (lf 745501) (lf 745501)) (node (lf 1153061708850118878) (lf 6272568601973985820684) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 9739988966106397196292) (lf 3375405) (lf 7305766427282834440228) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 1080989262411497483) (lf 11745419427) (lf 11745419427)) (node (lf 14161600707) (lf 1026919677798481972) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 9150593984532266614870) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1187977) (lf 3342687) (lf 8781587036667273412678) (lf 1187977)) (node (lf 3288719403) (lf 1143997876692221976) (lf 3288719403) (lf 3288719403)) (node (lf 5436448837) (lf 1080963973643927606) (lf 5436448837) (lf 5436448837)) (node (lf 69826438324327) (lf 134702523662358) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 153933305790484) (lf 83571944095768) (lf 153933305790484) (lf 153933305790484)) (node (lf 169328347742228) (lf 1008892084881031196) (lf 169328347742228) (lf 169328347742228)) (node (lf 1761367) (lf 8486529200181396406336) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 7231862342004387381256) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537345169) (lf 105558753935367) (lf 10537345169) (lf 10537345169)) (node (lf 1581245) (lf 1116987273641525292) (lf 1581245) (lf 1581245)) (node (lf 69825364418591) (lf 1080983764853276748) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162371) (lf 891813890684928012) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 7674737324360576057356) (lf 286725)) (node (lf 15101075613) (lf 1008911878707740736) (lf 15101075613) (lf 15101075613)) (node (lf 12953559213) (lf 1008900880974053420) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195735) (lf 1053965465221333068) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 10268778629) (lf 3178801) (lf 7674755351953225105444) (lf 10268778629)) (node (lf 15503646887) (lf 1117024658043895920) (lf 15503646887) (lf 15503646887)) (node (lf 1613893) (lf 1144013269854945332) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 8486511200076538052698) (lf 16040911047) (lf 16040911047))) (node (node (lf 14027202705) (lf 3457381) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 9371927857734559154200) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 8486466144289054965814) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332567638062) (lf 134702523777060) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268893333) (lf 1053925884748972056) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 1116978477548535836) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248573974) (lf 9150620994035402981440) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8523800663) (lf 6494019600652427411464) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1335431) (lf 3260685) (lf 855785094202769428) (lf 1335431)) (node (lf 11208532131) (lf 9328820300) (lf 11208532131) (lf 11208532131)) (node (lf 12953575607) (lf 8634040091381441675308) (lf 12953575607) (lf 12953575607)) (node (lf 9371954918371161129118) (lf 1117024657037197388) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 81000834017453136196747268) (lf 3375425) (lf 8191246172719034187814) (lf 81000834017453136196747268)) (node (lf 1515685) (lf 6715389545532692463640) (lf 1515685) (lf 1515685)) (node (lf 15302434948) (lf 9150566944242804670516) (lf 15302434948) (lf 15302434948)) (node (lf 16712081639) (lf 9372063002007264231514) (lf 16712081639) (lf 16712081639))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 8486276978811053899804) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714443) (lf 8855473083357955145782) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762366017742) (lf 134703329247300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 85232590831888008332066826) (lf 981870486713761803) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091763) (lf 8412724189696705167388) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101255833) (lf 117653516222536) (lf 15101255833) (lf 15101255833)) (node (lf 25233924214) (lf 7305766411889671651336) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 4630618117) (lf 3293463) (lf 828753600967917590) (lf 4630618117)) (node (lf 55528894275589) (lf 119852807913483) (lf 55528894275589) (lf 55528894275589)) (node (lf 21475369022) (lf 9371999926323713490988) (lf 21475369022) (lf 21475369022)) (node (lf 6913024067) (lf 1144034160575987796) (lf 6913024067) (lf 6913024067))) (node (node (lf 81605370723245044590002182) (lf 3457353) (lf 8191246178216592326704) (lf 81605370723245044590002182)) (node (lf 15772016811) (lf 9150395792063801491480) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575865442438) (lf 8043645207327418089526) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407546245291) (lf 9150666050922397696102) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 99516339626117) (lf 3473785) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686381) (lf 7084369465202851627036) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298487312) (lf 963875879145537600) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507191877809) (lf 6051162634893771505672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537361549) (lf 1008900880973791243) (lf 10537361549) (lf 10537361549)) (node (lf 136901614297269) (lf 9372062967922403770396) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066955) (lf 1053968763756265544) (lf 122610245066955) (lf 122610245066955)) (node (lf 1720444884563640382) (lf 6272559594774731063308) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 73735) (lf 3162407) (lf 882806692369694746) (lf 73735)) (node (lf 125906229502117) (lf 1080983766665396314) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 98961147363380) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 1080992560946430036) (lf 15369789637) (lf 15369789637))) (node (node (lf 1187857) (lf 3490133) (lf 7305793463174249873470) (lf 1187857)) (node (lf 130303739125901) (lf 1026904284635693080) (lf 130303739125901) (lf 130303739125901)) (node (lf 129207314768067) (lf 1035927976699068470) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177957) (lf 1103503963624030216) (lf 16175177957) (lf 16175177957))) (node (node (lf 100615582834835) (lf 9060319243) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 8633941003393546321948) (lf 12148170915) (lf 12148170915)) (node (lf 102157552558725185994768402) (lf 1144019866924777536) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023651) (lf 8781316786604770230280) (lf 2023651) (lf 2023651))) (node (node (lf 1826975) (lf 100064886947894) (lf 1826975) (lf 1826975)) (node (lf 12819341483) (lf 9371765739143089799212) (lf 12819341483) (lf 12819341483)) (node (lf 696349) (lf 981902372551442508) (lf 696349) (lf 696349)) (node (lf 17249067257) (lf 828752500785184780) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 6272631656766815633428) (lf 548875)) (node (lf 15101075601) (lf 5100863499) (lf 15101075601) (lf 15101075601)) (node (lf 12684992669) (lf 1144008871808434220) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862871) (lf 1035953265466703948) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 221195) (lf 3326257) (lf 7305703377987562766374) (lf 221195)) (node (lf 12416508069) (lf 7084252369413516525592) (lf 12416508069) (lf 12416508069)) (node (lf 55530505183301) (lf 1026919677798547508) (lf 55530505183301) (lf 55530505183301)) (node (lf 15503777959) (lf 9371954915616207143002) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570207763) (lf 3408231) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 8634112137980363456536) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 8412697182392592056374) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090831) (lf 1103503965503078436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268893321) (lf 774704907143184412) (lf 10268893321) (lf 10268893321)) (node (lf 9002857884217955877012) (lf 1008892084881096732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038151) (lf 9372026958916594040896) (lf 14967038151) (lf 14967038151)) (node (lf 7986667575) (lf 7674611221371986198536) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 3211535) (lf 1071957876316946452) (lf 1597579)) (node (lf 11476983971) (lf 123154631229516) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117047) (lf 8486484153190006341676) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510338129) (lf 1008923970718318676) (lf 6510338129) (lf 6510338129))) (node (node (lf 6346382602072256233604) (lf 3522881) (lf 891813892698193962) (lf 6346382602072256233604)) (node (lf 1450121) (lf 8043555118842196099096) (lf 1450121) (lf 1450121)) (node (lf 56630687883331) (lf 8855446060660679245876) (lf 56630687883331) (lf 56630687883331)) (node (lf 2040037) (lf 8855491120846208843872) (lf 2040037) (lf 2040037))) (node (node (lf 29139004497941) (lf 3408241) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672337) (lf 6715425576528734748700) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 9371999931821271629878) (lf 1712209) (lf 1712209)) (node (lf 9372026984762097385646) (lf 134706147819630) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10537361555) (lf 1053928081825431563) (lf 10537361555) (lf 10537361555)) (node (lf 105015642841239) (lf 9150593952646429409308) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034138776) (lf 126450682986568) (lf 15034138776) (lf 15034138776)) (node (lf 2040055) (lf 8191237149027105013768) (lf 2040055) (lf 2040055)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 855785094336987158) (lf 9463472261)) (node (lf 11611185315) (lf 125351037141003) (lf 11611185315) (lf 11611185315)) (node (lf 12953575613) (lf 819754093865517108) (lf 12953575613) (lf 12953575613)) (node (lf 15369789603) (lf 1080987063388209236) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433745) (lf 3244363) (lf 936853188446388286) (lf 1433745)) (node (lf 26941055131685) (lf 819738700702728216) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 100060658991158) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 9372063010803357253738) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 810731505810817156) (lf 3219847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953460881) (lf 8412535038512355262492) (lf 12953460881) (lf 12953460881)) (node (lf 131956429430990) (lf 1053947873035124800) (lf 131956429430990) (lf 131956429430990)) (node (lf 16174948529) (lf 7231754255613330292744) (lf 16174948529) (lf 16174948529))) (node (node (lf 12684861581) (lf 98960878764039) (lf 12684861581) (lf 12684861581)) (node (lf 12416639129) (lf 810742496564248620) (lf 12416639129) (lf 12416639129)) (node (lf 122060489244826) (lf 1144042956669141064) (lf 122060489244826) (lf 122060489244826)) (node (lf 141304358887647) (lf 7231790286609372577804) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1122439) (lf 3309863) (lf 7674728324857902694426) (lf 1122439)) (node (lf 1368103) (lf 1026943867054456843) (lf 1368103) (lf 1368103)) (node (lf 5570617411) (lf 1026919677798449204) (lf 5570617411) (lf 5570617411)) (node (lf 9003074083391570215076) (lf 1144046255204073556) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473609) (lf 3424599) (lf 8781541999571487998020) (lf 3288473609)) (node (lf 6936768500368374268044) (lf 963853888913047576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053962173196812426) (lf 1144014369366573110) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 134702523580428) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 702645113813434392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 85767544700956) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 8412697187890150195264) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 7674521149379438624776) (lf 1859763) (lf 1859763))) (node (node (lf 12819095703) (lf 1026920779659116598) (lf 12819095703) (lf 12819095703)) (node (lf 12819194011) (lf 8043645201829859950636) (lf 12819194011) (lf 12819194011)) (node (lf 53332690034775) (lf 1080981565829988428) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018097) (lf 7305676342096147333132) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 7674584206371291693076) (lf 77978150488493595035746308)) (node (lf 1008911880251736208) (lf 9328820296) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 69823350956087) (lf 1026915279752036396) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612375) (lf 1144039658134208588) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1269899) (lf 3473717) (lf 909828290939273254) (lf 1269899)) (node (lf 11879637129) (lf 7895909108658213191704) (lf 11879637129) (lf 11879637129)) (node (lf 55531042021381) (lf 1116991671688134708) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941383) (lf 9150612001129799385178) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10134659219) (lf 3359083) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 9371999915328597213208) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 9150566945342316298294) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 1103489671985922086) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253525) (lf 864776894657298443) (lf 1253525) (lf 1253525)) (node (lf 34638307680279) (lf 1080949679992766492) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430036119) (lf 119852807848008) (lf 14430036119) (lf 14430036119)) (node (lf 17114783975) (lf 7674638242969750470664) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3326223) (lf 8191237155624174780436) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 128649974611979) (lf 15235113123) (lf 15235113123)) (node (lf 12819292319) (lf 8634085127377715462188) (lf 12819292319) (lf 12819292319)) (node (lf 17248821471) (lf 1117010363385823316) (lf 17248821471) (lf 17248821471))) (node (node (lf 774704907278172292) (lf 3227973) (lf 7674737340853250474026) (lf 774704907278172292)) (node (lf 58826892337187) (lf 7084360455804573614104) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217821732469624815622) (lf 9371972909123995729972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 8634112179761805312100) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801122309) (lf 3359091) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124835161333678096) (lf 810733700471226396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750395977) (lf 105558754000960) (lf 53331750395977) (lf 53331750395977)) (node (lf 202317723713616) (lf 1103503967650562116) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14698143899) (lf 810742494416699403) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651925158) (lf 8634112140179386712092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644833432) (lf 139646433132616) (lf 16644833432) (lf 16644833432)) (node (lf 2105581) (lf 8191246156226359771144) (lf 2105581) (lf 2105581)))) (node (node (node (lf 10000375941) (lf 3277083) (lf 1071957876451164182) (lf 10000375941)) (node (lf 125906229436579) (lf 128649974677515) (lf 125906229436579) (lf 125906229436579)) (node (lf 17248559295) (lf 864790089333997620) (lf 17248559295) (lf 17248559295)) (node (lf 15772442819) (lf 1053967664244621396) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695883) (lf 3178833) (lf 999906881764573252) (lf 1695883)) (node (lf 11068262641749675245580) (lf 8043645190834743672856) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1663051) (lf 1053942375476953142) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 1103472077786349576) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 30238247673875) (lf 3408255) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466419) (lf 9371765730346996776988) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670224) (lf 963875879145603136) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 811091) (lf 6124985639985762959368) (lf 811091) (lf 811091))) (node (node (lf 4228112411) (lf 98961684070411) (lf 4228112411) (lf 4228112411)) (node (lf 106115288703129) (lf 9371756731943835041836) (lf 106115288703129) (lf 106115288703129)) (node (lf 794715) (lf 119852807913548) (lf 794715) (lf 794715)) (node (lf 140204310388927) (lf 8191020978444014092300) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1122313) (lf 3244331) (lf 882806693040783396) (lf 1122313)) (node (lf 10847144907794593103878) (lf 1117015861950873696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584323) (lf 963869282075770932) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 8634058128869695373398) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187981) (lf 3244383) (lf 7674755370644922777670) (lf 1187981)) (node (lf 8707709974640019669132) (lf 1053925882802634776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 1026920777310175286) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574823) (lf 1103489670777962516) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7896026205551422750854) (lf 83571943997464) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 169328347856932) (lf 85767544733724) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704933397) (lf 9150566950839874437184) (lf 5704933397) (lf 5704933397)) (node (lf 2007269) (lf 6493992579054663139336) (lf 2007269) (lf 2007269))) (node (node (lf 15100797085) (lf 105557948628999) (lf 15100797085) (lf 15100797085)) (node (lf 104466222497946) (lf 94563637723180) (lf 104466222497946) (lf 104466222497946)) (node (lf 69825498701855) (lf 1026940568519524428) (lf 69825498701855) (lf 69825498701855)) (node (lf 17248952513) (lf 7674638245168773726220) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 6494019607249497178132) (lf 1335429)) (node (lf 2617548835) (lf 139647037456456) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672799) (lf 1116987273641623596) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699579599) (lf 1144040757645852748) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 42334217805837) (lf 3244351) (lf 7305766428382346068006) (lf 42334217805837)) (node (lf 1368201) (lf 8855139800492854706200) (lf 1368201) (lf 1368201)) (node (lf 13222035588) (lf 8412697181293080428596) (lf 13222035588) (lf 13222035588)) (node (lf 9076870067985174806694) (lf 8855491117547673960538) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3539307) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 774704902915325980) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 9150593966940080570422) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994799) (lf 1103490772168654896) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1515673) (lf 85767007469579) (lf 1515673) (lf 1515673)) (node (lf 11437260579116744491030) (lf 8265123215508996046876) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068439) (lf 128649974612040) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781943) (lf 909828288926007304) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3162391) (lf 7305604289999667413014) (lf 2483101701)) (node (lf 55528357404707) (lf 136347495530507) (lf 55528357404707) (lf 55528357404707)) (node (lf 140200551833775) (lf 9371972904725949218860) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 1035947767908483156) (lf 1859683) (lf 1859683))) (node (node (lf 385031) (lf 3227975) (lf 7305766433879904206896) (lf 385031)) (node (lf 11745468587) (lf 7896017195049270280216) (lf 11745468587) (lf 11745468587)) (node (lf 127008023109831) (lf 9372026952319524274228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630361895557480490) (lf 9150639028225121796196) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686383) (lf 8486313007608072929308) (lf 16174686383) (lf 16174686383)) (node (lf 53331750363153) (lf 1080969471201968192) (lf 53331750363153) (lf 53331750363153)) (node (lf 202317723467824) (lf 1103496271471706186) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 15944730714125) (lf 94563637493771) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 9150638988642703196188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107586635) (lf 1144034160575987784) (lf 6107586635) (lf 6107586635)) (node (lf 140753864851644) (lf 5534689831825006821388) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 7674737329858134196246) (lf 13221666949)) (node (lf 12148056197) (lf 139646433132555) (lf 12148056197) (lf 12148056197)) (node (lf 17248559289) (lf 8412580087702768582708) (lf 17248559289) (lf 17248559289)) (node (lf 195719848542276) (lf 1053968763756265556) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1433759) (lf 3342673) (lf 999907981276201030) (lf 1433759)) (node (lf 97318390292645) (lf 83568521445400) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385855918090) (lf 963870381587398710) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071985919098699946) (lf 1103489669972656136) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 47832447000599) (lf 3539327) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 8043645193033766928412) (lf 3691405347) (lf 3691405347)) (node (lf 6107603027) (lf 1035933474257272896) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 7231790284410349322248) (lf 2023669) (lf 2023669))) (node (node (lf 6375858207) (lf 1144013269854748683) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280857) (lf 8043600165833586163756) (lf 136901614280857) (lf 136901614280857)) (node (lf 794709) (lf 128649974677580) (lf 794709) (lf 794709)) (node (lf 1153061708850118846) (lf 6493929530858903093260) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 79791760533807327459983364) (lf 3391789) (lf 7305793448880598712356) (lf 79791760533807327459983364)) (node (lf 12282290339) (lf 1144039658134208523) (lf 12282290339) (lf 12282290339)) (node (lf 15235342531) (lf 1035926877187440692) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 9371981935014948159574) (lf 16040911075) (lf 16040911075))) (node (node (lf 11879456905) (lf 3514795) (lf 8191291228506517274698) (lf 11879456905)) (node (lf 3288719399) (lf 8043744270026546003992) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 1116992771199762486) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 1103489670912180246) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 153933305790472) (lf 83568521052171) (lf 153933305790472) (lf 153933305790472)) (node (lf 101716973740181) (lf 1026906483658948636) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 8634103152771341254720) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 828753600028393480) (lf 8121147495) (lf 8121147495))) (node (node (lf 12953297049) (lf 105558753935371) (lf 12953297049) (lf 12953297049)) (node (lf 1548469) (lf 1144008871808401452) (lf 1548469) (lf 1548469)) (node (lf 105784551419033653416149022) (lf 1117012562409111628) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3187075) (lf 909828289194442764) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 7674755338759085572108) (lf 548869)) (node (lf 12953264273) (lf 1035933474257108999) (lf 12953264273) (lf 12953264273)) (node (lf 12953559197) (lf 1026915279751970860) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 1080987063388209228) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 684626317392527492) (lf 3211569) (lf 8191291207615796346916) (lf 684626317392527492)) (node (lf 127005875298467) (lf 1144050653854679160) (lf 127005875298467) (lf 127005875298467)) (node (lf 55530505150531) (lf 963869282075836468) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911015) (lf 8634085152666482901082) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 9371954879332323426328) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 8855401025763917086774) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 1103489671851704356) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268893321) (lf 1080947482513244184) (lf 10268893321) (lf 10268893321)) (node (lf 9002857885867424759972) (lf 1144000075715411996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038163) (lf 9371981922920320254016) (lf 14967038163) (lf 14967038163)) (node (lf 8523800631) (lf 7231889363602151653384) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597575) (lf 3293453) (lf 882806691967041556) (lf 1597575)) (node (lf 11476967587) (lf 119852807847943) (lf 11476967587) (lf 11476967587)) (node (lf 12953575599) (lf 9150548925446248644652) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918370892693662) (lf 1144046255204073548) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 95117487743109) (lf 3408193) (lf 7674755353052736733222) (lf 95117487743109)) (node (lf 1351817) (lf 7084324427007554584600) (lf 1351817) (lf 1351817)) (node (lf 1630279) (lf 9371927873127721943092) (lf 1630279) (lf 1630279)) (node (lf 1974503) (lf 8634112177562782056544) (lf 1974503) (lf 1974503))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 8633850931400998748188) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 9150620988537844842550) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017710) (lf 134703463465030) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10404368998033136959498) (lf 1008892084880637963) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015777091751) (lf 8486511165991677591580) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711868569) (lf 119852807913544) (lf 16711868569) (lf 16711868569)) (node (lf 25233924214) (lf 7305793433487435923464) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 2483200005) (lf 3326231) (lf 7305658333195195957270) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 123154362794068) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926223028272) (lf 9372026947921477763116) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 1026943867054456916) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187979) (lf 3490121) (lf 7674755358550294872112) (lf 1187979)) (node (lf 15771984035) (lf 9371756720948718764056) (lf 15771984035) (lf 15771984035)) (node (lf 8486466157489704943750) (lf 8486367065097252634678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307900334283) (lf 9372063008604333998182) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766673) (lf 819740899189112860) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298454544) (lf 981890277923455040) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177937) (lf 6272523563778688778248) (lf 16175177937) (lf 16175177937))) (node (node (lf 12684861595) (lf 1026915279751708683) (lf 12684861595) (lf 12684861595)) (node (lf 12953526455) (lf 6715425585324827770924) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 1080990361923141704) (lf 122610245001371) (lf 122610245001371)) (node (lf 1720444884563509310) (lf 6493920523659648335884) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 188423) (lf 3211559) (lf 891813891624452122) (lf 188423)) (node (lf 125905692565637) (lf 1117012563415990362) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730115) (lf 98961684234292) (lf 5033730115) (lf 5033730115)) (node (lf 15906676933) (lf 1117021358502264916) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140957193) (lf 3539285) (lf 7453376426261984362564) (lf 1140957193)) (node (lf 130304007577741) (lf 1035911484024651800) (lf 130304007577741) (lf 130304007577741)) (node (lf 981897982089117834) (lf 1053942375476985910) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177901) (lf 1103512759717183496) (lf 16175177901) (lf 16175177901))) (node (node (lf 118207768879251) (lf 117656804573195) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 8855301932278463594524) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 8043744292016778559552) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 828744803935240200) (lf 2023635) (lf 2023635))) (node (node (lf 10671579287) (lf 981884783385329718) (lf 10671579287) (lf 10671579287)) (node (lf 12819341467) (lf 864785691287486508) (lf 12819341467) (lf 12819341467)) (node (lf 630813) (lf 1008923970718318668) (lf 630813) (lf 630813)) (node (lf 17249067249) (lf 8191093036038052151308) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 6493992585651732906004) (lf 286739)) (node (lf 864778000343957648) (lf 9328754760) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1564735) (lf 963864884029325356) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 1053967664244621388) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 352267) (lf 3375413) (lf 855785095410728998) (lf 352267)) (node (lf 11208532105) (lf 702645109585575960) (lf 11208532105) (lf 11208532105)) (node (lf 55531042054213) (lf 1035926877187506228) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 8486529214475047567450) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 8855473066865280729112) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 8486484158687564480566) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090799) (lf 1103512761596231716) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12416393367) (lf 810733703893778460) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424645268) (lf 1026906483659014172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577716439) (lf 9372062987713613070400) (lf 16577716439) (lf 16577716439)) (node (lf 17114800375) (lf 828759097586614280) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335443) (lf 3244303) (lf 7674701299961603538964) (lf 1335443)) (node (lf 12013854883) (lf 125353386082380) (lf 12013854883) (lf 12013854883)) (node (lf 140200686117039) (lf 8634058105779951190060) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321425) (lf 1026938369496236116) (lf 15101321425) (lf 15101321425))) (node (node (lf 702640716170477700) (lf 3547567) (lf 7305793452179133595690) (lf 702640716170477700)) (node (lf 1515657) (lf 8633850929201975492632) (lf 1515657) (lf 1515657)) (node (lf 56630687948871) (lf 9150593965840568942644) (lf 56630687948871) (lf 56630687948871)) (node (lf 2040049) (lf 9150639026026098540640) (lf 2040049) (lf 2040049))) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446929) (lf 7084360458003596869660) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523156041) (lf 9150666024534118629430) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372022478413690945710) (lf 1103496270666399806) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120407060603027) (lf 1080949679992307723) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 8634103132980131954716) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354475983000) (lf 128649974677576) (lf 136354475983000) (lf 136354475983000)) (node (lf 2105593) (lf 8781532959386884407304) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10000343173) (lf 3162395) (lf 882806692101259286) (lf 10000343173)) (node (lf 12148056227) (lf 125353654517844) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389105) (lf 8043600170231632674868) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 1117015860944044116) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695889) (lf 3260747) (lf 891820490707484740) (lf 1695889)) (node (lf 26941055131661) (lf 8043600154838469885976) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 100061195862070) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 9372063014101892137072) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 810733704834072708) (lf 3416479) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16174817457) (lf 8633895967397272535068) (lf 16174817457) (lf 16174817457)) (node (lf 123159329751184) (lf 1080969471202000960) (lf 123159329751184) (lf 123159329751184)) (node (lf 9445818464107209818288) (lf 7305541231908302716936) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 846763051944411276) (lf 98961147199499) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622839) (lf 8043591158634331406380) (lf 16711622839) (lf 16711622839)) (node (lf 122060489179290) (lf 1144046255204073544) (lf 122060489179290) (lf 122060489179290)) (node (lf 141304358887615) (lf 7305577262904345001996) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1237127) (lf 3326247) (lf 828753601907441700) (lf 1237127)) (node (lf 56628540137507) (lf 1035951068658057312) (lf 56628540137507) (lf 56628540137507)) (node (lf 6644359235) (lf 1035926877187407924) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 1144050653250650196) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 3490135) (lf 7674755369545411149892) (lf 5435957257)) (node (lf 8707709976289488486564) (lf 981868287690965016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634058124478159274122) (lf 963870381587464246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 1103496267310956556) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7895918115861830975622) (lf 810731504870522904) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 1026906483658915868) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 8486484164185122619456) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 828747002958528520) (lf 1728691) (lf 1728691))) (node (node (lf 14966579351) (lf 1026920777309929483) (lf 14966579351) (lf 14966579351)) (node (lf 12013887643) (lf 8633941012189639344172) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701915) (lf 1117010363385823308) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249018081) (lf 7453250294686092181516) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 828753600833699860) (lf 1106053)) (node (lf 1008911880251703440) (lf 123154362794056) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 69823350956079) (lf 1035922479140995116) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245099679) (lf 1053968763756265548) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1400971) (lf 3522869) (lf 936849888703545382) (lf 1400971)) (node (lf 1450151) (lf 8412417942723020161048) (lf 1450151) (lf 1450151)) (node (lf 97926090784102505085681668) (lf 1144013269855010868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 9371972930014716657754) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10403094675) (lf 3391851) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 6641602571436743295004) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 9371927874227233570870) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 1103496269055787046) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268876937) (lf 864776899690758172) (lf 10268876937) (lf 10268876937)) (node (lf 30239992635415) (lf 1116978477548601372) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 123151745384520) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783959) (lf 855785093397463048) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1089541) (lf 3195157) (lf 7674737328758622568468) (lf 1089541)) (node (lf 8338730055520019054755) (lf 131950455947340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325175) (lf 9150593961442522431532) (lf 17114325175) (lf 17114325175)) (node (lf 1843409) (lf 1144031961552699476) (lf 1843409) (lf 1843409))) (node (node (lf 253969) (lf 3342661) (lf 882806693846089776) (lf 253969)) (node (lf 10994466657705893576714) (lf 810731500642664472) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 98531217821735768226848774) (lf 8855473082258443518004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 8855473108646722584676) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 8043591149838238384156) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418185) (lf 981890277923422272) (lf 62127843418185) (lf 62127843418185)) (node (lf 202317723713584) (lf 1103512763743715396) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14698111123) (lf 94567060308012) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 8855473069064303984668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1035945568885194824) (lf 1794139) (lf 1794139)) (node (lf 2007277) (lf 8781541966586139164680) (lf 2007277) (lf 2007277)))) (node (node (node (lf 11074117765) (lf 3293467) (lf 7305766419586253045782) (lf 11074117765)) (node (lf 12148121765) (lf 131950455947348) (lf 12148121765) (lf 12148121765)) (node (lf 12953559225) (lf 864790089602433076) (lf 12953559225) (lf 12953559225)) (node (lf 15772442787) (lf 1080989262411497556) (lf 15772442787) (lf 15772442787))) (node (node (lf 1302663) (lf 3211601) (lf 1071964475802632260) (lf 1302663)) (node (lf 1351106279510458404) (lf 8412580072309605793816) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 1116992771199664182) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690218) (lf 1103473177297993736) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 47830433718291) (lf 3441023) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 864776895194464284) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430928) (lf 981890277923520576) (lf 131956429430928) (lf 131956429430928)) (node (lf 811059) (lf 6493920521460625080328) (lf 811059) (lf 811059))) (node (node (lf 6375596059) (lf 981883680853491723) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184565) (lf 819749695013699628) (lf 136902151184565) (lf 136902151184565)) (node (lf 745557) (lf 123151745450060) (lf 745557) (lf 745557)) (node (lf 140204310257855) (lf 8781316788803793485836) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 40133852209157) (lf 3260715) (lf 891813892295540772) (lf 40133852209157)) (node (lf 10847144912193109417990) (lf 1144037459110920203) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15235326147) (lf 981883680853688372) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 8855419057754612645974) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11879456909) (lf 3277151) (lf 8191264204709729747014) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 1080947480969510936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996997) (lf 1035927976699134006) (lf 5167996997) (lf 5167996997)) (node (lf 62129856897103) (lf 1103496267847827476) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1253401) (lf 83571944030232) (lf 1253401) (lf 1253401)) (node (lf 169328347856916) (lf 963856087936237596) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704818709) (lf 9371927879724791709760) (lf 5704818709) (lf 5704818709)) (node (lf 2007221) (lf 828752500516749320) (lf 2007221) (lf 2007221))) (node (node (lf 15100797081) (lf 105557948629003) (lf 15100797081) (lf 15100797081)) (node (lf 103366039781530) (lf 981879282807144492) (lf 103366039781530) (lf 103366039781530)) (node (lf 69825364451415) (lf 1035947767908483148) (lf 69825364451415) (lf 69825364451415)) (node (lf 17248821441) (lf 855785093665898508) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 7305676346494193844244) (lf 1597573)) (node (lf 2885984291) (lf 5637767175) (lf 2885984291) (lf 2885984291)) (node (lf 11732417495893667069982) (lf 1144008871808499756) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9371954918371161194702) (lf 1080992560946430028) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 80999653353768227677749252) (lf 3277119) (lf 7305793449980110340134) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 9150287705672744402968) (lf 12416589989) (lf 12416589989)) (node (lf 125357547602052) (lf 8486484157588052852788) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175128805) (lf 9150639022727563657306) (lf 16175128805) (lf 16175128805))) (node (node (lf 12013723795) (lf 3162479) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 774704903452196892) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 9371954895824997842998) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485263) (lf 1103492971191943216) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12416393353) (lf 85767544340487) (lf 12416393353) (lf 12416393353)) (node (lf 11437512784544503578646) (lf 8855419025868775440412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 131948912148552) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 936849886690279432) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630585349) (lf 3211543) (lf 6272631657866327261206) (lf 4630585349)) (node (lf 55528894275619) (lf 139646433067015) (lf 55528894275619) (lf 55528894275619)) (node (lf 9371810785588483047582) (lf 9150620983040286703660) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913040483) (lf 1053962166686400596) (lf 6913040483) (lf 6913040483))) (node (node (lf 385055) (lf 3260743) (lf 7305793455477668479024) (lf 385055)) (node (lf 11611234467) (lf 8412526029114077249560) (lf 11611234467) (lf 11611234467)) (node (lf 963883583311200390) (lf 864791188845625398) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13355938164155175485482) (lf 9371999957110039068772) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 86321931657349) (lf 3408249) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607919) (lf 8855247889082935050268) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843385361) (lf 1116998268757803072) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194349) (lf 1103503968053215306) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946329101) (lf 963864887317676076) (lf 1946329101) (lf 1946329101)) (node (lf 106115288719541) (lf 9371999917527620468764) (lf 106115288719541) (lf 106115288719541)) (node (lf 6107521051) (lf 1144037459110920264) (lf 6107521051) (lf 6107521051)) (node (lf 2089087) (lf 5682263784414951669772) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 8191246163922941165590) (lf 13221798021)) (node (lf 15369412773) (lf 1080981567373705302) (lf 15369412773) (lf 15369412773)) (node (lf 17248559281) (lf 8486367063997741006900) (lf 17248559281) (lf 17248559281)) (node (lf 195719848542244) (lf 1080990361923141716) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1695903) (lf 3277139) (lf 1071965575314260038) (lf 1695903)) (node (lf 97318390292621) (lf 1026904284635660312) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 981884780365316150) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 1103490769484300296) (lf 16175177963) (lf 16175177963))) (node (node (lf 84022336846697872777953286) (lf 83571943604235) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405331) (lf 8265006121918684200988) (lf 3691405331) (lf 3691405331)) (node (lf 6107619411) (lf 1053947873035190336) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 7305577260705321746440) (lf 2007267) (lf 2007267))) (node (node (lf 1302683) (lf 100064618414134) (lf 1302683) (lf 1302683)) (node (lf 12953526425) (lf 8264961094718503436332) (lf 12953526425) (lf 12953526425)) (node (lf 794701) (lf 131948912214092) (lf 794701) (lf 794701)) (node (lf 1153061708849987774) (lf 828744804203675660) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 9740205138888510980100) (lf 3440941) (lf 7674728330355460833316) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 1117019160485757030) (lf 15503515811) (lf 15503515811)) (node (lf 14161633475) (lf 1053941275965358132) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 9371999949413457674326) (lf 15504007367) (lf 15504007367))) (node (node (lf 14026940553) (lf 3375461) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 8265105198911463276568) (lf 4228259887) (lf 4228259887)) (node (lf 5436448781) (lf 1144014369366638646) (lf 5436448781) (lf 5436448781)) (node (lf 61030076833839) (lf 1103490770423824406) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 153933305774088) (lf 963853892201398296) (lf 153933305774088) (lf 153933305774088)) (node (lf 99517816152213) (lf 1035913683047907356) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672326) (lf 8855464081656258527296) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147479) (lf 7231871349203642138632) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100780697) (lf 105562445086784) (lf 15100780697) (lf 15100780697)) (node (lf 1548461) (lf 94563637755948) (lf 1548461) (lf 1548461)) (node (lf 105785658228184424664121374) (lf 1144034160575987788) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195139) (lf 936849886958714892) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p37240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228c469484f9296213a4adc08b01d20b4c021809e90db00544ad886ca4b702540f59252810f01b4043525980e207841d5816ca3e707840714831a3e60aea13ac06904e9031641880c4a4af041428d80e2a4ab343c2ec8ce4a4a70414928c51d01c5493e8ee80a286770cec071483b924a20ea926c4cd24971ccc2a15249811e47b2923c8b9102549162478e44a4871a9c2a8524190a222ea91fc1bb041d48f61e683b4a4771cc42a852398cee48de49b890ca46b11ac90d51bfa37e03128ccc303233148be45d88cb929a232a415c065018a20ac4a5881300fe00148cd434b8696038a8e0c7c10c0522f606291c102c120be062882b105e252c49d8813117a48bc25844ef813213ba919c0710622038a918c4cf0a8148b60ea808d245948be003807ea3570e648d5522d821e48ae1cc91eca45300e405152258a0a01942359224a44f0194912c4cd0965488e46a8542a343468406244eb8132149427552218c6e153a41ac8350189487e3e08422a43b0314415894b102601fa90dc6b509bd486640b88d8a42f20ac062519ba33609d249bc94f126e1d6a90ac471093948460329210a427205c444408380ca020a908c03d00f5472e0329192a35701948e588f910da09cc00780052355472e032881b108a472a8dfd1bf04ed227e492889ea41f210442951af802a03148d787fea41b23e443c520b80de07bc2c8816e916b24ec45a5209822a47d2461c8a3118547768ee80c4905b20b406251b1818a46c40d1520780ca039c04f807d240b205c41142b7811e0ada57ac9411151201e40388dc95372a6c096813117252a6e57a81331535256e47c88049283250c4a0483390660312477c8ef11fa256a901c6a70e5d480668885d719f10a2e14583b4a3ff46141ba51fd8f0a17c43e351fb8c7e4452498c0f5126125464a98951231147e628f80e2a3ef14ac31251bb81e646ea8fac06f03da0ea40b651f3818a46bc4394871929621c28f8c2210ce609e28f7c93b10d1205e49d8816a3cf01a48f351ed80ce03148e08162a3d70dd48f4d1850f4d06460278190a3cf00ec03d4821929a20828cad195066502c604980b0a3cb442c47f51a38eb6468c47f51d3811e01a411091d30572219c8f1c94d10e546fe8df8868816303e405851e180d2474a8efc09909d54776415894b103d476e07482d3066546ee049804d01592196026804f039d202604c851909d5201e062880910691ff6432886d0ffa201c40988c12375476641780c4a37746ec03f51d7927622f28eac86d11f223028e9c22104e9474616580b0a39f11ac2be84b8a39b040c31b8216a39701ec001815ea393027c1988821238f253444351c58132470e28c80e2a37b46f40624841927621028e0c841237f24ec41751bd906245340af488b900e222a8ddc007096546e604980b09263024c0e48930907b252c41e519380f603148c9881290ab249442a51b7a2b60cc28dac093015d469e8d38864a367252c4324851929a214245cc94b117146c642891af929a20b28d0d1a1106546b608a816c9087210c492886aa357057c03d91a9907a469e4a58812906f253441b51a5809a44c28d1c9531269450e04c9142a34309cc8cfc80710d946764aa8917929e245a8cdc86d018a201c4195199844209ca8cbc331232b03144429193929620aa498c055015920364068930a3232ff439a85371819463e12f915ea21f1dec887518d9856175c60a42318fce1c443ee422f845e08c43b84811902225428c5c77d0f4946263bd87c6a30f1ea41bb9185927e22464a78890a3031ddc8c0480b9282202c45484429023204449e87a8a3070c8c221457f8f1212ac2bf518186c20e228bfc77b0f5145f61148034a2f71e1c3e35179880205041ee489992a622621eec77306c60f741c448939126111440588a8a2ef0d5c1bb48e192862382426c78f0fb9203e407884ca2eb202c44d839e91d3254c474517387e60fd41b782c886a3250c449433f86a20cfc07151718e7e1ef28b7c02f006219628b6c32f089145ae18b82c89163125c00a88b112961fea2abc7c30e6a25444a9892a8a9b15340678556a2d3006c018849ca2cf0fcc1fb8097044e0c64164516588560fca2cbc59b0b2e049a8b1c37f0232051a892c4792249458604c852108f213ba8afc77707a6100c1c3515d830204540a3515b90ca252c442515987fe0fda8abc7eb22ab10143de5153819e037c108515180e613043cd84be832301b407d8191010d453e45f914d924a210a8a5c4c1229319fc3448770a28f0ff41b183868457035406d8034845308a41158770a28b01cc29084bea287148c27751418f6244fe0ce85b4a26301b40819130a27b14ac071513b8a3a44e60f28620a26f14142a2513581f607840c38210a26703ec03691318336021a897c1950b69086608a8148842708640658212a25b18cc895c51d0aa944a60808352a24f0c54396512581321484273463b8c761ef288dc09908e6446a891c51b0c4701cc23884c08c3f188c06f861ea243146c2aa511f83ca18cc28e8624a23b01b407f8086a2371464273425584d2095401a5119880e1ef288bc4d70d7544563d3865f222724fc480c94f120144463b7876703ce07a41db510f8f4e1f14886c93d2217254c4a851098f021ea2883c7a9220b1d4c1ba510386561cf2880c22d062e0a2287fc32b05ad) (ReplayFast.packedGroup 6 0x4cc62078444a65f0b0c36b532d85860fc2995c22705914ca6048808f26414c9e4a08918a64b0d0423053238fae0fca990c6410d794c7e3cb87e2a63b01a446091d7233e47640058274a637024428888fca633024c07a80e2a62f11c425f5237a46e19e298ac0f9262701648da5311904222ea7fac0ef01ce03b47fa530f8966491c03f525183ca040c928514f80ce15f4499914f02c54c3632786d490f3047443c530b8c264c262b385caa60f07641cc815ea60b159c30285caa60703ac02284fd01454ace37092b2a60301648dc51a1811a01a418481d5234149d60f08453042d43f632b9274a1ef43dc284851321e943de87e850721ed4bfe34786950ee14bf61898352a5f7078c10752f988fa11ec3b852f7811e0c14418883500264bd646184b0a363023c18291b0a5e7102c1c34831811e0c1441851a7a34e09d2978c19d042d4bbe914849c88b3117c22c87bca5db146c26052eb8e2a1f6a974c21d2422469c13952e786c20e1a972c527098d4b8e03781ed01c54b863cb87e90c1a1f7a96fc039099e13f403e92dda40a028296dc189041d4b663988702a5af005c8da52c5887e100496252d5a33e4662969c341237547ce03791f2a5a30c1c8ec52cf81c2153a966c5b7034d4b2e3f587dca5931ec42da52c783aa068a962c36907ed4b0e20686e705e910a621480e2a4a70c4c0f89252a27b07c489e52c18292054408c8386a57f1cb4395864f0db54af623284b08e1b1c3407152bb914621ba3adc80d0eb54ae60b78031097d4ade91484a0a53314ac94c43ad87620eb43b8513d864244f295ac5270b361312959c6490db54ac6335924ca5331f6494c52af89fa028290ac05d24294ab628d84bea5570dd444888a708854aa60b0914d10054a963a592a4a54f146c2a752a581ea15423a5c74b0e8e1ef2951c5d10c510ba617582e90f794a862c684bea53f00cc24f529d8f6216c294dc57d02c5488e47e9222a5330c843965297827a093c01a529591e21c12949c59102e520ee09c883b10054a4623884c6a51f0e448f6528d8b32254a439c0ed05f6023c167803910e54a2e114826aa513205c03f52878c721ef2942c805111d4a0e37182eea50307b4178c11502d90bb617887bb05d949fe46a8540a4fb1f64190843ea4b303d48dc5257805e047c1c4826aa49f205c03d524d88e2128291ac6e305e548c60818210a35346a403d522d915a1112914c47708ea1dc2913c1d711f9486e02b82eb23711f3e19087cf087d485e3f487970c1a1f6a903c7b107c547c617e91c181d2010c16991c0a3a7040c2a751d1a39e05ba057c055015d473e3cf83b48777165425f43b387661da41dd51c9a3a20cca8e0c08b239146fe045924ea33701a48cd514b80d246fa4a9c0732295253e078924c8ffb01ac3fe494d81de48c24a5c0912435250e04892349277145c8e04939861248b249ac06b23e124ce28791ce9253022c903492780e6495a492c507244d247e045922892370c0c8e9407f80ca01fa03dc06500f50206032808080fb019403e41a3811a068a139c06904e5028e04580a2814b022c05242b9811e0ae20d2c08d0349069e04681a6896b01ac25a44b380d612ca04fc08b013d136e04884da896301ac25844b980d612e225bc06b096d09e6034827884ef01a413b416380ce058a0b0c06702c1057e033815e89b3024426c44dd81221372050c08b01410aee04782ba89bf024426f491583124962487c943121d23b64a188ec9137250c44d484b9286212a481c943120521f64a7887c90b7253c42d480192762002430c93b10c120e649d883891fb252c90b47fb92961fea464c94b123d22be4a588c8915b22bc4564897915e225a441c8af11052176457885c91cb23f447248c791fa231a488c9331235242e4998910918b24cc462490592662412402c953100923ee4a9891491f3254c48548a3914624a247bc8a311f5237645188dc916f228c45b48f191f2249a431c8f910c51596492856491bf249447b45e9929a17a23ffc94d0ffd22ce4a688b290bf253442f475b92721d6a402c9350eb517a647885e88acb237c2b24015900a0052401c8030029200640080148fff1ffc00a47fb8ff60052904c1d5060a107a8ccc06923310f761fe83dca2d7025c8b5516380b6458a890c0ff224144b6081912c89cf026427340b5812602d21c5c77707150e363bb838c89d3026427444ed813213b2144c07105110b2604b82c8898301cc260416d80de05b20b9c06f02e505d60378174815b024c05640b3812602ca0b8c06f02e105be037816e8cdb1dd433643898eee0e221c7c777071d0e1e3bb8386837302540dc44c380e6130a262c073098912fe03984be8307060c90451478eee451a8a2c479228949ee0299132a20301c488040af839202ba93cc7e90f7949de03781e1031205b28d6c1e100de06048d652758caa00d2939c2db24e32254440c933110148fe02a91b4a3cf03b48f3487980de07840c3816c90e70ae44398879129a23e444388270662027c220923ea38f471c439513b8c6644ea937c04d01e646d2057c09301ea02ba936c66b093d474604991d0a4d71d0c934c6370aa9499e0f28631042149963188212898f01cc263489d90822272931c6250c4e49862b385d0a4bf1c2c92ec7e70fc12286081855090d323e44504423884621a449d889c91a7)) (q (ReplayFast.packedGroup 6 0x4762a22c4010f79510e2e081a6a43f0774186921ea883074c0878162a87f019c0ed8832a87b15a4a1dc4810ee106060c0816ea8730c0c13c44a380ba128aa1bc1d902c5246e33980910d6a08848cd8275123621bc19688a30e054f969f28702a66f4cdc3d54ded9bda4b843c084370c1a50dc5a88a19286550de6f6878125c210dc2f28cfaa86b1494366848109d150ce9c385d90bae377a9c3ce410bc637ea6f6c77f1c66178c6f6488f91f6223a55fc16f07792a5e1fd938693a7274c55f8a9702622e3a55fc12d02662bc24e9cabf167604bc64649a192da25ec099896e931f274c4c781311341274e097812d13a550c6037816f0052038aa17c93f12021972a16c3fb0f794da638891558f2a1f6a473c79f0ee1238e3fb91548eab123c47185790eaa1d6433093f106ed238e47188e7120a225c9b4542b891e50a6320865c82d305a43cf9424a84f0f0c9c853e18f3210b49f054258ace172c9b785a0a847123432e533fa67e241432f87510eae1e9c8c28378a67f22544a2933f06f150860f193a6a83f1adc8ce87c2a6db19049b686b6a83b1bbc32186b6a8371054222541988c2505e1918736a82b435c7d184cb21bd504e7be90910996424aa08d089212a1ad484d540f920624baa06c6410cbe502e9b18908a813024c04b86e904ca0bd2a03c257071d469e8d3807e84631e541185405881e1f72a01c403070d3fae1698feaa80314dc39a53ff813202542e753fd8e8615529fdd10b0f894fe636d86dd0dbe1cb29fbc6ed0f894fd60989186a7e7197c9f8c90511294fbe12d82eca7db0d5c0968376a7d7024c04a81cea7d314449f3c70727cb23c441953e38132025430485cea7c31fac3ef467d8cfa1dc29edc40927b54f7e37382f2a7bb190432f53db84ae0bd28bad17512ad498604c809524c14f6601c807d240a247a9ebc70b0e9d08d611982350ee14f563b8823507ed4f4e04782fb106502c6058840d23694f46286846b097248bc26f53cf8c62189a3fdc069043a1fea9e6c51108d619cc25c53cb82a213ba9e4c0910a1e23f29e3c30903ba47629e2c21d048d4f0e0a1838ea78303dc16f91b8a77f1acc16453bd8f061f129ddc101275b078c0715255820248060f280e2a3e314a426251178e9a146c2a850ef88b6114485e50c7888a229c4548891214f2504883508580a2021a803cea30bae39b2752ccc71cdd3a862eb8ea092a3254449e4d258c824452663c5d71d49299e2eb8e9494af175c6dd4a538cc6290e88987a6945f37842ec8e429433159c9a34a038c8219824efd3a701c602541fb47398e72282c2478a2e8e7312442458a1883074eb41f1836303c6083c2058777042e06ec20782ab054a0a6c1c681290306070c0a281c907ee0acc18c843f0f2e18343f487db02a21ef4362873f0c6e1ce44ef87230d464e9c01384a109de290c2eb8a6711c2280a521ca1114a6292c52b8a21148614dc24684d721dd277e39f86ed0e521ac429286e913be331c66bce3f199317646ee4cc7998e175c6b84cc791c22b3e2eb8e9e93bf277c56788e10bae2f862f18dfc959f175c6b78be11ae9277e4ef8d571a8634d46b084d70a6e429c84290c723e2401a4efcacf13be38f47218be18c86442499386b8959f2ffc6ef8de1065644244f6c73713c320344a249dfa22e246448b8941125a442460e8db3277639aa470d33722111ce639f86c50dda0c6421f82b32402238439c8ace91c31bb43cb82b30e461a1435193a70b4227b44f089df0ab2190424786b90af2238448c47398d621ba45f092550c861ae448c89171282212c487892d0f4a05fc33b8be319ae34bc66484cd0e712f863a886b9122e24b45f0877d17c633ac66b8d2f277633225f0ccd319ca2f846928cc7277714dc39cc32b0e714eb60f193ac959f2b3c2eb8acca7731aa426053b78a521f6a1d1c10301ea3f4a1cec39d0ea60e8a9dac58d08fa1f6c34784c0a40f0e440ce9206a7670b3415b520788a20d8c90353b1807213d405053af903e027a34cc69905114eb62d18216a757074c08781a2a753493c41153a7812e0c6407153a5a3721b9c2a953a38ffe205245ec0671179483e0e981a3241e05829d0c7e90fb54e7e328939d8f3a1dc28e3c2fb0662471c15b539b85f6087c16682b8a7331ccc19a539783ce04740ba53958b1a4e4e29384c4a6df14849b7539186c2102c1c4538f8d724e3620782b307e14e2e1f592c4a7130b9c07b91b8a70f10949c2c36907e14e0e29c8556a70318fc32f537f8cf24df647c88fe8eb71d6c39b537b82820e229bcc257070d4dde3f887bc82a3159c2e6414b82a2006c0a553758de21f129b9c319087d4dc636f87bca6df11e4260536d8cba4dae48189188fdb1fb43de536986f212963ab86608937126c00f84a4a6cf01649b2c47309394d8e44b8374a6c31db4336535f86c60fda9aec26507194d6e1b1838ca6b31e7c1db53578fe61ef29aac357082a0e7a9a9c361071521ee47d887aa6a31e7c0b483b6a69f0b0c8ac534d8de21aea9a5c6490da94d2620783f2a68f06c42e65345927e1ea29a1c7f50f794d0699f83768c9719343258034a67f1d4c3d4434b8122023c35d433986720d2a99ec3ff0f794cee38b871514a14ce63d4933795ea1112528c20303ea038a16cc32b05b128ce5288a32a66b0c843944a518bc62942999c25f070d) (q (ReplayFast.packedGroup 6 0x292c06d80c908dd044617e80ed00c6000c8ec817700ee475c08884b9001e09bc8f64807900e151281ac21d04e540be0e291b4a0371bd433b500b80e601bc3b587650b413ea637a841527793d96289806303b615f44b3800381da0bf447e88bd1026000c03d4f639e72133c7984f5b8442466a331c24106f64fc43314f57860647824a8c95122fd051e0c98023002e0e040e5814694bf1b9c3de4a018f0226fe8f491768ceb297c500832b137d0f7e01380170eea1282089c3df0c6e044c03686751eae3ee4264846d1f593d5e31883de9ea711b47cc491b860601b448d4f3b8a0e01b40318a6b1f0e023c18188fd103e29bc79d94af12371cfca3487491f5e3ea448d8f909e77036c064806d004e005c3748669237213a47bd8f4d1f520b4427a80a294df1b7c37094ae94d70364036802514d60b2436f86e10d9652bc0488fa894d71ba437382e5295e022c7a64a4b8046005c3bb814c948f06c41b483f28e731ce4510848d149522262bd85b08ceb044c036807307be18c47da411387be044c33a88889307036c06489818e8e154233ac4cb099e036c0648073130218bc86e8f3b0ce92606039863121f122261ef8631004e005c44484cd093a25a631b90f0911301cc0138017093a43aa33ac19908df51f42c343df942e44bc089417f8f3e260a089c17f00e6044c81b846d2929044e039817f207218bc089817f0a5a036c06485550d561a9c5358a6f142e29d43be87a5128a2314268848f148d05fe0bf811308de51cc26680d7019201c4037900b2056406c1ef821708a20f1c817839913d50f7e1ef89b688df05fc265863108dd161e3a5855088df40d4236c027002e12720bfc46f02fe168c50b417f822601b47b1846f02fe16948a08f5882ff15ec2c3858f0c6201b40388f551eb2260453a94731ec2141c4448f5308da19d43d28947101e05fa236c96908da29ba7a9c0d7019201b40788f5708b6085a444c06f00da3d4c06b80c903b252c47ad446d80da3d6423680711eaa01bc7a98ed100c653041cd8f6506aa19f2237c06d1ec6222431894bc88db01b40388f5505fa0aac7ab439ba3b2475c25c801108de11b48f6839b29355306339830b23b2475c25c801108de11b48f6839b072e526e3d2880512792226036819d1eb1044e06d80c900da18ac29a88890226153c7b041138c56044a338d4731f65044e06d80c91112153c0894155918e251a089c06d0a6a526c7cf411185fa018c416883328ca1ffc8cf86750ce204440898273100a055449e87a5131152ae4658866a3570c248d5549b942e52aa978c7f52859408e4db94772685222650b949b2956222280ac89106f5222629a80db019201cc444854f206d2226a4d8535004e005c26594732066222424f49b781ae0324978488980e2406c06b80c90cb619ac80a803d043a26dc165824910c2217c44488150556408c07682fd066201ec2208177042d26de064801723723f4c4db82d30556408a4dbc5df136d52fe0ce9476a97700e48c9549b8a6a036c064949b0a9e40aaa4dc1952975513e86d926d8996434a51bc027002e49b229aca1700e628dca4d8535225e40a229ad49b00e628dc0368f9b21ba01bc8288071212614d429e853b142e035c0bc8109297e204c40a881b107a20844459307219653047fd94c3289e071483381d302c215ec2d554c380e601c484980c9002e42e417e91c8a98301b40398f9b0076035c050891f037606f483383ed289e42b416790b8a97f01b40398f9b007601bc828817900f54b5e06492d6a97b285c2d9506ba1ca24e4835549ba93605dca5dca170b6952e633387bca96f50bc3d5549b833a526aa5ac3eb0ee152ce3bd87c2a963114410b54af8d620aac152866f1f223deca53c21d28c928de29d94a70a6a28daa56c027002e1b9424f54ab833216d2a53c4c9099a01b4a5391411f3151a606d802728d152a623584d8a94f009c00b86ab094152964488374a93b18fc32e546b8482198aa34c6df09d1285ea3487b1142e01cc0368027002e52747cd946b292552760368027002e1334264949ca947524c7cd530f8026001498754a1807e01f424c88b31029527e2679058a93b51ac7cc549b8a6a25daa4cc06d1f3152560399495292f13342679030a92b01cc0368f5f09923d720aac15902aa46baa49c4cd099e433aa48c813117212c2a47d3110141523633384a0a9171ba48ab54898dd21ef2a43d211102609c447e52ab86ae4aaaa42d28506e9520ea059380a903484c199547f8f061bd42ab547d8046005c0a4840b029951ee13c884302c551e60bc9052a8ef035c0649475842e101c108547381b651c6064854ea8df035c06482170422101c06d874b0aa951b622188ad12b951a63d89468934322441bb498f931e26824c1c369077925d64c18975095625fa9b0d361070d285e50885dd142d51a606d80c9004e005c357855528d251ae35684a0a8d301b47cf807321b6434c2658a110d5a1ce29fec0db01924ff2a33c819117e1334258800700f9519617e919a8ffb1ff413a54638ed61dbc11b546186d2517e1ff83f2a8bb079c2ca818d02dd516e10e9459861609d2a2bc54125134a2446c404d809a03cc04354558a521302975c7e725d5514e06780cd0fb21cbaa28c47309cd513e0808453289b18c410a544b821606f40d254498f321f72a23c30101d2) (ReplayFast.packedGroup 6 0x14bc125904b02124c1c87790bd136e25bc3188391218a076c0af452f80e60a943d882ab007604a4038806f208e4234084806f00e601c482380ef033a257c031807b102620f43fd909d05fe076447e852f12ed1fee037807300e2411c0ce845112de26dc1c8863102be076c852424b81de26244af803b025201cc03782fd23ce204c40a881b107a46cc42f888b054a259c1c887810f4a25144a4890b115a25bc4b8821d04ea092c82b81090ff6191433b84452731092e8d982fd043a09d44af807300de018c1cc89730cee191431f87fb0492092c08582d3025640f47f081c512d925ce9cc850b082623f24b8c07300de410c83d8109260d25be06b80c908a2083c1f1840126b5259e039806f12e24ba413983c70782410c007897312de4c1c8634931822601cc3a4846f0f6206744c48485055601c485190c309a20bf407688c5128a0a943d290830f024ba23a4c113022211bc0ce874902f225ec2f1897692370cac224474980e601bca4f905c8ce30f4c4c7453181b203240138017295a0d4c374849e88b7035c064819d136e083c31c81cd0f7905fe0ec91aa822701cc03681111f36044c039806d00de3dac08487490ce226dc036807300de3dac2288fa503b201c47c0845b1f260bf41cc817f01e214c48f6893901163dc40e28f4e8a630674a3b806d00e63b7c29885050a663ec4539946912611d260ce87b10b6201cc036819d0c6e01bc7b586311f6a076c7d98509021205fc10280711f0203243a48f71011a246c1558f9301e224e48f68fa50722060a48dc06d00e601c47c082fd05563e4a3a4c06d00e63ecc0dd80711f02018c0e28f4f01160104075846d1f4e4abc155881f1f260bf447e417f833a01c4039806d1f0201bc7b580d70192499c10782111f6a116c228863703b63e4c7d28fb305fa03c41cc850923da25840bf89668227044c03680730af64a747cd411380da01cc0ce8f9a8223036c06481130a9e0444236807300da1d247cd8f9909923e7a3a4c46d02221d240898199259119d62648f828b0f3d442648f4c828f3e442648f9482270444236811301b201cc037806d00c600943158587130219d448d8fa71ed63d7c31b814703b63ecc05785091e9e022c02280eb09fa0aac7c982fd100e46fc39982cb059e3edc7c486c50591246e33a806f00da144c4c28f5d1ed2076c31b81471f5602bc3d88f4d011603ac79d8a6b00863e1c7bd891b0cd252ba4c2c63708ca132428986750c56036c06c806d00c61d244bf81db0afa051c0578f5105563e544c188c311ee12e4300866f0ce61efc7dd873f0e59260e04582fd01d220d24c0c11108da01cc0368f9b1f32132431b8f9e92ff01bc0368f6912d713247b6474980da52547b0467580da008c00b87771da206640a64587822211b4039807100da3e047be8f551efe06642648f8328fa01b40388ed701b603242c3411180e601c40888675099e1d2484990192146066431b92c88e931d2431b80db28e21d263a48675099e0444236807321b640dc7b181990f6216d40a3c147250d24c69ab90228e9319d4267811100e624c44b58749043a260c152908292d701cc4c19036926319d4267846d01b603240398981289d21ce409807a8e931ec40cc82ab0cea133c088807308de430c33a84cf00de0444039846f20ba044c2f580db004e03b417e874910e619bc3518275233e24c4a1f850f0a2e43dc87d86c309d1259616980a2926325ac24689648e93036406b80c900e6005c01287470dbe1b9c39f94690e9121ce06d80d901ae03240398027002e009435886e10dd2154427487290e930b248dc90f521f642d443990048ceb04442368113019201cc038806f219e40c47989059213e06640ed846f21d203bc28487b112fe051c31c87bd130a261c1558749217e0bf4498827304ea0e441cc866f21ca1ac422886e9030619d24c3c07300e2261c84f4985822611b40888073219e40c4237897f21d23cc431c81470f7a1424077806f20b2076c038909f130a057415590bf05fa24c41398987843a0a9483e493180e601c484f82fd00c647bc8cf91d927a6022c857900305ca24c23a4c07300e2427c06c80d70192005c01287490dbe1b9c39f9469217e0b248dc90ed21ce42bc801822110e71ad4439498588da04440398113219e40c4237897f21d23cc431c81470f7a066406c8025130e1b7c373873f28d2261416490ed21ce1ad48574987930e14dc4bb497f80e643a43d8850901de06642d9857b00e601c484f806f20b2035c0648217042211440e1906a92eb25143d5426f8bfa23dc4234111899a132c236811301b60324037826f149604444bf89750afa490c82d411188da132c2668a4b04de3d943d885b300de044431b905a9feb0e448a5411180f209bc5258f650f6216cc26684cb0226144c236807103b615f44b382a5055618dc850907f218208740884f65899a11b406d80c900e64884a274a4b88da132c2668a4b02ee066413784cd099611b408980db019201cc038806f289e413c84885511eca1d3485b426f899a132c23680db019201cc525826f033216942a7944e949740cc237c63728e509be13784cd099611b403890a121a615ec0118017029205341c1907f043a044c26684cb08da01bc82d81db21a61ec403890a10a26070c0e482ab20da3fd4860808d02230444254946484df)))) (q (q (ReplayFast.packedGroup 6 0x4dea0c0c1e103013d9608e945c8d330c7c34c4f61882a45ea7afc1f124f902c607c80b0923f039c48f4f5d87f645924b7c7eb12dd25b61b1896c9eab1b849a54f53881250227a8c141284d3d3e3f39368909b1f944264f4d934e3cee2f38a2a90f71b94398887b14613b4685a90b109963e325bcc6e70dbe29fc5bc80cf016646e44f5801f09d92de637386df14fe477c27489eb003e02d253fc98914d646e2539d1df09d211fc9a34a6f8316454a535c01d003e297e16480e109d1292e3da87db0fc21d9c51bc3ed0b99285e33987fc940b06c42e749eb8f7626de0d8898f8b9a1dbc1fb4989819a033c164803309d1261e29589858636038a4c1c5270b1a4c5a4c0c76907e125fe12082da92f725ec4e386e1139125ee37486e314f121ee4bd808b011e28e44dc86df048228d416d887b265125ee3738a3892ef0da41da4973939e178c4ea497188561f724b7c42d289125b61fe83f092d31e5c9654967a64e1ea24b0c73d12bf27843d549318ede0ee20c1c451030521861b183fd07e5217e292831b0da21ca23fed30f0ff91ce611094388e4f18540a847258fd21f7a338c5d70bca178c5bc45878f121dfc3c28ec68a6314bc6e486ef1b9914be37a86f11b8911be1fb82dd22cd11b610e830904e51176329803488b71dec42b44578fea1d3a223c46709e213621efc43f07f60fda1cdc68528a908b6116916a872f148c2e3862485d710343f98a5e849307b421f4225844a0a22088c72501c21c9a06dc2c305dd036631f93810dea4dfa056c053010d01b610888e3041d018e3be863f285e1e9a012c67328b1005e037806d00c600940568027002e044417580db1da611bc06c40db81b603240138017099609242a780d981b2127c22e94b885d7009408894be849301bc1ef8efc822318dc0884147904621841244111815a018c23680d980de25fc26584cd20b5018e056846d00c6132c26681110c6225a40ed80d8822300943d884470b690366315811100c605e405684470212144c2be8113108e25ec47b885e80c7111c01292c90c6e009422392c9253a01cc037863100c6035e3b0875d0b41018e03680ad08da009422392c90c62018c7d6809f89923ee2031c111015a0094223846d259218e42978109253a15ec3d880d7019201b403181db0a260e6c1558397028e1e5c3cf82fd05d6161c045804101d220b48f688210732027c338820e813f03a406c80d700da06ec102809f054a10fc7bc439b8a26076c29780d7019201b43de82ab08ae051c107845b05fa102c2c383e3011603a49474397815a144c0ed846d0a5e009422392c9253a15ec31587b100da018c155814705fa0bac2c3808b01d2260c47b86010f7e0e5c49886e10e7229ba1cbc0ad08da14bc0ed81110212144c012844725924a742bd91ed072e18c4805806d0f6201cc03880630a621a74339839b14fd24c606d80d90e7e1caa175c0c900da005c8dc86e905ca1b9c17587390d623eac7c38f7b0cde03c404794a691931734277485f8bae17f242bc8110f851fee433827288bb11744db46758c5e16dc3104535856e48349e945319f7613247d7452f80e201b433a8f7e888f0674012424b8ae21dc20afc7e70f790096088802500da02b4037815f1ece1334237947882bf0444012817908da01b476d802502ee02b4a4c84c91f3e18dca37402580da00942378f9f015a13247a94025804a03b407380ad099a132c0af90bb216e092c7f9415f81b603240af874d0aa1057e03980ad099a11b4a274025822200ec03d846d0049044e0ed857d02c1009605684cd0996434c31b80ad099601c484884cd21a6206c4458813119246cc06d80d9019201cc03680250aaa4ff4398874d282a42dc28a867306020ccc8f0870305964efc85540ad81b60324039811302be02b4a49922121b502b6088806f00e6057c828811302f200ec23790db01de21cc0af8113022201bc039905102f2042423790db01de111c31890dd03b6142429786391e4e032400b884f0a6a42e422985310f7a0f9c20083ff20ce02b49d581bd1ff514d603980712126018c17e88fd011e023485683ed20cd111e0af8113022201bc039905102f2042422390dd03b614d40b0857b004e005c25086ad0b5514d6089815f00e60444037905102f211bc86d80ef229a20649088a3720ed14be037807320a201c484980630766432c184839912c246f2223c15f00e601bc828846f21b601c484985eb142e14d453a852f088e103c1cc83b313d5111e03990b92196114c50284470e932bd43d5452f82be01c40368323146e0ac2125c3df01b6032400b80b12549057e3a4811102260aac01d8073025201bc23787b1054a057c0bc807920ba412c821824b20ae1fec7f092d70a5e0714085903c8ff701bc039807102f2411c0ce803b0192018c04582d30ff606ec0969267278a417c4308509278d1fee169821d05fa470404f8441104621848f793c504e60dcc1c883e28a5f01bc0398071208e0bf4237905d0192018c00b92d7038a14bc81e885710aa02340ea888b018a14cc8e4452f80de01cc0dd81c5258e40f2125c06f00e601c482382a52086087417e87b1033a0f7c06b80c9004e005c228896f041e0e440dd827310ce208404f8fe1291a116a04fc2d3013d057e0898111055601cc15287b1033a00ec094806f126203bc03d8813107a) (ReplayFast.packedGroup 6 0x2ffc6ed8cdb048252563c59114a91b179c6ec54738d561984a37c5e718e51986013834921ea1f9c9fe8f4f0bca51cca378b81164e2ed45a78baf0922090431f835728161982a37c4d50fce4ff487a8f4f28de1f9ca3c85e30c822c745a38b85112b09041ab878f112a0dd2a37d4790bc651bc3be8b7ea8f3178c5be5473a1ea178c59950f5880243d45394895912a24443ed86ed0d6d51c68c58c7c86931aac0138349136e51c4a3c8b1f166a2e3c1208b9928ae51cc3578b96a8f31aac013834928e2179c6f18c7317fe26dca2b947928fb1abc6f054799bb251de12094738c821dec88a5471936e178c2f28b330d5626dc2f285e3170e2e04a3886af170951c62f285e316fa1deca37c5e50bc62c74a27c2411a4902d602b80b4a877376466d9415848242c61ab8374936f10044db4a7f88fe50ea535c3fb2179138632186fb0d6d0d2601384d505661aac858941528de064ca278b9283270d245358a7f045a026453984010362286407080df09c208ac2e681cf22e608cc3b3814d0302064c0fe9476a89f2c7c5ba8b8f04824c8448c891d1206220c501850105b550560dd85e728ae2ffc6398dd90c824c8412089191206197a858c6af0bc617742f2944f21622e04a0a8e04a89f2e147049415880206c43f990e78b9a1d843de50b189aa0acc0138a7f14d60d2435585e30bba1794873932112321e8c85887f5289e5052858ca7f14d60d242f185dd0bca51c4116809928e629cc20081b11432038406f84e1045617340e7917304661d9c0a68181216151de1dc843ea8e725041a885e50bc62c741209106a1cf2df48738e00a8e32ccc8738c78a8df009c1a48a6b14fe2cd420081b1039e06540a6544f836250b43b085cca8730fec1b4842507e543b63ce8976a1cf10040d881cf14bf07fc0a64349805e00c452f402787fe0d243f390e721da4cf421c87610b9a0fb401351e196f642945ba85df171942962f085e71bad2dee2f185dd0bca2dea1a4d0a507fe1fb426a91e1069251bca2b946728b20ffca388b751732177c5c694390ec61dd41f8944f171d51c61ff85e10bce375c6f194390ec61dd41f88dd9289f103c320944f22fd51be1ff87ed0bc617742f28b7b17022e1c5c28b5928721dec3b1877507e22df420786410f52513e3f9893f1292245c45686b708861bb4191874f05de0bcc2a580572369478685284d505660ffc3f6944f28ae4784a33cb9728bb179c6f054599a86179c5ad54579bba179c5c951e1a3c22dd45cc85df0ef62e34a1c877512ce2e3a8f0c5e10bce375c6f194390eea37648f09320a89f0ffc3f685e30bba17945bd8b81170e2e14a1c877b0eea2df44b3c9672641511e1a282eea4070c8c1774027813243d4274802706724c6417943498fea0d24a1782ef05e6015c8da80cd01f2480a449c415112535a63bf8d68911f223c35e5443881e110aa1cc7f3267950be28c85250e9d509e2b781b70b9950564a08b8522fe2e1a7aec7691eb950262488062a7fb10dc3cc87dea78f0da49cf53c588f2148427450a587fe06c42e6898f0ec215bc23f82bf214a4cf427487f3019e037c11580ab039e04fc10b53bfa45a2572835c47320d526064c087dea77715746b653b586d210d41f853a5a2b20fc40f481b8a3ff0d5c8ff5203a40641b29ccc7970ee14dfe3cd869c9b9710146e55015a02a1ea29bdc7570d794dde0d681cea30b46143d5536b81be10fa9b4c3c707654d6e20290bca69724644819428a60f1f948234a1d802e2872974c41511c14b7e018801f02993a3e37d8e8ea5af04c41ab8378a5971dcc3f787bca59315a401a52af868a0bda952c787082a1f120f9c1f301c54a763f49154a52f190c3be949aa51f1e5434e527d8efa259ca0e5275a36241fe83f8956a4af1bd48875243876e483e0f3811d037147a60818554a3cf47fc3d54893912645da8f0c77b12cd47264a087aaa38324fc3d551bf922e24b439a51b18f061bd43e1516b8baa322a8a9d1531cc9459681687332055454e37a8e5ca29f0d441bd4dc78de21bec6e34ea98de21bec754512f8de21bec72f4aa1826604c45504cb78de21bec65b47498e92112280ad015127d445e01a8371221b15ac3b850fb8f1e4baa85ac641216a50aa87ad2eb0fce4392877c40f12a12a360998131151943b621d90e6a1d303c491147ed8ee61fb2873c7e70fbe43963ae87bca18b0d1c17b50bd8ee64dda85bc0dd042d42d69b586bca16310fc0c983b8a15f1bbc73150ad895619da855c6f108b5429620293429b970d0417b452f8a5e372a84ec6f1221d204640891fca11b24444ac87c4a1074434884507f928245fa83ec6f5277941ee0ef80e2a0db0d2422b506b84b619b282fd3272315415e2478a52a0974c9c9a64a11802e2842823c78f0fbd08560ef8214a08732dc37d8cbca07b1d641bb503981de515a818c5932769408e12e9296a03707548d8483183aa20c280cc11524ad402e3c1901aa00703bca334fe18116511a7ddc0f127313ede03493c69f63076c8a7494f8a16253a06dc6e301b53ebe080927492cb010c4b24fab83ae510a7d3c0f927493e9607592ae9f1b041488b4f8986264eea7bcc1e5279d3dc6087920e9edb03ac96f494b8a22252a4a1c50d128524ee0ee893a926b0c1c49a493380d624ca494c0391251111e2828446872f07ac1cb4f678816)) (q (ReplayFast.packedGroup 6 0x294ca358753281543e60e181b8a1e321f449f4fb9a1e243e42658fb89d0f3a1ca37c5df0baa37e2743ce870bb23812a1dc6e726792ea65d485e10bbe2e025d4ce050bce2ea219ec33d05613a2e09688929bfb37f42ec85d51c1137f674585df1bf950be3ce86530ee1497611683f0850f1dac3b38286958f0da4563811707ed477e1fb83f306320b228b5c5d50bbe37fa843ce0b0bb23a32836d06d1a9217646b5506d8baa177c6a34287850e1a727f3c40f07e92eb63b683f0974b1e6c3b84b85974a2e142ef8bac974b179c2f08e0896732ce42ef85e116f92d7e5d28d490bce2d7a5d2c5df0bc22d6259cce010bce2e9235dc6bb18f2179c59c46bb8bbe178459944eb98f6179c59d4027804e1aec2758cd69e9f1bec270919d277913ae35786ab09d528be67885d519e513b660885d5182513ae7a784eb0d76009c8ef84ed01c214642928033003e11cc83682c9145e13547f382050d4e49742ed90818bb22dd282fccdb0bb233c27f3c5190a4a2a5c8b580cf20da46e41358fe70f0214642928a9709aa1a9c836905e9fcf33d467f8cdb19e233cc5ed82410bde421c84084fd1fcd417e3d3893f1122497482f85d92875417e60f905f182d4976722905f1c7945ae644946f166a08148b5506d8dce41b27a7cf4f0d76009ca754f4f8d5652d4a7286bb004e3d3a5c6d25d0baa176c5c6525d9c7217845c54f4f8fce4ff47a791df0a4a4bac92e8779081e28bca1786e711c2530aa17d42f29db0c8c405c80b0f4d53ae6ab94e98bb2350aa72c0270d76539451754e7887e0fc2a72c0270d761354a6f905f29c71a9ca70ce3d0bb2376aa6fce450bb2378aa6ece3b0bb23762a6dc4152555535e5219428a9a717646f054bfa97e17642ea8dd6a97f37542ef8e38a0bf417c27054b58d76009ca3ecc892027176463946bb8d7613ac809802721f6477a275c7e7004e10ac27587e09aeb175c6ba53b58bca2d82809c0270d76404c8ef53858ab639e2809c52524ba103c3f393fd0bae178c66f8d4711c237f25cec5e517391aee01386bb276a4e14a3b84ed003e00c42d486e700661b94135847328fa0534a4f85e30482175c6ca8ae3091e404aa4fc5d70bc637d2a3ec0270d761b9c404c5e31011404e0989012a70b51f401386bb0f761b9c37293b523be51c407084ed00660b242eb85e30ce237f46018df5040a09046a392e9218e4e1466f549b8922123c6ce54998262405235dc0270d7652562eb85e31bf151a62eb85dd1d0d1aee35786ba973b175c2ee8b9c9013175c60146bb804e4ed4404946928fa1fcc26a94710bae178c3388c031bfa081435d8d46a8fb009ca3bc5d7281151a69da80270fe651a48ef54718bae178c6ff5469868a50ba9c2c40f2709517637d87830f85515e1ab949aa1db0a1487654098bc631da9dac0271be547ee2ee85d71d15326e2eb85dd193537ce2eb85e30bba37ca653c5e31c152ef62eb8ca696f30b241f84ac786d20fdc9da81b8894b04bc5634027804e1ed43db86e70dca12945bc8f4f27fa52d44f591fb177a2c7c59a8b8f17222d245cb82410c8252528fdcc191922395472e8cf91cce09043c591fa977b51bca4c945c96f3129401386e729a6515c5bc80270dce534c2528bbd173250245cb84d50dca2e3c3738b1f0482527aa04c77b0dca2e3c32086e7163e090488a4bbd977a12942f3947c977b2de425280270dca2ef42f3948d28ee378a5dec6e7175f179c5ff4b79804e1b9ca6984a5140331cc2f38b34894b009c37287b70f6a12947a794b513d628042f28baf17022ef4a048bb49403009c25289eb0f6a1edca5a85e528e252fc5008a4b8bc62e12500c7b527fa3d3c5bc94690132280432082410bc6535a4f5c9eb14e6149452554d796fe52545a34a018f6a4ff437287bb140251e2a5fd4690132178c3738b1d297e17746024a018362073ca5f8129140151c63da87b7296a3d3c37284d528e152fe4f5933b149551c6a3885e3190551c6a6785e3166651c44f5893f056652faa5ac78f208e43ec3ed84e9286a11fca5a85cc96f7178c5c044a58bc6536ca6b80270dce534c2f286e516fa0904252875516d512960988a91094a2e142d48b7a894b2df41208b870ef61292a6dc0270dce534c2f186e729b3179458e54d7804e1b9ca6994d58bc6179459954d3832627aaa68c79307960ed2a67c5e318f553362f18c84a98f12aca6354cb836a10ec2e687670fbd530e67e8bdb19ea33dc32082412985531ea6387a8a99323e449e54c7928a242c33b54c58c7e530e3be9114a9830d5c3c58804a93f1904352865f293e2e42a5fc917264152f632186fb2159460e20791828d771dec3d4893f1292245c456844906461d3c37686b70d761d5c16691e6a9730d3c23054af8f3a0ee2a56c0dd041d527e47f88fb09c12a3e0988a8e894b1ea449f890111220dec1ba857709494fce12091ffa3fe44228f5c24121eb0d5c8f54a038f5224fc4808891140615dc1bd4a018bba280468c50e7880206c48734ca9845a25da44ac22d1129115e1a78456912b0f1c4bb466199621bec6544349850a48f2013c02706921f9c7a793fd21ea1aac3308895163e2e4c5c88b49171e2cd4120864327e642c2a39c78f0fb52256013834921ea1aac330947328ae1f9c9fe84d5293252342f3864117fe336c44a8de0a9333d3ca4686410bce) (q (ReplayFast.packedGroup 6 0x55ac20081b129e6559aaa0c1b12a81444e88993dca3f70f148fd556f9be60d8c20083c50b5f06c48b3838d028216baa95c491091e367a1ebc3570c82156c1eb4e018bc638029fdd3fb1255521606288df0bf91d560988754a4bb0da492e8976a8db242448088ad125a110cabe8736a7ab09041ab9484a50b0caca364eb3880200bca9543c5878a37ca755c4012a450f5e3c6928521610f161e28a1908021dcc2b381b10f224f541b883630c26555430b92630b4e55ba1e2c1b108020f1451683d72b4d0f16ab883c49d533aa47558eb2ab530d5c0988376ab4f10040d889890ede477c0fe9332ab4b1774734556d848255b2463c8c7120d46768f293dc8f93453c8ce87c8ab47123c6f154c3914e246a517c5dd145d45e62ee8c1095fb17bc2f88afca11b42348a7c6410d71220e120914f05b50f4612082db11064f721e2c1b1080226243b3876f0ade477c1fb83c5003a08b48bc9259032653e49b983d103020ee29ead3d523bd064e0d881930b9d26260d88401268e1744a7c9544878b06c420083f722ce530c4c4914729f20f149b9488391062422ad0ce930bae395aaa6c5dd2a99567e1ab959d84825032acdc31b109956664488848ab2f1f94426852b208d530e20094c323bd56560198570ab2710e4426831b12d956462ee88572b1f177c6ec558d8d5e1baaab8c8572a1b1f943b984010d5e5432ab6c3572905543637587bca6670074017956c87af0d8c1eb957090af215c6f9958f2a1a4ccc645550d90ae56347055333aa1a10046f981b106c64ccaac7c5dd2b1a215c524558d880237cc0d883632a1a4cce8b3838d02821c9c99985aeaa1b10041b181b122ce0e340a0914707ee477c4308451131253e49b982172a1a033c31349898b9e29cc4c4958b81be085aac4c80d1155561e06f854eab0710ac4b682c901c20c6cac155858a561882ac1c7eb12d218843f05581824205c2abfc7950fb955f6376840f109955ee20782b312d955e62b493989ecf0f647b3518f86c6463aabbc3d51ecd4cce1ed9332aaeb15a43b855738de253faab8d167070d215e1b98856aadf13a400f956d829a4962ab4ce4106563042ab2c059039d552e37892a4aa47078c9b9c3f726e60fca6dbc7831b6d53d61958736a9870074017954a9ca323e44954ca7994e39429c7c5e31c0d3aae3778eaa90af1ab442b5083925a24ac48b910b0f861f243a8938e9ebb24b4495891722164d349c694f49c1717742ef8c7298f3322c524c5e318f1215e42b8961aada559242bcdf3080206c44b08a2d298617ac3558857080206c451694390bba177c6ee8de31bbe336c84194b2945b10aca914857949237cc0d8896128721aac20085e31c0a28b47038ce11eba1e04a618e0b0bd6215a524cdf30362258435584011492392c7268f5d298639442f590aa92c32584ab4956d8bba55aa8b9c43f22e554362b3879f2a1955ae2ef8de0aad32584ab2ce4f1c13178c70455118a4613a24b0cdf3036210044b0951129e655942ee95678bbe2ffc6a18ddf19b6558e19587812ac555962008df312c254440d894f30e4e559c2f18d03180a3524ab28e06aacf10046f981b112c253cc3938d032a22304c6ac8e4d2acb0cacab1c7a9129222b422448578de2215aa83c4e90ba125866f989610bba541aa61c1b12986173aaa4c5eb1431541e4b086ab0bc638146028e0b1c0e1bc4a834961aa921aacaac85df17fe350c4b08ddeaac3177c6ee5549880206c47288c131c963564aa48e4d2a0b1bc4a8255499ca21a7c8bf93271c963944aa48e49081e1bec32183f505661ae2a8cd4fd13c2462a7aecf5d2a31557e10f880110ea0adaaaec7972a25496692c81ceaab71bc439a54bf803a00cc24e4df39be652fa9cec7750c8e4e72aaccd910bbe36a2aabc5eb28b9555630a8a18aaa70cac40555518f021df467b554f8c861bec35c554d8baa369aaa4d5491ca2392437d8e4aaa970534a9a5549a21e3942aa3c67328c953e606894f8aa8b148c3134021812a0084a985543aa4a0fc2aa0c5d51c8554fe04a802b23bd54f63bd87810efa34a2326c64d04a219b2a9dc5232a1d54e6291852528e554de32186ef0d7154d6200952103c60fcaa99c5df0baa31daa98c3f307ea025ca92552f812a025c1fa552d818e034410b552b835a477aa94c40129e606b420094f32a2a06a40b75527819e1882a92c36f06e200d2a91c3f507e6025c3b49518aa43073c07a8216aa3f177c2ea8cdeaa3b0cac221551b861e0b22a8cc7eb085645cc1fa951786361f72681c77f0f02340aa8ac369086e1e6492e83bcaa271fac21587deaa231dd4372815eaa1f11cc27454b38de252caa86c77506de19343b8550b8c861bec9c793bc86931e741a45509a8da1f12a83cd492a0b0caca7f55038de224fc49e891722164d342dc94b2aa0317dca5954ff93da45faa7ec6f50e6953ee29484bea9f303740f891729fcf0acc7f354f79a161764670514fa29e21faa7ac6f10d6e1d443e24895884a2a5c3cf8894a9cb539472554f386d210dc1f954f186d210dc1f8533f8482502c2bb933e92c30cac29d8960a9df392c2f18e04a9cb17845c954c3832626daa5ac5d51c7d32a654b84251951155e29d87830dea17c42ab54a584821deca5254738fca51ca696c77b0f0234b28c2d18506f552968bf9115127e1d5ca52540b8482) (ReplayFast.packedGroup 6 0x10ac9704a198c0a2862700ceb3078a10048ef81cf003a297a64dc787082a326a696c1ff030528be5178cb11a5a08141e24d2d945a10040d88d1b26e6393c0ccc401078a06c48ef801d24b20fdc11680332666064c30384e9030a06642e887670771347e2f18e249a370f1406f860b14e729cc5024cf387823aaa664cce10bae3322670cdf90bc638fa658c3c5080256349654cafa8e2537a656c291077132aea388e4499371bc4628c32b2a1130e637890830b723d7261ac41518534efc9524be19196235a5efc0cf0c5128be1e4950d145b28b42eb94d2945b2f8472149eb891e368242bc7e926761f6a2aec55d0abe38d2330cf512a51175621c951707e10f261e287e90c1228144f590e6878b0f1442b8d1d2b220f161e283c906c60da42ea8661195630d475746619c0217541e483690cc228b43208a2f18262f7c6578c28945b19847008d1b0baa0f241b4876f03624d1c2e885eb09aa1004516824123fe2afe67985e319c128b65ef8a2d187119862ea83c906c6322c64d8e010baa0f241b1836918a21e0468d8cb10c821dbc0d893470ba217ac26a90ab283e32b43538660931334449f98c2e8bab0f241b48e010baa346c6968d1f0bba33e48f58c188bab0f241b48e011312175455f4d7997ba175c5ed4abf957e26261e48989143217acaaa8e011a3e06c43b785d109aa0da46bc4e398bba177c66d4d79880235e42ee8c1f17b628b651691089af309042ee91ff19fe1dec51687a89a3f0f241b18e0a945b24fc49e891722164c847f39188931338041e483690ede28b44c48d1f0bab1754a5c4d1f87920d8c3b78a2d131254ca55fc3c906c654ca516ca2d1c020f241b48d1b23f645aa516d3630791262620081b1145a2622517d3f329ed16be3cd877108bb194422e43d79d6610041f883f3045a06a455f43c987ae53bc5178e0107920f5c2d78d1f0ef635e268fce390bb2375a2d7c5af145f346c51793d51312156470083d7036250e420083f705660fcc2078641079230dcab38d1e9af3175c6bc4a2f945e37ca6bcce39185230961208a02945f346c70083c907ae10040d883f307ee103c1599567187235e44bac241218d0f261eb83c929dd23be0d883f287930f247008df30ef610040d883f307ee103c159951e87930f242db85af87ae346c84343c98b5e0f5c1e493d51d1916be1eb83c50802346c65885af1d191606477858087af17541eb48958566245c8a7481192ea197a1ebc811184a22547008e7b0ef60f5c612950727aa45e412090f5145d541e9ea9532a0ff0f1c83f54b9aa0e45e2612cc251be547f66088bdd1842156c61b507f8fea52e2612ce011cf60f5c20081b107e60fdc705840f2a8255ac612907f23f955ae159840f0362559ea37917eaa831dec12085dd0bbe34946ee551f8f5251be49f893d122e442c990918909aa17ac2e74811902238041eb8e7b27aa54cc8bc82410ef63494a3748119cf6547c6f98e01080206c41f9840f2a8217743bd8811181d55063bd82410bba431c6928d5eaa3f0f5c7055507a7e6547a8fdc5dd23f551a620081b128d228629eac40103624f548ef54f9886e1e6492e54698c2e4dca1ebc5dd07ad513e3bf87811a01259e127825d00690f5e4b3946f07ae380473d877b289d515e8b381c307110f5e4b3946f12ce380473d877b080247ec2ea8d570f5224fc49e8949122e442c456950b088a38f4207879d07ad47ee2ea8a2f25d2355a4b3ce011cf6346c8fd84010362459c8a389671abe4ba41e08cf892cf10040d89167228e0fdc159877b12ce53e41e0937292cf06c42e784d512cd513e692823922bd39ee68d8e098bba3822727c4010362393a704c5df1bc5380673d83c51c1238029eac1b1006628642b386132a0d4d8e0d88d1b08021dbc1b48989268e174493086130c2e45cc066821709d2007c0ca9258a3f70d8c20081b110c2459c2289146a22721f44534e7b8bba3802738c569273d393e8b38e2d8782451a700c3c52ad6393a68dc3c91a36215c68ece011c8d346e1e495909a171774ac74d038bb2384a657c55d186d25d6482897492db18743ed43c9879255546f94535a2261eaa276c2fb0a690f5e1e0925c879332bc20083d7145a06c427683c90bae39c21e4c3d7079213b42008a2d036232bc8fd855b12da340c2eb8d0a9a0730dc320946892db32bc1eb8401145a06c44b68c9a995f10041eb8a2d036213b41e483c51c96393c6098e2d1c7233cc3208d030abe25b49ea8c8a89db17742764c378f02515a611c2b30dda1ae2524c51109b113b61eb8401145a06c44b684ed149254ca1e4c42b08021e64a9483c924b929266118a4928dd308e2ea8e2a94931dfca2785d5182125b61eb8401145a06a40d8842b06c625b4ac1822722bd13b62008a2d078a55021ebd56f09da0f14200956707ae29249b18c23186b30d49f98d1a9847340c3208a030482308c5ef855b28ad29261e2956f09da2924ab343d7878a10047578c371cf632bc12083d726c63472ab3ce4b1c9e304c64595711c594d8e21b87992a520f3492e44ed8bba55bc1e2956b2ace4d8cad3953309da4fcc51755a78fce100421b879929e64ff43ee81a90e2a18829b1c401036253cc2ef8e0b19b60d5c3c087a912922ffc1209362aacf0f14ab7956b2ace1754a99946f09da38acab8c2410c821dfc88a5567878a))))) (q (q (q (ReplayFast.packedGroup 6 0x421e1b18388a0d7079c08e816ca0b70d8cabb505988e600d2809c10902c13e5628790f69ed311fc2734f5d87720ed40f6816e97bf032c5ef4d31881634c2765d5450ba13ace190872e9d571e1c9aa4e8186c2239a73fd1d1076539f67ca90c10996430a700c56f035e3804a8885d09c03172c2e684e9035e08aa2aec55d270a390a0d5c1ab0b9934c612a8cb11a6136263ce8c990ee134c609e83889a3700ec03e4cf38772337e090877099af1e7c8864cbb827a00d2658c36506ce00d264cc36b1931328606680cf0e5d32661b68034960b14742a7400380d2000a581c79f0ad60db43b8414182820e3a57fcd650bae35da57ecafd160617dc57f4b01960a17b45804a879136255a542c11902361dc253ac0cf2b1528ee1b683b483f7079431341f383f607ca418c221106128762b785cc93e71df473e4347881a192437182c30dae0d1c64c81b1131e0fd419087d903e24b121a3c6490dc60b0c36b86db01321bb42068775152e0d1c6488c990362263c1fa935b22ae4bc42f5913d143a2a1c51d8a8513e629d43c39382943b0d1c376840d0eea06c44c783f522ae17ac89e845b1439326616186490dc61b6c36b852520d6139a214c4270851324637188e2868f1034054834705e531862009457070d311e2b684e8977b2ef49ba4c45865e13b261cc6f1184b10548874bef80523aaa52fd05b1ed2133482c4a2f98d217646324a218c82508a501c77b0efe3a024f3c77b0f0234c24e1c1b10ba126260fa81c326e525d61e284010dd64b2a44ac0cd019610fa404c31d0561198623884c28a6b190435b4199aa7a1e920c9c3c5040a06640c9836906c628bc52f94770a6a16e612088088a6b47fc1ebc5d707a3178c66f43c98bae344a0ccc19306d20d8c517819914be19846084199912a2fba0c9c3c903260f441eb819929290f5e1eb949487a30f440cc8cd687a30f440d88cd687a310041e84193879228bc0c985350332202451783c9032614d40cc94710ef63094a3b453587ae175c2f18dff0ef616e43d441938792064c517853503322fc43208a2f131225d480949898c8225d4644466199124fcc6784199880206c40cc8d1b26e514d61eb840129be1dec3d4893f127a245c885950b29c50f5e20081b107a3459c1f98cf3070d0f260c98a2f079214d41eb866107a2175c4c48ca087a30f5c29a83c9080254fc2eb8641078a279c5e789c307a247f24f3c5e31442313c4f3824107a2513c5014a21a21224fc448941518ed19860c983d7145e14d43308c9118324fcc67c466187920f5c3308bf087af0f1420095150f3210dc970925d031e0f5a330ca2f03260f2429a86410cc222562ec8c730482202e8ff8cda8cc332244ba8c108a6b0f243308535292a175c2f18cdf221216e649f89012856365229ac3c5080219841e4953f19ae14d42ec8a2119b61e04884893d11d23d9c5708d910d4e376c1e88dd30abe057425585828a6b19046ea8cf1221224fc48094231b4d0f46306879710ad064e5178eb303260f442dc9087188e318429a82410bae280c3bd8ea28b73064c1e88a2f1d66100440585b9188a100444a87ab0bae24fc61989170de242745ded38d229d22563208975065655cc5de45b98b72324460c94a51cd116e644a85b9183d225632085b912ea325a405c8950bae357c61c8bea87a3064c7598a2f078a0f446f69087188e202c630c5d71d39311e2eb8c309017309429ac5d719450f460c98eb3145e0f444058535188b175c650933f185d14d62eb85e31806190419589750bae0f143f485350c1a4ff46348c4f091e1e04a6b4535878a1fa464c877f0f4a25144a4880d115a1cdc37686ef0a6a327a405c80b19223064621c2411023479c3ab88109017202c5f8cc1117df17645ff480b8c820cac405897584822042405c3c51016485c3768f5c90170f143f48c870efe1e944a28949101a22b439b86ed0dde323c29ac79528861f721e8ca2f03263acc29a85d718b635c41e88bec8a6b31646af8beb07a3090429a41939d6628bc1e2840103620f2450c83f307ee380420782b3013625d40c983d122fe24fca37887d197625fc62143d1997a311c7658e8104821dfc501419388020f145178eb303620f2450c83f3081e0fdc1598e01013625d42f18bef07a2202c8bf893d221646242f58192901731146588e7f0efe202a1e8c40103620fcc20783c9213a303420081b107ee0acc1e483d119092fbe5f88c611b122fbc4bf90f122fd2fc684e8c6307a22fc24bad0ad21ea431c60d8975192543d664889751831431e84e8c9707a2307a856cc591abe0f445f54eb3945e0f1420087771d661bac3de87e9215a175ca3885e3112a37ec60195051bf142b6a6f94eb19ae16e4843ce410bb2377a2dcd17f128a203449f89170c8242ac37887370d6e16e4ab4508392ce0e1a7f3c41508850d7e1af91ae912b35dc6b88d730de2443c8bf840f127e22541f84c399aae35846b28c390ef61bc48bf8d250e6e0b34a814f5d92be1cda330c3c5086e4b843304eb3880254fc0d883c922ce0fcc1fb83870632346c1e0917299633b2c1958d88945f28bc6588eb293d712444f54eb394be28b2652c5d71949297e1b183710ede0f1420081b1268e174430384e9003e297c92c4c7f98fe178c6484eafa8ee51f2755c019029a4faa746c609268d39ee37790ac9c9f) (ReplayFast.packedGroup 6 0x36da505c0171422178c505563b8bca179c6ed56398132025c04a83f92c6b1dbc2e853db8126025c9ed52c38126025c961402b803200acb1a563781e2471ab1ac34504d5462606a9188a01f0b44167900eac670fec09f53df8126025c9ef52bfa57e1b62a60c17920493dd62af94c09ee70da409f4f49812e02541b491589e8b3dcc7ba8f45059a3d227bac2cf05a23dd29fcc0d501a6026404b93f8a64b10149925631812e02541ff83f4ac5f025c04a935f87f60fd2920c097012a0ff49af4f85926649047d54f739e8e3dcc1698f848283095c0a047ed8dce1fb2b16c3ff05be0c4c1fb81e901c558ae324803105860dc485292b322b214940db84e6ac53025c04c92b2ac4f0b0c1ff80db05ea03dc8da56258812095c177412b86b604ac1bb5623892250a2b10c7750ebe1d743b986b1052e1a72784c3210dad2b3607d9084956713347844a8b95662b340998a8aac3f1a74358561d8212076c0b0561b8376523ab0cc5c72271585e07780ed1e41088e10e822306e958563ab8374ac2706c4a1c5247a48e547ab08c0f92c1f14642a851a3a3461972b06c5e715c13c8e18582fd1e45582e10e960985fa09d2b03c7752c0b126c7925603854a3b6aa47c0eb2a3e13d4a47560183b2404aa36c0ef28d957fe27a9038a21b1d7c3db910c8f731d8c3dc813eabfb1dd424d55fb8c3a4baa5a0c77524992c1e24d8edc96032e5c0988b4095db05b40178288957b177c6ed4a95957a2a540998aec95fb2bf45808b06abf31e741de519da33a4dd2acbc6e30c9e1b5a99fc42b2b2e4c1c42683fb0fd64cfaafbc3e12649480e1599202abeb02a417b55f38b1a4512af8c47f0b8a13baaf7c42b08c157b621b90ec846b08d4164540588861bb4a0255eb857e4562af4c6ed12dd4a7e00e929eabcf03b490855e58f4616d2af1c0fb042147468e88034a66714ac999516b8a56148c98641eb83d645aaaf0c5671ed11f1e032806700d63daa2c0c7850b021f1a521ca432855577e37886b88e5714ac39555dd8bce2592973c3c125cd285e28a8a16abb7039c03f55d982221ca429587de93c3146c26248ed913623b41cf87590b051cf64f0873c828f010c169814712c91cae190872a9647176459155d7821e0582909c52328a10cc69098330abab0c2447e55d388d6143425955d1807201f2ae7c0cb01be1542ae6c5192a1d572e26a85ca813b2fec04e8da0ab8f006cae355c983de05ca7f1c08f011a3f8a8e3c21f059a471aae3c031093d465e04782fb059a465aae2c66f043a09d2ae1c40d0dc64b2aae0c0fb03c2085a856c11d215956fe027814cab7b03ec10b55bb82e605c406595b98036021aadbc52108f2131aadac00d2b67004c8cd550d8dc25432ad8c5170e110e860338069074156be02682b0ab5b18242e655ab83da05caad3c3fb0b9a17442918473085254c2a40c0ed290201fa112c31f044956462828542ab1f017c135558d82622ffaac5c5dd17fd561e1fe838c8f871df437d87c2ab071dac2e685d109025442a0cc6f527024794480840f125a5062abbc537091a503e39a940f0cb955d637894d70a6a13c439a5571881e09b41da556f92162562997c403265d55ae201825f265d55a627285caaacf077420d8910a3cb41f48f29380aa8b0efc8c0532f877e4b9a488c0f10a12465a482c641120a2444997865ea37f46fc35b554180be4162a9fc615261145ee37392f0a2eb1e1c8ba917aaa670b1415e83c4a387077c04a81032385492e078924aa43b019490e55298d1a188a446c8dd111945ce0d2917300f9547e286846b0961545e22a844d0f794a6e0ed929aaa2b18bc582550d8c921b5aa83c70b0dad540e076807ea9ef193c85254ef83621dbc1f953238ed21d9c0d8934708024c8a138c2710cf1538e0d894df88020fcaa5cc6d109d14d561ab935493c327843d35487a12615f484c547d8eda1d941dc54779efa19cc7cd53a3a74601faa38c7e728914cbe8a7823905660bba996c3ff26592eb685282c317594296371932e90db0874436846c81b31e0c06c50038a0e400a7ddc3011f753e562f58f948283102c0a04b9d8bca42925c6cb9d1719036e1ff80da92cb03a44b250478fca411a843c3fd210d060608a8180a8df01a4a4352f783aa4bda9f4c09127d146f603391bca3ab19cc9e691d504ed51b6267803f00f9515e83883c4a89f01748b48148a08f1e3c3ed8321208d510e0278086a6f310249bc541f99f2178c67353eb8dda1cd29eac4090f794e1602e849ca7070d9c1c45363865651b4a355355825a461a5a7cb4f0bce339a99fc46126670c5492a50c581524312931c0dd01be1caa8fec095013217428fdc3b7051a0ef28f5c50f0b8252a28e8cc9919ad462604a809901a2498c9ff51798ece1da409340218802025404b80d101a64b1401050a9a152351c2f18d56a2e7214440a46978d2e1dc26cbd5590bba178c6cb50b7819a42da698c05d029927ce3cf95748b0f161c4f9426984d234c2886c70f0dad42a62eb94e8a0e310049ab4c578bc6315a7f5c79b221904fe04a809707ed018609f80609c1342a47f590709aeb35d46b14ca79c12329a82cc09920b145ae0f883f2a2af326447350f78a3a189a87ac5dd21e3177c6a14a1d835e2872473c56711cd431e18783150dad430e0659586a183103c88750ad83ce05ba7d2c0451f49)) (q (ReplayFast.packedGroup 6 0x19cc42156898a160c348ec53958d0a4e528fcc31523f149ae0c591cc9273467c39c482bad1a20ac9358fd312723f3c06f84cf1f9a188c34296891fad20ae9358fd3105614147e885091faa24e4af98fcead3f007c043569791ba1502415d26b1fa65a64b4b96551f860744b2681df03c63d0c7df8fcb011a0c24415569981de5a32b4bd68d0cde24e47e781d101be5a64260936f08e23f447e680912d2d5a66b2a8fc306125a62b4bc03f243924e649c9696ad3b132495e4939a4d63f4c28396551f8659340ef81e503c63d0c7df8fd51f9603bc2be893885530aa47a1569b873211b2935d26b2d195a660f18fcaad2f07847de526b81be032cb44926b1fad5a569b78fd0ad2303b4b46d64d1e850e9e1d38fcaad135a3c03281e103be07940f18fbd1f7e3f547e596551f923f0cb4682ab2d125a42b49c5950b615a4618687c1011a074406f88351272228c2bd857d0e0e3f3c33784c4ad1f145428b85111f9e3f54af98fd0ad1b037c065873105563f1c39992691fa55a2e14c8f42ad1303b47e3567781da59dab43c3012ced0a4e1498fc8ad0b03bc90e56838a52131ab40c03d2cd159fe1e68fc8acfb2374423567b820247cab3cc50508ce136ab3bc2971f8d0a6614c8fc8aceb3f1c9f2c2ab1f910eee7eb87330a1603c433782f901c215ec1dd8fbd00ce076413c8fc3062e3f149e988f10e061c1c35a87c11fa23f549f2912484f30764033839928f647648f691ef001e09e2a3dc009001651ea8adc73301e20be418e83191f863f14b2b8fc11eae456c1d543bb89760eeab39c08f044251929f2c4bb2ce63f5c2bd866f011e0be4066859b0c0a171c7de8fbf00ce074ca208fc7160a54447e986b30e6603c49f2544185f20c441898fc31f9608841cc884384f2210ca2050e98e6643a2b39cfd70a2a145c7e796718b1a3f5266fc11f19bd59be0b68fbca7670bec9d9511d8af615f488e4cd7863a3ba401781232cde1dc466b879b051159be017831d0d220e9c144566d83e21f6436892a2acd71ccc19956699f920a347e042a385463f020b0c8bf118245348cf8161001e09d2ac8c4cd0c5e3f4a905c3a315db141c282850b1f9e3f447eb86852b6d21e60c5920a896707bc0b743af843a0bf4078852b0a4a3f547e880910a0e01acb3184b31182475c8cf91d904e6076c0eb83911f7a21e47df400dacc601ac7e380f1007a01fc40988b9236600347e182fd043a484c1398fd7072214ac2928fd51fa24f24a8f81db03ae15ec7de93971f7d0036b318fc701e200f403f881d11ba204c45c8503001a19bcb2c8fd70a5614947ea8fd10122547c2bd857d1f7a062c57690ad075e3efc7e581d52b21003628180f1244a3f442928fd70e6600342a3543181f60e8c7a19663007a599288ec1751f7912ce235850d2a3e12cc88e8fd70ce60a747e1511d8af659a4a188fbd03c24472a18c57b0afa3f540cd91a18c6216b288ec0fb030e05bc85681732862006c7df8391062a0c8418d831f223a3f1c7e58fc51f863f4c0788221234159a62bd80df0a563f542be8fbd033605bcb33c01b22655996077807e85530aa47e45663899a13247a1927b1f991cbe18d85250da21cbc42f84e90fce00cca1d82c88be71f9ca1d43ab859a0cca038c3ab1f9100362668515124a489425b800d1fa217cc0388fd4abe30b0c01385232be10e9e1d38fc8acc345147e7470180d220d48cd88d30026137a16ec3e90f7e033c1f2831905ba11bc1a986b30e3e1cc43808fd69eb7023c7ad565f9f8a59761f68fbe800309dc8a591b3000221cab2bd21312414aee0098024a42703c418584cd142d469e17e8069233620cc8ca821b044223c41658fc50e060f941f686b307d2477a490cf4305470a8c7e443978002002c8d342498fb23de2038c50700e224848eb84b308c6004c23292131f9901c6291809900e20744180873301e2141c38187070d661efc95d84b323ae23642a3862b2a220e5c0188fbf03aa074c7e58fbd063a0ebc0718249040e05b295dc4632a21484e18087330a0e484ca8885c70d663efc0ea81d31f963ef4b2b8fc30ce61c0c95d8274acaf0ebc911c1891f91003600683010e6603c4283806b106a488c46e9656acb33f1c18080f1099a285c7e196592cb70a347e456599f8e1334399850701e23f0401e807f103a237492596578bbe151ab2ac29b1f91594e0f69293a52659460c78fc8aa6b0c843ec96411d6506260e892770312047c08e81731f7e075c0ea8fd51f9611440c188950c1a54d4109564f804a3f3ab26c2af1f91592e33984650a2a12e2341c6310b4119f6341867cac931e643f3843707fa1f74385925cac8f0e1c8c0805b0291410637383452c493f762c985890ee13f660a8912495430ffc5504afb95f60b441668fdc95f73f6416790409547129457d459f8b3e1dc2544ca8915462c7c0988b16954704b40978bcc95132aac5448133154540eeb23903b09f23f4ab23c4fd09e23f42ac8c2ff24394a2607792892b2159165729643826231ea975c60f25d54f6607393d8ab2313c4ac8402b80560bd28acc6370b692d0602c8b40968700442584aa1a2b207a41f84a9995322e440988b3c894b2a842528b42ac831db436783de8c4b18948c480e2ac7f2fd42f28b1a9b2736942f18d92ac7b178c6664dbf9b6a178c6d14db79b7e177c6d14a118f0a) (q (ReplayFast.packedGroup 6 0x47c0188ee90a22131c3ca867f0ee1144619f87bf03123f5c2888029004620ac0b280e301ca0a4c7e18069023a3efc046811f017615ec2cb8fd503ae170406288df0c050cfe0c48fd70a2200a4011882b02ca038c07282931f8601a408e8fbf011a047c05d8107067e3f3c2ce85970d0e3f522cec1891fae144426a8029004620ac0b280e301ca0a4c7e1811d1f7e048405d81070d264a8c7ea433f83123f5c1498fc30ce61a5a0c4c82b01723f2c1498fc3023a048408f80bb1dd2167c38086b303121dc436796411f8a0e44110919910ce478c15d41898b3e0594467872d0e623ba4415811d023e048405c8fcb0e0223247e880290046038c0728fbf0176041c1d88189087e110419f8fc7066a221c4288fab1faa167405e48cf9dd220ac08e811f024202e47e5870111923f4433792ff0d2e3f3a464c6cd0da206243b847018b3e059405c8fcb0242047c0188ee91d6619bc97f8fcf0d2e13a47e846978052008c415816501c603941498fc301761434b2683a32cc61ff47a1469380d20234343c1d70d0d167e01480231056059407180e501723f2c1498fc300d204747df808d0242047c05d810700623ba43ea87d90ee23f540eb859f1fa2143c343c0c510aa3eaa2cfc6cd119106263ea83b107bd05960b280b91f9620acb4c8fd32c9a3d0c0768fc708a649aa0b2c0b91f9605947e483a90311059628182931f8601a408e8fbf011a02ec00d80c51066476442a919f23ae167c7eb81650a4214647e78fd30ce64aec06789251e8606340434165823a3efc04680bb0a060a4c7e18069018a21542cf8fd723b2475c06780b91f96041c00d8fd11f563f54293851d1f9e3f4c33992251e86594c0b280868b3f041c34340b9823a3efc08380b90d2621542cf86878a5614941818fd48b3f1a4c42a80b90d2204747df81d5081e0a4c7e1808d0242047c05d802f10563ba42cf866f25fe3f3c4678fc50d0e1a5c35986d11faa3f4428985c10e01233e0ea80bb020e00c41108f5b1eae069c28688670b6e3f448f1883189de1acc15d46978d0e1b3c36887710ba2233a2cfc029004620ac071869310aa02e4348811d1f7e07541498fc30242047c08380310b3e20c44918fd10d2e4b348a14923823a3efc0ea869310aa041c2df81a6919f1f4c2ce8628906302e4348811d1f7e0a4c7e18031023e048401480231056038c2cf869310aa041c7ea83031f7e232434bc0690d661b444188fc48b3f3ba434b8fd50a26143c7e78fd12d065a842cf469790563ba44678fcf0a0e3f4c34b850d1fa11a5e34b854b2a2250d438587710b3a189a467c59b2d051a4e05c8691023a3efc0ea82931f8601a40468121023e02ec0188ee9018a1a4c7ea88cf0a0e14147e78fd10b364bfcadb48cf817204747df81d5011a02ec1498fc300d21a440628029004620ac281869b8746038a34bc7290e5a1b343e987708d273ba42898fcf25fe5152348c023005220ac072969901c6147c7e940b9823a3efc0ea840f05263f0c08f80bb020e008c014802f10563f5c34880e52d32038c7e9851b0a3a14647e78fd51fa219cc3e085c10172248c46795b112861acc3438fc481735a647e9851d1faa14647e885c10172215446f81a50bfe06ec3158a6e8d233f5c08e8fbf03aa0a4c7e18069011a02ec3498697018a476446f91d70d2215ec34d8fcf0ce61c26ad984b88d3715ec08e8fbf0b363f5449d85b70b8244947e84691823a3efc04680bb03aa0a4c7e180690d2e20cc47880310d363f54348867309863f3a348c7c1017656c435986908d371a5c01892e51f9e3f2434d818f2b911a6e1498fc30ce604747df808d017607547fa4697823e047428b85150a223f547e78fd10b2e56da349cfd705263f0c034811d006219bc349879b0f2a1a4434b850b0a2a3f4c9568fce8d2f1acc3378fd71f7e0754207808d017600c400d80231066031447888550e121f047ea869722d61eeca98469783aa041c41592cd0c511a4608e8fbf03aa103c1498fc300d2047c05d802f0d211a4e3378fd7023a3efc0ea840f05263f0c0348121023e02ec0178ee90ee2193c348c6871f8a088434882bb0d6a3f447ad80310a0613a2348c08d0176041c43b91e310aa20b40d385150a2216dc7e791611fa11a1ea2f82c8852701c4149446f853a137c7a142938242047c0178ee905120a4c7e782998d261a6c3b842939dd2048408f802f05120aa47eb811d1f7e02ec23782991e8659dc14981d71faa14747e984df852e5962149cee905520a647a18fd70a2a01ac046829309bd11beb458029004620ac07180e51dd2048408f802f05120aa47eb851500d604747df808d01760a4c23784dfad02464a237c029004620ac07181d71faa0e8c1f2d2552cb10a4e774882b02ee05cc3cd86810ee102ee17c83e51fae00bc05d82930d0e0a221d3c82b2536058c7ea857b279d0a4e05d82931f8e0bfc1d343e5ad0e02ea181cfab1fa10aa634886968187517c11683f88177008c0148fc306120bf47e58fc701763e2205ec7d92cda15bc31440bb9f860c2c7eb85251fa214a47e7846b0a563f5401183031f8a0bf47e383091f96030c05e80bb020e00c400d80292a4a0fb41f28fbf0b823eac429885911a6137c359846f1f820874400803d05515a8629286cd279550be0ee818907523f2a143c36b050e50ba421c30b0afa) (ReplayFast.packedGroup 6 0xb7441a88f7105a478cb2a8fc3053e3f241cc8fcb0722059c0128fd7034245e4018801b004600a44158ee9017a3f541818fc5054659547e1822103063f3c05c8fbd0afa074c05d80310f7e180c2db85c110623f42181c1831f9e02e47de8ee9105606848bc80251fae3f1c0b3829f072259547e183991f963f2405e8fd50afa00a401180e32d22074c05d808d00ce0b7441a88f7105a2144083803106061efc30185b70b823f4436884ee860732843688302817b00a401180e30062006c01794531ebe54d42259525222e02f41fb42dd81723ef4b2a8fc3053e0e647e583911f8e059c0128fd70342060c7e780310036008c014882b0a06144c28680e31faa3f443ec94530da20a8ea9283de853f3f1c0b381831f9e008c014882b053e3f1c14c8fcb2d2200947eb80b91f7a074c04681831f9e02ec08391ed0af615f47ea82498a56092214cc1672d220a640c18fcf004600a4415829f8a06141c34d4167ad2200947eb96551f8602e47de81d303063f3c05d8107006220ac070832106363f2c7e2839902ce0b740d385130a1a141c2db8fd51fa23f4c27787210c5e47da012d6551f8602e47de81d303063f3c05d86730a2a009414f8fc72d22167c1cc859d1f950a7e01280e103063f3cb2a8fc30ce602e47de81d3020e20ac18783131f8a3f2c11094410732210c2bd89350b3e3f54433969910a23f4c33a81a6804b060c7e796551f8619cc05c8fbd020e008c014882b004a0394b4c80e31fa6147428c8fd51f0a3f42012c1831f9e1454b2a8fc30ce602e47de81d3011a019c05d8833106a467c461859f053e3f1c15180251e86004c00284b902ba464a14fc0b91f7a59547e18fc903063f3c28a81d3017602340338833233e19cc14f945b1f81167e0c18fcf0a2a02e47de81d301760234b2a8fc30ce6452a2cbc1831f9e02e47de8107004600a441580e52d32038c7e9851d0a323f547d88fd08533060c7e780b91f7a02340e98107017647b42be8fd5237a05dc033883310d220b4428841f0532068a16ec1831f9e02e47de808d03a6041c05d91ed0afa3f548de817700ce20cc434882d10a24b1c904829983761104932418383060a643468fc2853302e47de80310532076c7ea852725410a6601880290046006c05c8fbd05320e647e580bb030619bc2cb859d072220ac7e4859f1f8e113ca9289271fa65a6421f80671eb63f141f68fbf024e02342b5919b106608744788fc105ba12fa2cfc1830b3e1a3c34a85290062006c0118029005e3ba488b84be8b3f02ecb488597030619bc7ad8fc501723ef414c83991f963f5c2cf91a7011a59722cfc1830d1219fc7eb80310036008c014802f1dd21ccc7e991172559167618983191f8e3f14b488f5a8b2f140c0c18299072202e47de80310036008c014802f10563ba4b478fd70d321a543478fc307323f2c19080e3222e482a263cfcb274e3f121fcc0b91f7a008c014882b07f102068a6881901010fe692981051f9648cc1cc8fc2830700c42608299072202e47de80bb020e00c401780e1019e140c29385210a360a247ea8fd11fa63f0c0ed80912d320e647e58fc907f222f40bb818309850fe6018857b09850a6605c8fbd0176041c01882990a06149c290851b1faa3f447e981db01225a648f6857b09860a642938fd501723ef428181db0a363f4cb4c80bb0a423f4404880671066467c337868d04ee3f0a14cc2991fa60e8c9104299806212fcb3896990062130433784bf0ad615ec05c8fbd0176041c77481db0a1247b4046947b1f7e3f0c091829885270a4c03f433faa060a4e00282728507040407141898a4e14847ea85c11fa1059e42991ef044205961cc8272817302e40b28fd706360c8408e811f07f1059605c81671f8e0c3c1888fc51f86059443381890cde3d5a0c4c16510ce02e40b38fc706223f0c1878fc50442593c05c80e1006213020b2c11d1f7e02e40b38fc7061e3f141888fc30442059407080bb020e00c48f188510576069c35986b50b6e13bc7e8416783123f3c0b38fc30172038401882830b2a131a0c4c1671f8659347a18065023a3efc05c831d1f960c5c7e29691019a041c4158515203606ec0c4844125b63f220c4d691238e59a20b3d69102ca02e4070811d1f7e023401881891faa145c0b38f4305463f3c2ce969105250a8eb4886730527529c151416782ca01a408e8fbf011a02ec8ec91d71066467c41581671f9e19cc012914b002600141c884b9232615ec0bb817282cf02e4070882b02ce165495c41678062059c25f41898062062428585151fa6167c7e74189ad22059408e8fbf011a02ec05c80e1006220ac0c48fcf0ce6452c1c892928313166c25f416581720384066811d1f7e048408f80bb0062008c01480b703ae07547ea8fcb227a59347c4831d1fae3d0c7e38fc302ca3f3c50b92132b222c147e941659dd2062205cc11d1f7e048408f80311dd205942cb8fcf0172075c7ea81898b36452426340b98052008c415816501c60e8c0c48fd72cf63f1c399850b01ca02e47e582931f8604747df808d067e469a2cfc59b25590cfe2cb8fcf067e3f4433785952b6d167633784c08b2f06247eb8029004620ac0b280e305263f0c05d8596867f06247eb8029004620ac0b280e305263f0c05d833f1f9e165e072964d07461446b318a171e850cfe19f81650242)))) (q (q (ReplayFast.packedGroup 6 0x49410a8fd70a56038c1d18125042a3f5c14181611faa0a7c0d781231f86060c7e780b91f7a019c05d80230052593499996631e863f1c41782a31182230c8cf881d067e056404142a383063f3cb3182151fae05847ea81af0a5600947df80312a3e09261ef8fd0842b04940b08fd5004600947df82151f8e496c7e981831f9e048c7e1829f01765934288421583063f3c0918fc302c23f540928023005259349288f4324263f4a092c1af02463f0c0c18fcf01723ef405d8125049208547eb867304f23f2c18983191f8e3f148ad8f571fa621bc46193cd2c963f4488d8fcc849303840d781231f8605847ea81831f9e02e47de8107016e5a64b488fd31f8e0fe418a830f02c63f5c7e288450ce624e210ac1af02463f0c05c8fbd0176041c190831b1f963f140ec8399249104960d781231f8605847ea80251f7e02e47de80bb020e171c7e88091024a08547eb83211f9607649154215824a00947df81611faa171c7e885b7035e048c7e181831f9e02e47de80bb0ce609e49e88fcb0d6a0c647e2412581c206bc0b08fd501723ef408380b72d325a447e98fc707f20c5418781631fae3f1441f88cb024906be0918fc302c23f540c18fcf105615ec0d796992d220a7c7e98fc701c218bc1fc8315061e18847eb8fc50ce61ce4a558124835f060c7e780b91f7a15ec0918fc302c23f540128fbf004600a415181d91f96593431882491e863f5c0d792511fa6484c7e3925508a629d40ce8fc8835f18c406680e11ef244e421781af04290a8e0918fc303063f3c16e8fcb05460c4c18c83211f8e3f147eb808f0442551a151c57b05460a0c1548fd6854702e47de82a302ba0b747e581831f9e019c05d91d9102e0c440918fc3004a3efc05d8f5b07da3f12188c4ab01065a32151c2dd1f9615ec0b08fd5054609247eb42dd83063f3c05c8fbd0af6048c7e1806701760e641518fd70506476440b91ef05ba12ac236829312423f0216ec0bb0246452c7e142a38546048c7e181831f9e02ec339914b0553060c7e781231f8619cc37681611faa00947df8031004600a4415808f012228cc7e28fd10a46171c27780e317be1b4c94742a382463f0c0b08fd5004a3efc0c18fcf006220ac07082a3011e02447e28fd10636171c2778fd70c521b4c339928f14650a8e0918fc301723ef403380bb23b247bc1518fd7063646647e242a383063f3c05d867304ed04960128fbf03063f3c2db85c712863f42091c123062e3f1404780bb06223f1cb4880b91f7a019c18e8fcb03b220d4469831f1fae03840b08fd5004a3efc0c18fcf024a15ec318845122723f442db8942824b59347a1812306223f1cb4880b91f7a0c747e581d9062e3f14047831f1fae038406681611faa00947df81831f9e02ec083882b117a05dc93386312cb206bc10b8fd3223e25a4310412382c23f540128fbf024a048c05c8fbd0176041c0118029005e20ac774829f05ba0a8c7eb82a9050614ac14480e3072247b40ec8fcb0fb2335c0db8bde85470a8c14e8f430306137c7e742dd8546060c7e782dd08de3f5a16ec0b91f7a0b740ad815d02c23f5414f80251f7e049409181831f9e019c05d8107004600a4017882b1dd20aa4141852b051223f406280e3102645341d387d90f3247eca188fc085bb5a2c0c18fcf01723ef42bd82a302c23f5414f80251f7e02ec083802f089e0b740ec8fcb0c6209241f280cf0ad606dc30f456b82c23f5431880251f7e0494091802f10563ba43eb87710d020a244b7967f042d0f962bd81831f9e09247eb802300520f92228c5232c31113e0b08fd5004a3efc01880911fa2112e29183df8b8e139a181c62b0a810b7603391bd106a472c1c888c3000e0a243378924854705847ea8023005249447e9429f804600a441580e52d32038c28e8fd282c305840b3d6551f8505861518fd7053e3f1c0128fbf03063f3c05c8fbd020e06b40b083131f960e6490f889d2535058614f8fc70202060c7e782a31fae19cc05c8fbd03b615f40128fbf0176008c41581672d32165c7e9839923863f2c7e48fd1089e24cc107817702c10a8e14f8fc701723ef40ed81831f9e15f40128fbf0176041c41583150d220a0c45e91ed02ee0e647e58453020206b41074283804a3efc0188282817b19cc05e429fad22059e05c8fbd03b6060c7e7857d004a3efc05d8031017a19cc7eb81670507023c0488fc51fa2149436881b709dd059e05c8fbd0176076c7e481831f9e15f40128fbf0246041c45e91ed02ee0e441cc87b11f9611441f182a52b0d02f698e95b5097100960c18fcf01723ef403380bb011a074cb2a8fc305063f1c05e96910cde00947ea857d0a2620d44618708804b00a41418fc702ce008c4159691053e038c0c18fcf004a0a6628383a2804b00947eb82991f961f6401482831f8e059c011882b2d220a7c07180b91f7a074c04681a100ce02ec0838031003620b44289525034e049c2db856b17bd0a661418fc72caa3f0c05c8fbd07320a62141c0251fae008c014882b062a1a44141829f804a3f5c05c8fbd03a602340c18fcf00ce02ec28185250a56147c41a8fd11faa3f4c461829e817b00947eb80b91f7a074c04681831f9e019c05d8fc72d220b7441a88c3017a1494295851f1fa23f547e9829f88d615f4b3184b0817b3f1cb4880b91f7a074c05d808d00ce) (q (ReplayFast.packedGroup 6 0x5a4405d8fcd007e133c90e8397012219bcb4a40bb838e3f1404b807b1fa6020c0008fcf00e659d4b2a8fc305fa59347a1969100ca20ac23880bb23b202447e88521274e038c7e5831b03120eec8a2418980023f3c0488fd10a42188a05dc1c71f8a025c03d8fd300023f3c0399675105602ec26093a701c612fc7e5831b077502ee8f7807b1fa6020c0008fcf2cea59547e196910a5214847eb8fd10e6602440c484c30cde02ec8d38fca831359347a180652cea5a4404196551f860bf40008fcf0a423f44048882d10a2149c7ea93c9110a01ec7e985291fae1ccc19a844101c2071c7e2882b0af608847e582310f7e10fc1c883ed04e63efc0078189034d08c6b3a96551f860bf4b48964d1e86019404180011f9e14847e88091106a228c03d8fd30a523f5c3999195059603840e38fc51dd21c1435985890b2608d2110d6752caa3f0c17e96912c9a3d0c032808300023f3c2908fd1012220d447b85271faa4f24442807b1fa614a47eb8733066a11043e086011f9218ac0ce8a74838f01ec7e9808300023f3cb3a96551f860bf4b268f432d22019404782211eb64f4c8ec866f241a205c05e8fcd08e24dbca2a8fd11fae1ad415d40bd807e133cb32407b824a00047e7851b00e659347a196752caa3f0cb48882b04f208c49d38fc5052619bc8918fcd007e02f4466881723de01ec0ac9198817b00047e7851b052619bc2608463017a3f447eb882b00e609e411893a71f8a008c774894b0b6e154495387470c663f540eb8fbf0c76071c0dc4293817a3f447eb80011f9e146c415807304f208c49d38fc50d6a59547e180832cea0bf47ab886f114648ec3814279817a3f4404880011f9e146c04180732cea59547e182fd2d2220ac13c8f5b0176131a13cd6752caa3f0c17e9691017a3f44048964d1e8601940418fd7263622140008fcf105619bc8918fcd007e464c0bb82928177020cb3a96551f860bf4b268f432d220194011882b2336452c00283910732464c05d8fbc84633f2c28d882b03b207747de8fd5256a166c89686330462189a05ec0011f9e4dbc337965500023f3cb3a80bd1f96020c7e182fd2d2245142bd82790b2a3ef205ec0011f9e11e428d808300e659d4b2a8fc32d2220ac9d38fc5255a4dbc33796730b2a57cc7de81db1fa9020e28180011f9e01cc415968f1fae020c7ea85090a1e3f4c7e891c526de1c4c9344083ad1e3f5c00093951f9d005e34291f08003008c41580010182005c041857b001b59440b74001804620ac05e839100023ef40c5816c8003000405e829f1f9659347a196752caa3f0c17e800d1fa601bcb4887fd1056076c7ea8fc92b220674a5841598722008c415817702b259ba05ec001001a3f4cb268f432cea5a44b2a8fc305fa01bc0928fd70ffa132c7e6827710de228c05e82a323aa3f4428c95cd0aa21acc96c42a382ee008c415857b02b60aa205ed6551f8600347e9806f2c9a3d0cb3a82fd04ee46cc409886f1146230c0009691024a3f5c011882b00f6001c25c857b01723ef40ed8fd50a3a44b47bc87310f7e1c1a000d6551f8600347e9806f2cea0bf4b268f432d22008c4158017010615ec0ba816f072205dc000406f8ce601ba041c0bd0a26020c7ea40bd801a3f4cb3a96551f860bf4b4880bd00dd020e0068fd30a3a59347a180832b22153a041c00d1fa659d4b2a8fc305fa59347a19691142e01ba00bc00d1fa6005c037c1251fad005e037866f2c9a3d0cb3a96551f863ef40068fd305fa5a444158a170a2a02f400b8f5b0af615f47e28fd50c5e14748958627274e08c2037cfbd2cea59547e182fd2c9a3d0cb48806500de3f5c3398515017a28cc8cd914b11fa00140ae887280df00340928fd2801b129cb3a96551f860bf4b268f432d2220ac909800d099a141c7eb87fd0cde0a8c7e280970636038c0378fbd05ba258c03288fd23b24874417881323de0014041815d04e50b760ec83171f950a8eb2a8fc32c9a3d0cb3a82fd0a0e5a4426687fd0cde484c7eb84a7001a008c1518fcb06420b7418b8fbd25c602547df81d710f23f5218bcee903a6076c7df8fd525320c463a0873f07ce1ef216ed6551f86088404785072c9a3d0c266967505fa5a440328023105623f48ec882f102647bc2bd808304e605dc0ae82a8854759547e18221011e141cb268f43099a59d417e969100ca008c41582a311fa4764417881323de15ec041827302ee0e64154c16f1f790a8e283964d1e861334b3a96551f860bf4b488023105607647de829f04e621bc8d988132a06020c003817702de15ec97a429f83b23ef41c8922285270c0431b91cd08820cd4398854c85073f24a1781db1f79092601f84cf251108564788706835f1334b3241838a5a133c81d928908ce59943778813115e136a05dc17702d900367e78fc301763f040068fd724265a3205dc2fd00d65a6428180231056595c7eb85250a563f447ea809108d6598c05d883311fa47648cf881323ae12c488e83910526248205dc0231056076c7de964d01763d0ca8f88c11186467c40e8083052605dc0c1400d8646038441583af001a3d0a0c1c39102d90586324866c824b040c3a181238a3e49a2082c471073502ee011882b0af602e60c5816e804b04148fc40238062060c7e780251f7e008c28185130a1a09247ea4023804600a441581611faa) (ReplayFast.packedGroup 6 0x4962383c63f236255bc80547058db61b5418d872c8e074fec39a41678dea059a380c63723a5145628a8afb1fb51ad6080821682f705740bd469b858e08da34cc71910991a5e02e916902991a565fa85e317e51a4e20081b123bd1a46158868f863a0a22343c6f529fd19d6212836926a1189e215856b8ad6544a0b0c6e102c1182e3f583fb2bdd05a630a81688c07090448088912c2a197a300c63d0ea24fdc36b45c780ce01940be44dd8a0a13d426e45b39c22178c72b459faa5636c42468dde8b3b1644ae4459b825a04c45ad45978f2a183c39187da8ad71fac23093330fb9153e02e92df0941145604d8afb207e0b4c824451181360b3c70440438072010c0228f7a8a074be425f44ef803a00bc0a444df819a52b2263cc650922319a25bc145027a117225aca99096a04bc0998ac0896b2bcc0968c8e88df03d4059446d8fee50b2227c6f1229d10be3ca87de87f306bc283949087cb016c02b81ce8237046c96443df87fe0b0cb15834727490f46371935a87870f6c9bc43bf8c96099403d43bb822e06e21d7c11703be06e20bdc12d02f656648bb43aba5f2130a12ac56f0ada09521d3c7f326e10e8e3bb8cb10ee10e5e36f86e306a50e2e30581aa867f1b8c16183ff05e90cd674b8e8f1d21098e0a28262862f1b9c12c92ae85bb051400442d58e161f72154c70f0e190a4e201932f00b65512145c3610786050c1c54235851608d490b877f0f0234043bc87e9086e1f72145c77b05163a5c3a88dbd248a52da11ac23505261dec3be86a71d350a4e3bd8ea305163a5c3bd86ed0ea236f4abb8dfe85171dec3be86a31d3509e6204825725cd09de2018361265e0efc145846084c7098c004423584ee0a4c388823504f237ca14fc5e31b2909e63f4877f0f0209e473a8d110c1a4ff213cc781053e09e415483d119e10aa630693e1215109e614f877f1ace081413c42a386565474ac48736853f1bb414f860d0efe1d443d5893f128a245c40686b70e6a13cc6f2429f8ef21c9414cc40f266d0a4e3bf877d0f02343c7428e730c1a4b849f0840f266e35ba146cd950507178c6d342799736179c6f242778efa1c6471e877d04eb178c6fb42359bda3a22118c231025e04c459f4231972a04b464942218132148c90041c78f6a1eec23041a7a0a640ac0bc8f9e834b077caf1418986d206249079359076e0ecc3c9829707f606920c4c407030606249ac83b3052e069623087f70b650626203818303ce047473f829708c21fdc2da41838fe2534414b846082eb022c17d82cf2329059e31f940e82b310241b3813d26b9032616a927106e902ee3bb93d481071bbc39a407b8dd219b203bc6ed2a1901ce371959705de1bb4a0b40718dc60b0c36d402383be421c08b90f8802714240ee88fc801f0c849d6400d880e4d0a005c109073221b2003c50901d613d42e081a510b22154469882509b2001c050400582221cb429286da8003059c7e4800105fa0aac7e34001800200140058fcf07462bb4284967080170a64000400986c6561a002c1672c9a3d0c0078fc1043a00040728009001a204c8d98273002621c49f28fc727663f1413a80051f7a002c1f6946f03a63efa009c00f1f8208740068813236609cc004800101ca59347a1806502b2002c47e400d801e3f0410e964d1e8600f400480051f7a000407280cf1dd201fc7e483a3020202f40d78fc71f9a3f3c006931708e2188c2bd85890cde254ca32920728f5003e1528fc8801b00040028fbd0746076c7ea964d1e86133c4c18fcc8017023c046965e8013000400481011f8d002600080e52c9a3d0c03280051f7a3f2c0ec800923b247bc42088fd1026033c0388fcd00163f0c1cc91ab22960cfc0b280130cde01dc00781af286e3f3c2bd9290801700147de8fcb03b259347a180650002039400488fd102601c47e68fc9051a00347e040099f9600147de80010192008c047809100163f147e880091f82089caa08fcd00e2204c8d981652cb63f0a038c0012c9a3d0c05e83a2801302447e88009000a3ef47e580012caa3f0c1cc846d10d646cc8a68813286e50c42bd966080df18c4228400d8002033c006401387460002006d4312a523f3a002c001020200140c48fc700e23f0c17e80050af601cc40988b92366003403d806f04ea004c25a407b800a15ec0398813117200347e380711f860bf48d980231fa6141c258801304e60e4493b8fc8801b01cc40980711f8600142bd964d1e8613347e9806f0b2200347ea4073804620ac039965102d901ce7e380711f8600142bd839100e616447ea407385fa59347a180010a260e8cb3181af067e001c97a886e80e3008c415965100e205b2006c51311720004b268f43096e13341d14005804620ac006400180023f3c05d80050a4e0a0c7ea400580023f3cb3a96551f8602ec0028fbd03b23f2c41581d31f7e025403981db1faa44f47eb807b1fa61ccc9d38fc505fa5a440e3881b11160eac7e482a51f8100160d3807b1fa6020c0008fcf00e659d4b2a8fc305fa59347a18023105605d41c881c7102646cc8cc827304ee3f14002866f012e56dc94880e31fa23f3418d81831fad071e0d3807b1fa600047e7964d1e8602f498b8fcc834f02ec0008fcf034e3ef40ed9670834f00040c4c5951f9d02ee03d8fd3010600047e796752caa3f0c17e964d1e86))) (q (ReplayFast.packedGroup 6 0x17646c8523b931e36442ec8da72aaa16c255bc133025e2ada91ac6552af11b1621b94f10d8a2132919d2410c124732917c49115b548ae3048a052a7229ca1e1c36307850ede85683b6a37b0d8c1ec93789d1b43f4852498f9b2e47e4200829f0c124c8c0d88e8d140a46f44c7429f8bae0a7a623c6092b5a311c2e7522789222daa218c615086148968a2869ca3f317948fc49858eee102c9b845a78e1618248bc91c724be1d9c4c283ed2b5910c620385a70ace4c1c21893e128e61e3c50e953f217a05b436193c50b41367e6cf8db08ad71e642b552238bc22db2910c5e31b41487e6d58d998bc6366205dc7e7017515ae505842d0ad5484e5058795253a165c392832114a1482e3769216a40f00bcaca52018bb2369a6cac2831b2a175c6c842838bb20a0a8fcc5e316d51f3e1ff87cea3ef1004a7789c2a3db1dbc4e151d587b2451a8e6ca0b07fa06c48e69347028a43e28e9c92d29e9370642686c507e9367e2f18d9e93d736cc4f58dc08287050c2da51d1941615bcab48034a39b00241b183fd03620f949a79258a38f18243b587650b961b348bc50e7940a439c36589b6a1fb282c87e51bd8ada3f0c8bc51ab8276420a8d3c71929ed45e630493a084c7098c8bc50839416420a8ccc4911a694656505824f12ce19547ed498192365624a7a472f81523f1a03bc2b300ed10bea89875d0ece1fac215842f0fc20fec3978980a32716c43cb815120d650928aac71922a945f637187bca2f3282c4db9347057e15ba8b5c1df0386083a65dca0b028a32ea66fccdf02dd428626590a09cf7190c73d51618542451a8adc465092d099613282f6a297447c10751438dde53d2523c401148d44e68d988132a0544ae1528008a2471df43778830a23f103437492caa23b02dc03e511b8fd255fa397c72f0b95445e1b188eea22318fc255865d26fa402a05dc6e7017543e63b7856f21d30b1c1fb50c580ba55923e7c6e305864d3c1fa87630eda0da40f887bd0f9e4292840c3ef0ee1189e1fd842b2a5e189a379d57d088514ce37985330e690b5621b82d4a0f713d448f5049812a41ea81fc48b18f540ee81d8fff01e23fca81dc0e901d642ea817c5212bc245127f2c18d2b753da61668fe494af295c6d945c58b8a148c7b45019812a44447ed83baa01f0ffc1f84ff58de238a25cdc77f17353fbe047808b01223fba7f1c49114a518a64f991d08c4318a43104fdb8ee215be2b7856d006918a631487e90fb93f5e2f38dde9fab142c39985469fa70404229835298471eec3da843729e2308c3ee4fd18f4e24fc48b8831059a1ae27e7c901122e50a427b941c9f9b01c429290a48a97152c3a74fcb8bca39aa7e4d4c11f2d3f1e1ff82c324693f1620494069d5b3aa47564e0782f21c4a5d5cbab170617847034fc38a4a52e27e0cac126224c0a4c3c097130d3efe04692269f7b366c6ed848f1c1936e606580df0aa917be2f785ed1b713ec68c593272a6d3eae2f385e316d93e162f18b1c9497292ca334f7b89c63b1254ec231153a04cc5614f5b8bce378a7abc5e71ba5292e2f28a4a9e87142c8744ee9a01e0002764d52526e51b7606a84e30b9e174489e876b0db93b1630385ce9d871f7499987de8e73023c17d91d88e471ce43914e9195da48bca8f4e8f87824e42744d3bf20f93a1631f94229d031e6430487249ceb140c34e4e73898216824d0c7531341391638c930c9bff177c5bf4ba38a4a139a5b9cdb50bca2dca57cc09305d9219e433844495472a8c5d185d717312a8e2f28dfe894b12945518b99025a325a54fcaf90bca2a7a5d0c5d71741053e018801f029d340668085db0bce351a721c05f256138061268259006937fe2ed8e449a5b176c7214d11888a229c454889112824d0259bcb370bae2cd2684d081171534065ae85d716b52c065cc85e3170d2b165628b01025e04b464a4ac595f22a7c0998ac4978b2f142f28e6e9757177c2f38baa977f2efc2f28e68860b0c24182908899e70874388816499af4404144831f2a193186a1a85ca97bf396c2f28bb28c3b18749db4b9b8f021dec684470f8f061c3a0b2c30902c92cfe20295f695f7142c925493b805e24ea57ac4072189064e32d819295db1434a544ac18a0e5a7211ac62b04690b563f382d49533065ca2140b983c202e20a0c3d902811cae3ec872a94df039cae84a178072576a4f6c1872b81261636f9506804300b401045878f46161a2cbc7e90b2d0ebe0e183ae92d31e5cafd496381163f8a4adc06b25ed252e1b68cf292871dfca63493b8036380249cc2031a5924d61b18c6092675554a34493180364062010c0190041249e3bb8e808b0f1dec2c349258c36532a491c51b0e0109be137901292431b5436d8529130923c61fd953091a703d498948cf81ea40ba464c05b22f9228e0e995d6913b0164239849e910f0c6c368932a910b1d9c498487383ba1f049f3486fa946436a433caf522fd216619386f90e6d15ae1e3856a908710343f6428185020a1439448418f3253cc1b48437248520c64f687a6904b1324412415b82b6055c8d7482f8eea5222415d2e1001e485a412c63f0ced1ff630494728faf0904a4147398e723b1437d8ec88e731bc437a8ec28e473b1c76786ef1d991c4e045806501ce52ea388c867104257744ad470f8c861bec33c470d8c2e06aa384c4010362) (q (ReplayFast.packedGroup 6 0x2d1e5a38cdb0bce2d225a3c5e50bc62d1a9f9c6fb184934163bf87811a09497692e8c6698c31d946304dfba7e631925cfcdfb170617645cf4dfb8bce176c6fd4d4f8c1250c25b3cd4f0bce2d9a6f6cded13cd50c61f58724a85f1dec3e24fd79fae2e52a16cba50b6150962f18ce8a84317942f18b829eaf3d5c5c44d199a3233d29fac78127e94b1e9638d5a9a33178c6714b4d99ea17942ee85d7169a346450c8d0c96c30ff42f28b610bae445c6b6541787b21ddc1b19147210e093c12e813b08ba2e92a07c48b1c29501e67a85e516994fee2eb8d0ca7eb0d5c9fa53f7a15a47ea630c76b0c1231848bc53e78bc6176460853e5881a20ba9eac0cf06a54b96b4192e50fb54f4e5428148a7a310f438b94709bd7178c6f553cf8bc6389a9c7c7f72231380e1b484012a152af655e8e029c9b39342ee938ea79b09841288034a79313849dbc5eb2b9509963748264a767102c9ab53ad8bce2cc26ffccbb1d1d2c0e3ba864916052e9e6ff8ba697772eec7314e3b8bb238ea9d3d16f15092cf659e85e718f94e96706950b1c1d4e86966935ca723356c2eb8d6ca6bb52345c7535b8bca178c5bf5355ac762e425ddc5e517754d0e72985e31c194d066d685e31b354cfe63e85e3191d2af62ee8abca6771bb4a3853339aba17945b15327868a036a98ed331148d39261e286550c51380e70185e31c912e9e5d385e51c9137fe2f08dfea0ff0fec212907e8e1b159c386531b8ed6172a98cc433086a038a1d4c361075205bc08a838881870da44bb83b701854c463d185b094035354500530da99a325a97bcd650bca2da268ecd1d1cb52a4eb068a92a5eb1e8c2d54e4d9c9a177c6ef4a039bda280a971cc930bc63202921c369084a490ca1c52db8412003a5d8cbb10bca395a96cc5e516754b362f29478a1df291c2f590eea593178c57252c78bc6352a68ec5e31c29342e6858d1ca5770da420094f3086e4ad685683bca56310dc52352afaaae172a956c40f148d4a8e21283c721d939d63cc84371cea2102950c94b1eb90a2e12e828a975b0ffc5d6515f87a6421c1b1915f049e0974860877702362e942d784b70c9e04ec9484ba582362e9294dc2b32bbd4a662b485aea52724f4885893f122e113cabd9374a5230d8c1fd915f07a609748b390872513045c0a452719b2e2f9c1028698a3ef4c142d850f99b5e178c6ce50c186c60f4c9bc4f61943216c269ec40f222d34ee37690c097cf2f9c5ab91f925d243e45f3d271243e36fc8fc8023251206c4200878122fe24fc48b8f611a7a3154a528be72522103c8fb83f509aa0acc16193211a754a468bf893d2216443c83e93750dda34e4a7b8d3a9ec324f488581b108023d842f593470ede548c4775289a5d22182938d21f0046008420083631b2a06c4938486190c234da938d11724d64dcc0f891cd032549ae0d8840106c6445c13181f126e549762f18c64a44b1354982522389ca1b52910c2b30dce1034a234adb8bc62b6a6dfc0231b7d47e6b1e8cce9b6748846d94699a3f21a6287cc02316e51c761958fe68e371c6c38e80e29ffb48949864953a5f2254a7d5c77d1a49189e1f086269d231e543134e75a32a4972727c3370686038a6d4cda10bce2dc25abcb570bce34ca3f1c7950e321f8a6d3c1e102e5369606780df041d308e3cc8c2298d717047484a8f951e31ac27a84f11ff131ae86884fd1ff92a3e7ff90e109f2434a4c7c5d91b7521862ec8d3290af31ac2ef8c648d8b09fca3143c38ed61dbc73a4023878610acb17802307c249aa1c6cab7151d008e4c783c30046393caae8da90c2a5532011c98f0786008c1058da903fa488a011c98f1b4a55644c78add1b661dfc1e1842f1b6610acb1783fb004608142b58c6716da4d54667434d89de0e3219dc34d067510be304842e804710ac43083d300450f0e6cb83c30d8a28546c885d91f56215c6d34a0b941643e24c3ca0b130d41265059048a033282c80c4fdb94163f6a2b7ca0b0add189e50586268c53282c31448c994162322761ca0b1d8538065058e0091e3282c47846dd94161b72764ca0b1d9124865058920a4d7282c99f482b941620aa12aca0b04a90efe50583be8443282c110411b9416046a22eca0b08b916be50585ae896f282c25b43a394160e8a154ca0b0551471650591c4a4d3282caa0402594160092007ca0b001d4996505962c9b13282c6c4464b9416192a312ca0b0c490cee505833aa4bf282caa1525b9416569a8e1ca0b23854966505933283e7282c0f95059941641628abca0b22ad09a650582688853282c2144cb1941632c264cca0b1931259e5058966a4ab282ca925253941654c2928ca0b2841492e5059254a493282c9d349df9416277a7c4ca0b1f110ce65058338a477282c98c4a5194162942915ca0b267548065059250a047282c811513d941644f2071ca0b01c500d650580348d8b365c36291f89b570a843a746c583fe1b126ccc40105d60e9c0c94985886e4b82362d1f907861b142008bef053e215e50586092646215a362c3c31b3247e43bb87e705d626140c943c3931e55644c783c30d332db42f38d908787263c69a923b08024b2c6d88dab0786319c90095c30d8a2fd4667824106560d5c9559483081e1a646d652019b2217649158da68787364420092cb07861bac9199200a47707fc91d52459b4e) (ReplayFast.packedGroup 6 0x226449f8917112224042bd942927ba46ac0c98b35266e178497488c0a357505400a4e479ab62faca0a8c5899171354a9f45bd8f021e9449f8891262216f4646917713a637642ef94531432391a2dec57b0b7923062078c9725c2322a2dec7810f4a24fc48093dd28520b2c49e8899122e2244460801580964ca4320878106ae45dc11f8c37074211a40868015100648342b285bd0a6a4c8418382b6a2bf0d143738b7ea22f3ea47344b099caa56a4584511586460accb124cd183263342841cc4d19ea310c5ed505b9442336a82bc35722ee4fd42ba9296956f39347a98abc871b2adc1c68b3099cf008c6da4b778c86450c3778bf5298e303a460cce718cd218e67b86f128d233fa123c24710c62302587c5e50bc62dda548c5e30bca2a42561cb0f15860d5c94b50318bc62ae27eac77727653f4e6aa85e31a891bf6377941d09e61cd2257c6430dfa12bc33b42718c861bfc1384b7f85de0bdc88095ae8b8f2c945db8cb316fd0ca699b844925d2171c209841106520b3499093e9229d2c86406890b0dde33c4a7a8b209ea7190c7d886ef22460acc33c832305da09b4ad748258dde2094041461d8c3a40c27a1d3e328c53ac61b191aa836700a40d948efac7223ba3f9d3ff2399098e9ff82628a971fcc2a54e9781e23f525d8c769176139ee20091169b870c4c7e9461d8f2e187259fc7f1167d24ee018893a8797008c6e1415b80ce056a0c1c3cb0305002e034800a90db01a44364e71a3fa496a71dc065274505d607481749a9f0d84b234d3d86023d0a476c09324c91e363c688ec87f313341fc451186461442003c1d7000d34863719626877f3d4c1df4d07aa5e497a678c7891cf509a6134943699cf28845218c7289af135c6b64cb38a6e440a629c7e928092efe65a8c53196630e462e4bb38fe650ea5d2c5db18ed18f61ff8bb2896f017496043c38ece0f0a16ec63d05ba1a9c25b83d926f205043b491e11762342225bc63d05ba050425b88e18416478225bc63d04f20b740a08b6085bb18f412b800906c649043bb87a311c20b7418bc13d096e0c5c2d848e18c7a1a9c13c90c111c116bea0d8ce6862f2e9418b85ae91c32d8498891e116b22d1c970840f11c12ece55094e696cb1e6c3b68b6519612ec63b78d4f2b592eae247848d15c118f6351863c96c351c4a104b51a4524e1231ec6a70c7924c649892cd1266527a498d35d1bb224cc71d471d960224cc657463d926218f47a8871d284124c631e83d90e3a24c468387a5127e24041b191471ece08e45d88bbf24e124c6a0b863d8f462d443ce8361050a0f041dc863d08064cbc4989647140708142da463d96a20d843ce83c1050a0ed41dc81ed081e1c743bb8b6102de4a8401881150c7a4d4c11c8bab1406445499b8d7e97573a5c5d54b518e3a33c45a89291040a2eca5a8cb5103263b0469092e91afd2d465b38d230bca2d449748bc29a4733ec5ef8b94987b1904a6b857310092f7e2f29337082a39b25dfca5327ba123c7324bb3878a2eaa5a7c6512af11c76678871d0f3a0d8414283c1076a103c5a78f5116024274a2f4b4f969e1c725b2c4bb0d392d861b0879d07820a141dc877702d639c492083fd21052d5693085670b5d2d3e1b0879d07820a141da83b903da49041fe914707522d361b0879d07820a141dc877702d639c44b3471d99e249c438e8b9b169a0f645a78b5520b6451c11c87a504162ce4949905729c92d561b18f6728e12d3e5cd83d906c6451c7b382390f4a24fc4808bbf27ba2f7a5a6c71d262116163e08584964f5694758471da4e233c4920915f16aa45fc49f89010e3a2d340c99491169d1c768bf8949115a1dec5b0819325262ecc2f28b270e3a2d925d9d17f129222b44a2880d1abe3064a44910296c345fc4a488ad16c230ec38e8d7c96ab2ecc67f8d230bca064c5aa4bb38f021e9449f8949120222b45d98193177e50aca468d6497671e043d28949115a396c61e85e51a7a2ecaa48d42b28f752445ed4e97aa5a50c2678ce9728f64bd25a5ccf10bca175c5a54cf199e2176c5a45405929222b44a2880d06565014a7a4e979d2e505e92094169d2f51ecaf24b61a13a30e42078b611ab534f62058e5b1b02175c1958d3d1d2d5246661950519fd523648d8c1ea9133f9c3998c24a8f70ff43bb86eb24f151e637894f4a8e32d1ca2f8b5918722c0211bc27f046d51be5848ad72a962c2aa34c5970c1229caa33d5611c95317e63f8c5f2a9632e29fac5e327ea2b9a69ecd3d08855096a128cfaa8cb06c49b954638c12484a821d04318fd46ae1ec83fd2356421a11bc2bf046d34263388d090bce176c6ea545fa8be2dee5bd8b92a8bf17942f38ddc9a1319c46845421a8423f5a99ad2e1266a485a683c77f0f02341a362c6f11d710c5e15f86c483df07bc0f687de814f029c18b41b5836a517c2e7876f03d5517e0da85d083670ffc018801b24be494c15e81b301c5516e01385cea8b307ac9b95453a93e53729fdd3fb19e94d6e9ad93549a0b1df4682471383b6145c3894e0b86c6542a006c6e50eea003263cce0b18f1511e67685e319fd51066618e398bc6330255fce39157d50c6a1b825d049e50c2477c40124aa23baa1bc40b25e60e3c0a28cb0a863102c65d8cb107112c065808f5b8bca3d6a5acd4590bca178c5ac48738a2e21ca1a6c3650699)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffc1948a1919910ca6743870d0362548214cc46507f1029e041945f0d564c440538299032617ca14cc0a70f02020c3d2893f112231fc8bb8a9b04e2505458487750dca515a138caaf2b523062053c0832622056414c827105ba1aac19480a70f021e944a488ad127e2dec2d787170bca395238bc9010bc61c5a2d7c5af1c451c5e72e8ddd1d0a36ba053c25707fe41043bb879712d2485c970871708760fa44ef8009014e135e9d3814886534ba405d8b2685330ffc1a293df010609c43bb80bb05d60a6493594948533392c93594b484e30ffc3c080830f4a24fc44887a318fe42c411c82478d4e203a0acc0831a9a178c6af40838f024c440ac827105ba0ca43d28945101a020c26b871d118230e44ff8bbb0bca450c5954083865209c416e8159048e1ba40418299118230e45dd8fb1222a448a460cbdf1181020e165878106521e9449e910b128a2034485827105ba0564123931116be0a645b380830bca175c5b18b5d0aeb489493e44d782b22d62138c159048e4c4413884d706521a8c3c087a5127a442c4a2880d127e224438e8931187227fc5dd85e50aea450c58b471da8421c746d293348e3b2e9c5c68c8b24f9135e3d18159048e096c35183ff101e2d8414cc3ff0dd21dd493c91e084632a741188af684e31e043d2893f112205641388ad318b24fb45ad42718bca2cbc546917682b3091c3c0931106521e944a2880d02b209c416e871d0532135c61c89ff0bae0f1450c8c3322863a6a26bd311048e0ca40ac827105ba1c7414c84d7078a28642eb8ea327e63a6238ec7a30dd24f6c4a38ab718720d8c38e4ab789ae4ba42eb926b1d4509c60ac8329048e09c414c86a30f021e9449e910b128a203449f8891126230e44ff857518be450c5ea457586ae45dcad48575252e2c424ffcc1f2286398a498c9ff22ee135cad485751585135e73693f31cbd0a660ac93112bca0a6497042718f460f8c0ac878106521e944a488ad127a442c4a2890b127e2244123825b0dd21a8c1ff8b7f064609c449890570f02135c4ffd043254a32f2498c7811fce398c7a98e6c89af3d4c62f42718f460ffc374893082b31e0419487a5127a442c49f8917048e4c4426b82dd0816097c0ac8271078a0efc6b28e0b1ab90efe20583631432175c6b7950b1aed09c61e28269a5c224e48a3415984be102c3c087a5127a442c4a2880d121624fc48b87a305961ba49ed89470b6a020c0ac82ab26c209a42399305215105660ac86e908160994b1280ab05660efc9b385d7260a35cca9b8d6e81071e046b28d6113f627f46ae9573213a52cc20e82711222020a4a3c6e9081624c63ba92790b69209629d808289af0ca4123931109ae20944a386a30f021e9449e910b128a203449f889113fe286449849ff9aca2fac6b089fb18b23574ab9909d29661074196835706ea3ec40418509232d251e26b83c4904b1e043d2893f11224c4441295551263175c62d95a915a9209626b878106521e9449f88912622209490b860d17d635844ff8c590dda0d5c1ba8fd12426190c6ae4825a1e2356226bc7a307c61e0419487a5127a442c4a2890b048e1dd4988825b0dd21a8c1ff8b7f0646135c41289311b063634482954928b924c67a995731b0d24162eb8d72904b1e041ff9279156d135e6b08f531ab90ca635582478652091c966824706521e045218698848f091c19487812622241416e840b09ae24c43d2893f127a245c88588251af6382c6c04931848e064a482c24706521e043d2893f112224140c9893125d232d4ad48b0a920b091c194931109af064caaa949e848f091c26b85b385ba0e4e3d186b0848f135c16e824707260ca42d988258bc638549f98e0c8b6702ec26bc247221224fc448832909ae274c8bb92d889af091c884893d221624fc448931107fe0ca441285b3176e135a412c7a30d4e203c11c91ff299d135e5df95a928dd091e1c993110652209416e85bd0f02535c69285e314861904884894507fe0b2c2bd84d7048e0d1437389051b461bec7de4247848e387461c8e18848f44244a2880d12161e049f98e2700961bbc7d880830cee087c1238ac0904b16f43c085e3148631922ded109127a1e042de44d78f02290c011439386524c444128947276a0b746bd87810f4a24f488589451216135c6c086fb0e1e4ef420783931cf64eec94b44d785ba35ec26b80bb1afd135e93e84d51a9654fc26b49478f021e9449f889112632b5cad48c5c904b0ca43c085e3148634ca407c3e322bd16f61ab8c3c86534c442de83290be70d8c4984329a62216f416e85f3104a44244a488ad0f46064c8e68d230f0234948848949115a251c407893f122e1cc459a93f3182e0ca457951cd8b6a391e99892e09a47348c61c948c966b3d6c5cc48259ab6064c5ac45f38b7a0b742f98b35221225149ae8e47104a4ba458048258f02535c406890b239a20949ad51cd8176167a2f9c5bd05ba4c4459a8e470be6394c5db93f31cb517ce8848945101a242c49f890108121ddc3c094d71442376c4128ddf068a1b9c48286fb0be6378a723cdad27e6339a5dbd55528a52cd63c08d5b0f4a24fc4808d43144234d2460cbc327e62eda2dec78126221e9449f8949112222b42de8e471182323460a917713a60f1459a941b1cb52cd65278797242e1fa4a02922b1cad23063c087a5127a) (ReplayFast.packedGroup 6 0x14be4b58f6a896f14c429743d588061ddc1e983d5096e500c1c787690eda013c0cb93d2896f0a9c1eac3d508061ddc58584b695b72b6c56e44b7962e23841e983d508062c4458f932f069a12dc34881610d612c7e12f849b0d322c4458f88e10eee16c43d68b2109860d8c97c4b2187a621ba58fc63711c216b2588c8e116212c5e1e99160962b21bc34c4b13ad0a48740738ffe96231aa42d846918fe21aa43484b0d87a6451a585c7f526e12c2684984cd212d2b5600286d6813f3eb404f8fb495a72b0c89380050caa08aa561c6d70db2026487e4ab783220e3a54dc7470c7648c21eaca9b07aa1abc2d84365a8060d943484a9b87aa1abc10585aa952741bc7f482d121110f765498a9a87ab0f743d183d50b6116ce018801f0291140e344850287ab0f542d99146955f1ddc92083631fb516ce12f85b307b92a761b0821895373e0c7bf84c91f012a4e54984cf099a427a549d0a121452a4601d80390001277e7c884c91f2514c629889de951b133c265905c8d231a4423049478de21c0a437c86f128e49b47cf4a49843a1c44b044a43a72647c4a3943dd87ba430494849ff8d5a008a4efcdc71b9d0f761ee85a9149525a64b485e5174125a66968b9687bb2e140ca83dc928f524c2648f9884330e1c1c4805b043124ce247855b234512de25b838e8a5f14bc6e64931a9921e9a488cbaf163d24160d88ec514a1230646085e71645230658e85db1805218e2f18bea907710dc74045afa73e11746c4433989c24edca2e4083804631c200ac083002a507a041c3390106169400a8b470b5e0ce400a944107ae20ec35588630bc633a45ec832b2ae6448ca23946919c9218e00a83390b5e51041eb883b19de33ec5ed877f0656448c431883090771dd4374840d05d649e45cd94470f4e2514485880d1076178c66e8ce90d4633346788ce49077336c67d83bf199d16be2d780151a3116be04183390b4a16ba1ebc3d720bd203e18f87dc8b5f00542d785e319ba1dfc5218ccc8b5f336c677877f29ae123466745618472204219ccabf002b005419c808303fe517a19cc339002a16bc2f18339802a519a179c09701260bd2015c6e7012e024c01582f2802b0ce42b080148b8f24146b0459b891a46622b0c5a501050ce68f083c523c2020c0a0833887930d8c499433998f20ffc2cd86ab23fe08e437485608653350c2eb8d4685df4b0c19c95f501c5005600a883b05de0f243c083290f4e25144068b6128421fa440786990bca178c59085c711822c7200ac6ab002923063ca9404802b0bbc00a878101064e84692823923a920ee00a91bd01050bbe17783c88e3b097c8ea43c987921aee1e291e087930f248f04307a65214d499083072abd0f260418141002b1aec97a80150f020ca41e4942116c21c7440785e50bc6558c58e480f8d32342430487e90f4e25144068b7726b61e5494e94050dda50045ff471d96c21fa438bc7750dd24cf235dc2ef25e915863518e4d157a15849018fb08b7b178c602456381de01f22b0cabd22463932208cb89172212ac5b643c98d56005215bc3c9166d005619480830d7628040bb8015274104ae1598fb0802b1e043d3893f112245dc8ff8047127a22641ab83a1122e1904a6b93290ac6567c11f85bd186e179c09585db002a158499b8801082221d446682b7229e2924990470da99e323235dc2ef0b361aec2cd808302ee2ce45ce85628b37342c0dd808302ee31e42b1c7811a4a535c02587a7127e245c9948641127a2264448835722ee08fc61b85bd074246ac2b0856310750f262f38ba4877f1bc4a00432996b209c4177c1ff010509c687a8d590bc63522134ca911525091e97f85a083332a342cd8ad282b31d9c39240838106507c0418b4701064c440ac82dd048e09c4177832904be09a40cc893f128a24f448b880d22160f2450c83bf1af2175c689871729e90f26a3d8cfa8653020c17793110652091a177c2712622056412382dd0106095c1348199127e245c1e482570dd2102c50c914705560bbc15983d719f654dc67b43c984d20664a9e8a190792175c6898d0d2526345a1e4ccfb19ea4a4c67f43bf877e330a138d31102b2091c13880830d560ca2138c77705d50566041931102b209c4386871d0f5625144a4880d115a286472383c928f6175c5ee94791a2d0f261e48cfa8653064c194471d9986175c50c8cc48e2f344c3778d0e8e1b05641e242718d564c4404181590f5624fc480824721063344a15832882b31e8c1f1808307fe1eac4a2890b02b2091c138877504b61ba4351927916fe0c8ca12953d1ea655cc6944271848e4c44041815904e20ca650c93fa84e31eac49f890124e250ac82d424781062afa0acc7ab127e24041ff87a30d56091c11c93dd1a31029e17f89108107029c041945e814f056404180a70f021e9449e910b26220ca413882dd0e1a097c38b83c48e1b1e043d2893d2216251440683c5032630ec75d871d241653d2138c32902b2020c05387810f4a2524456893d221624fc448931118fe09c4a0a8b09078a1a8c723870d2b522c345898fa916290ca6194825705ba4c440ac8083014e1e043d2893d221617cc38bc2690e1a178c38b471d9d763ad47d48ebe8e2f387c70b8fa91c451c3673291171cb917cea3385e30b5f177470243298f02020c3d2893f112231fc8bb81292622)) (q (ReplayFast.packedGroup 6 0x241fe864906c609ec57f8b7916fe2e14a7a892b22164a945aa8d26970b013c24183db03d61a8c36782c704be00241fe864906c609ec1ec8aff16f22dfc5fd8c3f17c63ea44ac880d2802302a5bfc05d0dda1bd47aa9059027a09da5bcc04f09060f6c1ec81eb0d461b3c12f82c700120ff4324836304f62bfc69f8d850f061bd45bc83371ae92de6004805d06c60ff45bc8b7b881e4a241f94b798e0614dc6a84aff80ba54f43d38945129220344568b7915fe2dec82c8f550dda53d48c84b7b86c60ff408b933107e52bfe02e962916f600d42d98b1715fd2dee09e92f696f354f43d3893d221625144068b7916f653d49528bd728022f625bdd53d16f21e9c4a488ad00ba0d8c1fe86ed0dea3d5482c813d022e0fcc20784430656305c2f28b2496f301741b183fd2c522de4887840f07e6045c01a85b3162e42a25bcc05d0dda1bd47aa9059027a4cca1c0c41507012ddeb1b873696ab2d544c08be296ab105474447f39cc2178c70d463da6b61bd4a10433786c60ff40d894590fe50b1e1b1804f04ae0b0c06d83370c7909ee34d82c704f619fa5a9d06b26e607b41f94b4baa7a1e9c49e910b26b650845ac8fa9168d2cd600a879b9cb2178c7094653a4d628b211bc653046d19fe1f8843f0b430fc40f483f68ad3358c2f18d5087a737bc2f18e3484ff490465d864f04fd07ae24183db03d61ac2070c0e105110c5e7fa8e2083d70f4c12b8009090607ac1e9825707b605141be83d90eee490418b43d38b4207ac241804f0ad20f6c1ec813d028a0df43bb80150b62064c5aa83d28ad315a42d0d12b090515a60f5848306fa0e0c1ed83d905360514327877724821a6ca16451581c22c545bc44ef8a2a05e47a2427f84fe1a6a0f5c483054a0024241829b16ee013c1ed83d903d50e065a985e719d507ae2d884ef07020df43bb92410ad22cdc5a581eb0036045ca2c8b3483d71e6c5bd876b0b4207ac302867e96f71e6c3b8937f0ace498c33f4b4b86fa16c43cd87770c9e1dc49bf85670dda292c6808b4b184a2c025bbc48307b60f642da4b6f96da489c5b74b6795ba48bc56f422b8cae08aa241c3fd09052d96356849a96c333ac99b8cc096bf13549b6422ba1fa08ac04b8ac2964f1a4c51649899bee53146fa448386c6421c241804f13122c9a5adc1ff0b612c9e241924106c650c49bc83c5164737cc58bc1b10ada13942e84b1581c24daa50ac36303860fca3d0c63f0cee4df432f44bb8d1217747568ea909762c9a344c689225e454a19ac3350bae394c72d86f51cad1d1e35485aa87f315ec1fc46cf84be0582360c0cd019e1cb2115c11121fa1b3c36080d304550d4e18a83528e831d048b846899cda42bc7344483a3c2120c1b187772482285475892f90d1216942d487a0890728548f084830e3a451c3bb82a709361d1c58a4483942a47842d49147054e285438e91e1237a2c349208eb106c6013c3bb86b10ca2126c01880331646120c58b863b2b9e1bac272867e964715bc33f95cf162f126c58a4a9d89ca120a54dca9b153a3962586c25d27852ade00a87231d8e36149528d26953b122c2478e12953712342478de0942b013c1b1914704ba28540f5914704ba421c0a494271a1128561b1908725124dca4a9cdf119ba10546a245938b12164c4a94a0f802a292a4b6c01517091b1607093d48d234dcc06f81eb1ce51a0e06e80cb06a519fe0dc93728ad341ac94083f28a631e5c38f896c89771bd47534457881e4e84a10935b23ca2c02201d3f90c5108ae32a8ac304561cb21eac6ef0d890f4e6818e94871f175c68a43899d96173213bce1b0bce2ee20a0cd1f1cd5046e7508e6a809f050408d83d508060f4c10685a5210a021c027838e82830f4c8f081fd0236100c55b411b8236081408d814104ee3d44149c6af0b6909de0a08279028255ac0a083d50f3e0f4c1b08293265e1ddc95b8277005a031c06a8555071221bc50785e314290e263cf8291251a0ee213bc14106c20f543cf811b07a61ddc7a8943113e619542da87f10a6209da0a0c11b040a49041c4811b02820e2408d83d3080650c412b83410066115a1c4d18f07121abc08d81fd0b690e2608d840307a60d8c1c48145027a0e1c92083d50eee12ec3c890bd204615a43b886550dd512ee3bb86b1253250c222bc6910b690dfe7e4904c86cf12342478bfe86cb12342478dd68237046c99783d50f3e0f4c1b091e1195a100c1058a9c8237100c1e991e106ce082c0fc820d023649043bb83d506ca095c54d92910dbe0aa422b4367869e046e58691e107a60f542019241041607e45ad811b07121dbc3b483670d060f542d1825f12ce12ec358411ba3c22c5c9208b0d00b6100c1e9820b03f22d6c1ea85a304be093c08d86b10f360dfa1b2d24128061da43b78403071e1fdc1b291ad06ff1a0c3bb8b5f00b60dfc127867f16452d7e34682b086cb100c1b24b5d830a16820a1c14316c92d6e8d6938302d92cde33f8fdc966b1e6c0a4811b27a6045433f85a092431924370892096473fac94c803496434dbca2a8f548e0b51443824b1fa92e40cc26590369623144c2848fb29617133c26690be8e8f1d1c31d4ab7959a2ada1eac3d5040a0f54584c1fd0b592a3668a85d719f9297e85683b292d745148f88f54911b2c247be452f94be2a342974545911a1512298c6eb2a2d) (q (ReplayFast.packedGroup 6 0x2ee025827903d602ec1c9804b04ae092c8a3804f009609e400a86cf03d610243bb82ab06fa09945a893671eaa1f2c417424b8096095c004404b8096097c716824a84eb00f40d7417f9fee3fa47ef817f1e95092e025825f009e005432486cf03d61ddc1fe8363228e1c74004829b00ba1a6c8b4944f25de41647aa87d5142908f6774900c83db0f642d84145a452092a025c04b0d4e08f40a28935028a07b41fe823d04ea1e7c843914706c2459c08b924104ba093c01a8777287a0e0498291e084eb05140f6836107fa08f48a3824f04ba08e402596490b0e0e0ca2985870f4a24fc49e891722160e0c9a18d1d04ea178c52782dd1ca90e0e3d2893f120234949c08e170bc639721a6c47d16b909de4318be882d7297c1f94145847a07b413b814507060d3412e824f06c21ddc3cf8403077219540b5924112cd0d361a6931085530aa436b435f8ade2a721a6c14506be0e140f68f51069a012a1c1c29102890d7e11e90868673122c2478b7c866b2b0c04b90fd244600d213bc04b03da08f4b2441ed8096013c3bb81eb002a1c2c3f386df028a36ac1fe863b04ed051611e914681b34794ab880d88277490458b94308097012c1b0823d02763d4420592f3028a1e7414294af076a07b41d49241169905160258361047a04ec979824f04723a3c0a2813d08163d440278777248237fc1af838303261a4c19c8945101a56849c8918d066a53d21c1d0fd162e18a42c387a5127e514c4809381036d0d7e3cc94f929e610dc91a93f6867345fc8c58eb885bb15bc19c4275a74a34720dbd4e10bae09d209dc04b06c208f409d81b7050a52bc1fe8218836f06dc09d804b06c208f41fe9147210e353c11c811708ae0fca0dbc23d009604ec1fe884129e606dc6a742c784da0a2e31f86788277012c1b0823d0eee0a2c92083fd228e421c758824f02760b1c1af879d278e0a1487682dd08ba4be480c8a0b081e1a74376910f15450d7e027823d00960a2c843813b058e451c127823924823ac41fe83610eee0d7c56383810566195431485870f4a24fc43e8d01118243fc5cf435f80960a2c920823d228e421c09d82c704720d843bb835f0f3e16948ca8ba716723eac5d4435f8b0e4e843d2893f12024e049ad42c7a28e0ff492083610eee39d2121c6f529e9012e0f5804f002a1ddc1b19241047a0b1ca18914704f63d9c127824304ba0cdc1fe80150096514a163c04f03d608f48a3824f002a090c920825d066e3422121c04f04ee005211ec3c1009e00543d1877707fa09dc1d381eb04ee0b1c919912b28a60b1c0f583fd04ee0f641b19241009e0e0c025d0a907ae50cc3c09109128a24f44a4880d115a0eec02585d70bc6300c51489891bca37dc513916d048608f4aa994f50ab618fc031885908261bdc402848906bd012e8848949115a24f44748945101a1e04a708063298a012c29885d917fe2b846e98a23143e554ca7a910322da05742af84132d12160c45a84ab22b514c66088dd509f6440a1ddc7e90f2e14c42ea8a50870749040a2813d21fa0e0c1b187770f2a1c6413f92f905364a3a19bc609284e4742163c1eb04ee1fa41ec8d090c1245548c94277a482478413b8b23286109ee32a87950e324be4148928e84ef44ac8f081eb0eee49041fe8363028a04f487e8df3264606c4505877083d7120c1ed8277058e013c00a92410ca609dc12b800907fa07ac373834505ee01541638337077646d4650854a84ef07ac35581eb04f609dc1e2877709060f6c0278d99166909de027877704f60ff40f586df26ae09da28ad40f07950d363bb83a723c109ee027848307b207ac1ed82a504f60eec004836307fa16cc1a68515070213a48fb43bb89060f6c02783d903d609ec4b64381a3be0e041dd43c987ee16841dd438181ba0b242d043378d4e07aa13dc3fd0eee0e9c2da4277866e37ca0f5c5c709060f6c027827b002a07ac6c58ecf1a5e1c8c61a41eb83d615a4920804f04f6005424183db0b8e1c8c13b8ec71ba20e04624926b1d490e0600a8ecd29ea24bc752890f079233c4741427784f6013c00a848307b607ac9208653009e120c1ed827b0ad207ac2e380150e4609dc1c0840f082a39ec5464381809e00541ed89c284ef00546938ab7187e105494241eb83d609ec027801509060f6c5e241eb8ad207ac12f800906c60ff4027827b09060f641ed85c70702017400a928907e60fdc20782b304ee41f44aa895d122e22b4a9b941b1a550e0613d804f002a120c1ed8569070207ac12f800909060f642d983fd04f6013c1ed85c70ad20d8c5a982ab15fe01ec132876b0eca015494486910b612bfe00a872304ee270e3c1907d0e06256440694f517f614dc6054277802a09da2e3c6a303d515a6027848304f600541ed856884f7013c24183db15fe09ec7e58bc1066e046a13dcaff03d6097c004804f07fa19241b1827b0d9e120c1ec85c713862d5419b900696ab01745bd93369387013c24183d903d61b3c12f83fd0c920d8c13d8aff13860cdca1949c3801201741b183fd13862dec88749c3801201743768f5522d241622e3c05d2c5245a482c803508ea16cc4e185c695ff07ac367825f0012017402783fd0c920d8c13d82c72c521a8c24183db07b22bfc5aa916920b200d423a8e6f0b66270c6634b55809e120c1ed83d903d61a8c367825f058e) (ReplayFast.packedGroup 6 0xb3413f800c859b47840f586ab080504ee8f081eb001a04ec21b86ab059a07ac09d86ab001a10dc1b486490eea239c3d58945101a2d64a108b010c7a0d82201c5a5059904ee00681eb08061aac0b091690c921b843ba836908261e644c2813a88270b341b488e71b4a1c12201c00d06d205848b481eb0eea1aac1e69351059a1e6409dce8102750b362c387a5128a20345ac94210d322c049ad94fd0c7a14dca7a8b1d0bca24420b5c79f02d509fe41d8d0883d709fc00681eb059a1fac216879912de0c541a786a32bb10b3616686ab04fe07ac1918205080510269e78e6c880739342f99573194d0f26a2f94212ae62c02116c36907f6109454b822d02d50b360f5834105990eee2e8953b0b990b360f5827f001a0da42128a972872546c116802f078e4da40f388e11cfd07ae00682cd080e07ac37482f7038a50e20f5c1eb04fe0f1416643a9947612cc1d942cda3c207ae00681eb084a0f1c0e3427f801a09fc1668385ac2637ca166d1e104ff1b840f5c77508d900360068abf04fe0f240068abf001a0ea41eb400d877637cc006827f03d600543748af5081a06c4ac1807b218a127423a8e70801b00241dd81eb04fe1a8c00a800d0f021e9c49f89451122245c4068c79216239342f98abd22463ec41c282cd03090e168918fb10dfa0e120f5c40908060584b1486e104fe1dd4a5f9169080251140d890c503d5100e37083bb0f4609fc355840308171fe43ba94448807100c204c3bb1be5100e13f87750dc2101c0b081b1162e4314a8b88ee87fb32146598c7087b30f642ec83db8bae2ffa1ecd3e718050eee13f83bb0793081400a43bb84fe1dd437083bb0783100493c43bb8dc209fc3ba938f0d560ea4a1987810f4a24f488590a9195e3ea435181b687531b8413f87752c5205849c7840103622c5c93c90c514160e2c7644393990e12ac6334387a13a495c5da427f8d5609fa1c0c009140109fe8f0942104fe18ac1c080090f460e1c68485b714022c045a3945f0d321dec8bf90ab213a1bc41ab893f128a24f420d841d122e203444c820b069614cc39a83a10a7e2224a42438784fe10bc6844385859a30121c0d1e10dc21dd4236827f802a058413f83379a42016419f427f8d461aac19b942104fe1da41c08bb123c10e063d58b5923c219c4629891084ff09fc19bcb4b160109fe13f91e08653397c71984ab1b6109fe00a8161090a09fc1c38009002a058424286e10c921e8c1c2827f0f562514406893f112252fc66b96290eea0cdc9cc921725c216942b386ed081e0ca4a7a8b6117fe2f2cad48aa8866f00543d185b11a120cdc04282b1218e44a213fd4210702485c376895f04fd0e0668287a5128a23141c043879bbe17945c143858f4606741f143818d3214dc26885e30bce1042177cc0109562fca13fd4012c7e53d45ab427b8d0a44947aa426fa2fe24f48858d0928be4abc9ad425f8fee1ef212ec1db04dd04ee3708649027508be903822e84af192c7ed424f8e325432125d6290431091e0659526846f193c7fe42198e421c7c07141eba3a21f3419a41858bbe562a02ac6e705dd012e3b586d48013015492083fd06c600241e0879d050a52bc8c092e7022a2d340c2400980aa1aa40f5821906c6490402a87770b622d3c123804b0496095c11b8cbb0011092e3bb805506c607ac10c85b1169e4904123804b2862093c004827f04960f12127d241054a50c2123c1eb043216c439381eb043216c43bb83630ace015483585b50f2a485c3068246843301543ca836307fa49043bb83d9237a3ac47b38b0d228e421c019865104f62abc1c04185830a3d720a2ce7d1616277a09ec567273104ee0a2866c8097012c4b440bba5fa1f8202ac77700aa02ec9208363228e421ca1893791ece093c12e813d0276097c24182190b46392212fc13b017601548a3825f04720d8c7b39379248250c43bb95930d5e0a9c1c285a3246a0f121c2c78f14fe4be43f285ad120a126c0119433036e514c43793810a5a44b448087db125a4faa09dc04b00aa0d8c9bc9147049e02ec59380bb00aa012c09d8a2c870718747ee437da08e1ca21a6c0c7010d0b76357896084331e4c1488f5c8177478405d804b00aa0ff48a384830432292a05dc055228e0974920824f06fa15bc12f908706c61ddc05d93990f2e185416e84d7069a196216ec6150f2e09741b192410eee509c8ca40bb86fa01548a3825d04be093c05d86af0f1e290c153849b00462abc63082dc86fb0df41c1805507fa451c05d848323c208662d48218870701548439147049e09741b1937907fa0e0405d83c904be1ddc3578a43054e126c01182dd0f1e1f942d493d30d921ef21bec0bb0b4647821b0d4f511810d7e54d89ea84331e4c1b0821919590b762a6886e84f314943ed426586be00d20a1c2890d1e203a02ac3c103d60f6c025805502862584125c93925c107b636b86d90caa139a0a1c3db0177012c525405587b607b2025c04b04963f142048257070e013c13c80150dc607ac05d864f0f2a1c649ed87a300aa0a5c7fe9217028501560258257009e09e400a86e301761a8c9ed81eb0d4e2f9c204824b070e3f1438c8e450c9e1e5417b9611113a015465884790d3a0a74437424b8096013c13c80150dc607ac05d87192b2e391432787950e320a6c7fe928f224a40bc30a8a370fc5)))) (q (q (ReplayFast.packedGroup 6 0xe2e9a7876d00e1057e1c59464816322645f0844680af015c05880f91f4e057c2a948b181d21ce244ecfdb28a1226628284f112992226457844690e720f445c857d0a262d0c0894863a40e08a2420ce1519c610546a5482583c6079498343cb80460f2c0b08da2901f29d48f44803819a4b3a3f3caa7156a2b5ca528ad88fc7131426180cf2d3d1f368b290208e230bf438847cb83c21b223d2d39323e21f6a397c1d924391c9e28f947287531e6421683a927c11c4638890348d231d9c348471f805e006c135471da126144c84c4719830616c2382c231094a1bd425a437d86fa51ca04fcfb9013e133426790ea8def1b849c746dd8c8648e21dbc369076e0fca36cc6f51d7d19568638ad2868b000477482d320390aa61b483450dce3f1c996934f058602a421a865505510b361b4932d0c2a4d3c2198655059a0d0c39746558caa06b487e8e0101560cfa116cca90f3e08b2367ccdf22de05ba0c1c369084a0fec0c146c9a15a0e2234dc63f28fe4edc8df46518ab61942348c76b0ede4a82347c48f18e519fe3c4942b26fa52f2328c651120d194e1b4932c8c97192c412465191ca15e2325ce5119e1155e247848d06ca378c2ab8dd28c7b31e412081848c3b0584ad1454b8d820d4a248c65b1f7a12442a5461586d210dc996460d80b609aa2eac77b1ad1171e65b8c7e8b7b0b042b245b3891e12346a145a181b22af22c3c42512ed0dae04b8af884fb00bc1b5827d1eb915d602984a08ad3481450b4565943a102a13cc22104f106160c285bd18251586835816d06e2537a2afc3a103fa1e8c50144b3847212ca298c2c30cfd0e8600483a089c3158403943a180e60e1e11c88111401020e3f3808280e701cc29843398e16485a13fc4d5060d07a60118d4081071b7c9eb407380124784041807304fe2c02039c1e900e6020c1d0800d0ef645fc49f893d122e442c5008b5928be310c4088483047e0da41ff950b26b60ce42f28a1f0d4e508437890ab2ae64dd4227853503ba143c62243398ef6535c320917f127e240419c8b6e83d3020c5008c4309060da419f8d21269e4cb406d8387003607a40dc8fcd0c0e138c98d42d58f320b5226bc0231b4512ce996918301b511a620794ec80e7002404180730bce17642f191e110762e2a039c5e30bce00345008b01188645fc241893f120201cca2f942914422dba039d17f128a20341ff86b3264e036ca10807306461a1a086cc4317d5020e8f0808307420e04621810d002a120c5a38b5925d2469c58042238bca2672086c3a1096600241118015168e28049ad878106ae26fc03191ff231608fc122863f0aee24fc49b8a2316ea287c234810d0bb622c4004848f1bc628946398dd50fd2310c630892517fe3f3472780da89670034938848d00c64d6a15bd405179d088e1d087bf1695020e1d08015264e020c25983a1002a002415b82230b4e135a15bc015190a169c15b44b38012138450040838d4e12cc1d08015264e00241d08015001a020c2d382b709af310c4604083aa7a020a259c3a1002a4c9c353800922fe24fc48084b3294a135cb1f44b389662cf21d0c3a123c1152e2468dac8a7f2b94578848b15bd14ce5d58b668a6300349d044e78dea250a270d4a50905020e041934489af45fc49f8901294a179c7428b248967179c7428b30874300341d093a0890b40fc63643a18742135c24284b289af0f1c3fb8425264912ce1d0932f140112be38c92168743082c1d044859886120e48885e329b10e860068483274200243d18a01102208fc1228b4728be1e041ab86410f4e26fc68494d7127e24f42db8577122e24dc44c9329021a11a41d0880311121592241c00d27420e046218009168e1e044df8a890682036a23ec6092325058632d816088bb58a449044578f1212ba20ec0092515106e18688728017011c00544138f324aea205d3ff23a1100e3dd8dc08793033c36e438781ee23b2041c9010106180c1c34083990a32e47428082870f31045fe8e8518190ce632e848d06722dd21b3c36700c501ce5c98b9517220b0c039436194e20cde2ef8a34859b1b8c16190a515421c6c56a4223988630320f5d3f128d505a660685e3183d0586248848d19cd0036351800c82771bc470b400d82c204ec00687a31be616d43d181690b5504ee3d1816103d604ec35582230ff24f941e2406181560182111c7a302761aac37081eb0816058609d822302c207ac3d186ab16b64cd49709217081e14949859337215109be1b492b507e5088e11187a30b6207fc09d422382762864200800d06d2058465787ab127a442c49f8917036e542c664416182761b843ba8401250d04ee0068361059a09bc2c381eb0d561e9c49e910b128a2034485893f122e224409d82cb001205847ab8b591402517ca10935b16020f2437e93751f621c3c257832f143e106411184ec859b09bc2c381eb0d5604ec165800902c22c3c580855b0f4e251448585e50bc62d64500945f28424d6c1e4838713364a5c7d884af065e10641ac84ec84df1aac209816182c20cdc09dd1e108060b3409d800d28be4d6c68487ab107624fc4a2893d1602245c485910b06d21bec38784e10f86443c13684d50bd6103c13785cf0ece4ad2201c13b0806104e8f0945f28424d6c2ba8d088807478409d80091a121814013930486c309fc8f042cda3c2) (ReplayFast.packedGroup 6 0x478c9068817105a50fc53780f703ae41140bb805f20c204744774263859e0bec03582b92736086c837926905ba22c40eb81db20c20474822422989fa3f0c23990908147426c201808b00d6040c84b850902ea039406780cb1e260c0474b88d911ae235440b882111fa004c7df80fb01ee076c84790611efa0614822803914de425408e80a302ee13f40b690ad21220ec4af0822924d103f633588b481ef3df413a906e81e742641b280f3212a11e407e8fe901ee098a07ed09906ca03cc84a847907a23df407e8263a1160c0417d826321350f4607990950206425c284840302ea0f4446c82dd902e285a079c103212e142416e88d9102e100c0ba830101e63fa450b838281e703cc7be909b0206425c08280bd21210b760ba8103212e03942a084f509e23fa484880f721160c0416e436586ca106e07a8fe887a344940ba8103212e039478985471d2e1cc484d8685286a56dc09e86c086cb040c84b90990a1205d407280cf01160d94822806703b623f441a88d511ee150427e84f52122425489285b70bfa15ec98b43658206425c84c850902ea039406780cd018e03ecb3d8f7d211600e403f9039103a13f446e90911d2e0b76082909a830b3df401c8103212e1424aff817585ba040c06781750d0a03ec0c2417585ba033c789836507a242443118471262e19bc59b8595208a05d4201c101211505d606381751fd2016492a41758206425c84d87332132076c033850b01ca022c20d908f07d205d484443d18206425c267838381f63df21b2c103212e0b7406789830b1a424425f84cf003e44cc7be42dd820603ec4464271a6ca4252131cfc32111028e05182cf040f0fb484441fd8b2241120c2cf7d212e22342678623212101860fe82711be601848f0800918f2081c55f82631c9a0cac0c2840103620b744b0877306ca536c9558ca7081e1f9420187bc86cb0b744b0800900c20b2c31e838285bb002463c8207157e0184621836484c70b740048c7900c2310c3558d0a840f002463c81fd04e237cc03091e1040e25843578e4d0656098c6858603114e4ab4221426384c6081e0fe82711be647843d184bb129222b498e41fd80c20b2c8f08207001231e40fe855f157e0d964b48d0a83fb23040fe82638d5a25820fecd0b23c2101c0fe90bd12c107f64b08061048237cc8f08407030a1b7c72681b112de103c2158ca723ca1aa455e418580c20b2c35d406180c247846f9818504c607f42188b0883fb329c8f08263108639341e885f30de207f455f8787080e1fc44178d0b08822cfc20786d284c725846f991e12c26157c55f8d0b001a002411c91ff18f101868f08061030a25846f98365097624f488592b1148e0afc653840f0be61dec4a893750bd639349a38a0504c61bda25dc7ab12c10d966f9806112c206148f08015057f06c416187ca80c306146f9894700c106ae20681b106d20d1c1fb893b2b060afc12b8267218a01ea030ce4d1b2e1aa40d585af022212ec03080090be62afc63c8ca7157a15343c383570c86155c2b386ad1a16168434d85eb0a764c241b28b5e8aaf2af43568d0b0936155cabb90f30a7615622d7c6a90356018400491e1081a1f94aaa85f31c9a2afc63c8abd105e0d5c3c586ef0c86342c01195770ab217743258dd28ab3375c4998de6849b209410b41ab80c2478420687730d5a45f43f286a9001247842d781ab05ee0964126856485ef1b8c20682f7250602ac2de41aba31200248f08323035615646858e4d157e31e46538abd0f0e0d5c37a863f0eb506ae2e581ab09c6393a2d7c5eb0b43342c7268abf18f2329c55e878706ae18fca3f91b112aa25744808937115a52742b984fb2836350a030c77323c21034030917d0fca462416640619c9a01841c1c6ad1a1501862f983cf0f2600243b991e100c208e463c893b0b421f9435482a70a9a15ac6cb940d10de0d541c187a48b43093412c82392312329c2b787c906aa16bc2d047c98012503463c40618ee61e4c8f0840d1e9206c49588a4706d2103c1fb82b3057e560c6538fdb0de21f2486288650bd6018453a8a72928f061442191e08f874f243e1438d871a2b745b6812d18cd049e6d284df209247cc0934621a492261c31048e79932473a427c01324fd1f2e3e789b68def57c44db46d3a6ea2564406908d233a2ddc4a345878eea1bda2b5c66b093513be00988d4868b002492e423d89de0d1411e4385811e4b4219dc84f2755081e1e28189878e06240fe820504161c643cf9305248507f61c291e0831350e41039613078e10940fe8188840f50e41b4833b0fee0f1c54b82c5084a15ac9ac8719040e41242718b8c8ad70cec3fb87b3152e1b4c1fd83692c6615ac1629439241e239c2e484e30f96081c824433b86760fec1e3842508c207f414b816a867710941fd83c7287211841b4963303be0cec2718a970d964394921416b884a0fec1b4816b0b0d26260f8924892df0fd41f986cb2c6925b62078b3e92d3257c8ff496784b6003239dc60323a51ade3ce877506d24bba279c73b09e61ada4afc2390019250e625824117ad0d3600c834c874b0e941f149399e8e3fb42668ff0926b1e9c8bf877d1b912496133825300692486548807c9223509c9e648ef82de455c0b648ed85fa40d2470c55f002923167ce8fa10b823dba460c00918f122d6113800904d5)) (q (ReplayFast.packedGroup 6 0x5dc789805f0b6207840b78031003605cc3d6894b0cca128202fc5951fd207840bb805f05e2405c020906b20c206f4028816d003615ec29680052126020c84a948f010e2232041c1e102ee41ac0b6803100360014041856111e2083a041c1e102da00a418984531f123ebc58a87970fd209e202fcfe9008a4244041814f0376405c020857b01d6022c2968177000a3c4c0568f7d00ca16542c585912126223484c871d291e425404c847302d605d484788e703ba0c1402f88fd15264eba0bac3ad0cca126a0b5c79f02d60fb44bb416b8802073a0a7c1e102ee00140b5820e80733df401c805d0af614b423a847708e611c4493909521262234b0d915c810701148488177001204546984051808a424493d804521220ac4335805f1efa01440048fe902ee00142a7901702f241140f0924d2126141c04184f5029e127a041c0392cca205441080eb014240e40dd862b042101462968177000a02b44468e43056101167f480eb02ee001427e80450992133c8498f7d054e021c156906f003e422c16989650736209c84d888b060259aa022cfe909fa011402881750106091c04c909508ce125c0048029003205dc4e8814d0262405a123cf7d09fa01140c280bd2072205441085e11f49020e0288f7d1fd222dc041417580a23df48458fe905ba13f441188cd11b2247c4b28afb05960b3c837909b2112089c443831b05924254359967880a33fa40ba801f00a2091c837426381724112123c4fd01d605dc156908b12ca208c41491d711ba2bec84d839b2126141c56085410af618ac2d6417582ee05d20c2c50b0a12426c92c909882eb001404340fd800a02b484890ad0af63d9415382ad21260134837908b1fd20b4c7e040a38012052a041c81d142d00160419099019e032c066923b02023fa48458263202e001442980a3030a41840eb81bd0216068a051c0051046032c06680cf24763fa407d8f7d048e040c84b930320f64244a289094800b098c80b80cb019a033c91d8fe901f63df40419099000a05d48eb881714de05e4822811f017208a42bd909301fa547c0514263848e020c84c83af20c2075c00280cb019a033c91d8fe9011603ec7be80390202422c081909701064264284817516260bfc17d908f07d24222123c083000a1dbc2e6841b000a0fbc844808f07d6423c1828083213207741c18103212e020c84c850902ea00e4b42423382f2405a114c11f0b2a02e2051c0a32129053e23990948107020c0a781772341053e1149091018e033c066924b2116032c91d8fe901f63df400287690ede05d408190971e2629bc4098871029e13d484a84730896544483086b3048e24a40de90170232017401a88c9046641bc9cd9088848f001406382d320de017c92a414f82ea29bc40a88210072001407280c727b22594050818520de06ec830805f037a49541b1814f202d08a606380cf019a492c84580cb24763fa407d8f7d000a1da43b781750206425c0728f1309fa08a483082471eda4f640de82cb05a6405c837811900b6232420e84630cb65282123c0cb019a033c91d8fe901f63df4063924b2116020c002876d0ed21dbc789817719be41140bc8631202e091c08c826305960b4c83788c922c62c5c1e242638206425c27e82748453032c06680cf24763fa4081909709fa031c925908b01f63df40418185123e207c4578631048e11442db8228830b00143b687690ede3c4c16781848453111c84a408381f615ec04190910206425c7be858d212600fc14c40838206425c04185071306424a0c2d0812111020e2bd80050206425c041858d0b22424c822818501f63df4801914d11460fac830418581f605dc0028f7d02f2405c08c805d06c60532041d08f018e033c066924b21160bfc07a8fe901f63df401c808b02ea03942c8872f2089001607d80f51fd206148498f7d000a040c84b850702ea03940418a1681e715ec56040838072205440e882111ba02842f08540800b03d47be8fe902ea0b7407980f51fd2040c84b84f5212a13f4848847308964184a9d85c5018e033c06681852126492c845850700d605d446c80050a7208a47bc80831b3d08a6789858f0b221dc482286cd03a63f8484d400581ea3fa4081909709fa424407984f5212a54ec2e281852126141c0ba80e5019a3c4c2a38e970e62426ca1a82290cfa1b0c3b887d30009061607980cf1e261634281939281e7033c78980f301fa424c2c98017098a0f0c8a440fd819603340678103212e426491d8fe901f63df401c8101211605d40c29095057214e4131909b0602520484b84fd2122422c16582d3059e41bc844805f01f90ae60c29095019603340678103212e48ec7f4808b01f63df40328101211614240ba82b905960b4c167906f2112221c995909b0d660c043998d3d129e17d494a88da8573032c06680cf24763fa407d8f7d04eb05d42b4891e830b040c84b81012116032c06680cf24763fa407d8f7d0a1205d423584f5030a41ec411881f23ae22bca8f85ed09b10616081909709ea05d406682cb05a60b3c837908926561acc26d82dd119903ce84c80f3212603d47f480fb0146061484a40a381f63df401c80a30206425c28481752072098e080908b01f63df4045806b0206425c284817501ca033c06580c71e2613f4114943521224224239945105f613a4359826310ea) (q (ReplayFast.packedGroup 6 0xc04af3881b1116476c05b833281e7425c0758039202e0104003810b1efa03cc84a93a9276103ce0858f7d01e6425c01c90170082001c0089145111a05aa085d27b01e7425c01c90170082001c8488f6d1f4a3df441191d7107203cc2bb813881e700e480b810902164114830818d1eca42b4079909282d713fc05841498d4a16aa029c039202e001c2bd85952c3a4112008c4730af600e480b8007002205acaf98595213241140ed9013229a206453780531ef900460a48011032e3df2008c0eb030a424c2838039202e0104239857b000e400c03e8855102622e4258801103f241142c8909902ea41840eb81bd034505d62bd84732126061407580070072405c020807d0a0e204c45c84b1002207e482281e70b2242642c5806b01160264002818b20d605d429280e3001e0be4009908e82eb424c0038039202e0104075807d102601ac045909b02ea423c186801282eb3c4c0ba41f9800e400c8a688a3022641842259098832f11cc029418588e614b4029888c82d757cc84c816b0a424dbc8a28005224a16dc0c290972c1e1a7c24d41858af600e480b8007000a14242ca904504ba14f40c08fe9038a4c4a0c0c08b0072405c00380050212076c45e82f9209105ae7ec914482a300e480b9061037a3df400390911eda052684b81198a321c0205fc005254e2c14a4340b79fd20b2c980407f80fe11c405b805380a6127205bd09700fe11c48a29095015e3df40778039202e00ec3158007016e44dc92788d8816f01fc721909708e2451484a80af29f6426c33084bf0b2e037c002849b08ba00343508316815f13d424e80591fd1028e00f913280ff4244315909700fe3df40cd85b10d521f8a03fc00700ba451484a405da8da486444c405b8296052402d91468073028c01c9215212100e603080b7014600e402e8f7d00fe142428290992be64252051c03900ba3df484980a3212e2234283807f212203bc01c80610c56001c0029313270a3fa42398a6f212a207427a9696814718dc030407f807201843158007015e51b490c894c80bb065c0514039807207247f4403980fe02fc848805d037601840e19061023241148d681810c6e425c01c849c823318dc19d90971efa039c40f93b104e101fe05f9091000a01fa07bd09b0602422a05fc061000a2a640dd80071efa3db405bc637212d02c653780e725b902be00284fd247e3fa2053c00509f2430c40191c5212901fe0cb80ac80db001c30f8afd2131001e003909702ee017e31b82930a99014631b8211052636e2022c74b0a99001e02f800708de05dc002805f00fe014410780a7016e02fc3fb84411e26001c937804521260b2c03682e905ce422c19880f680a3017c003926f00a1029e02f800708de3c4c0028177000e017c03f81f924de3df407787f708820114849850700d60ba4036906f05ca0b9c057407f80be0114849806b000e05dc0028211042607440ef81e503c611048309099211e023403f91bb25a60b2c053908a80ff00140bb805f042201460f09045000e3df40bc805080bf0114849850700d6001c2968177000a07240e2901720c2017c7be888d02f200ec82281e100fe085c08c80b1212211940f0803b07f205dc0a7c71902e504660bb800503c2085c0eb81d52132423c43c85910b3a10b409086c90c3d02c62208f7d01de023478980b12a2e1164847908b05fe5a12058c059000a486c837930127120b94057d08b232e422203fc00700be3df407781c520c2073402290930a0e01ac0028f130c6218e484c87bd03ae01fc848805924364e248dc80f721160b9440b8739211101fe00381c520c2072480b805f1efa18c484c81d70c5605e482281e100760114296888d02160234849846501de141c03f921d207238ec40e82f909e24c3c46e923b212a151c29286f92135020e9c4845880bf001c0bb804c808b001c0bb804d000e0114028c0af202d01167be8045212205dc0bc904503c2165411480b9006242b48308f1302e61a4426791452572130c6c990950a4e4e7484c85d3004617046de85f10161011600381771e2602bc80b8179208a07842ca822902e61a448a48660800f05dc78980452122017c822800701a2037c08c8f7d02f2405c02e805108e24c5c25191510982162432383a3150a34c2028c0452122017c08c9045000e077c83081e3211e079484c805101a2061406f8fe901d614b4849888d0afa020c84a84731b2605449e586b312b64224368909b263e1f042dd8dbc8233011493d9090810713d46354007808a4244028805f029e41147f48177000a3c4c0568f7d02f2405c02e80830232083c35a916b0376072c31890612132043c003909508e6494a08cc00502ee0114848805f208a02b47be8179202e046410280a28233014422f805f208a3c4c0028177008a42440a780ad1efa05e480b8083211e07640338fe901d608440dd81c322324184087811921321424003901b212a422436582e107890466075808b000a260c84985072036422418789870442426c84a830d23ba4ec2041c31308a610fc004820f0d6a45ac2008d3124f200bc08c839701060fda0a7d04502ee0014789947d0012053c3cc894b015a34c41198f7c829f0ecc8228177000a114c10784010d6a3c4c0048313015a18e47be87bd02f20e5c80b916b1a624b14017808385c2546a02fc0452122) (ReplayFast.packedGroup 6 0x6ec0798fe9038a073484b80471e26015c07780f11efa422c432808313d9015e00890950052424ca8f88c3103a425c02381e10072405c00380051a363df40c389ed029e015c27880ad2121015e0238011212a00a4849951f009206ec0798fe91176232c0e2906123d601ba024c029008e424c00890950072405c0038057212e012489a8f7d111a00ec077810a8093015c84b80470072405c3158049030e49bc7f480f3037a03f4830404980ae425c0089095212614347be888d0091015e31b804703c200140c582108093004484a8039202e001c01d80ef00ba01f4848881d11ba150427a88d31fd100a6024857b008e078401c80050172062c0148121023e053c09340498af6011c0f08011212a00e480b8007037601247be803b0172062c060811d024205cc83080570c6218dc84c9097111a075c2e080ef22e5015e002821707520e2403640498af6011c0f08005030e56e40b74047a12600148228057008e15f484c819b24ce06ec0268fe900be03ca023c057009200e480b90450212004484a909308d61434035809100b220fc465882115da136c2db86b3008e42642e09061014e06ec0e28fe90082028407480a50ffe422c165821b056a546c84440a783be599c0dc4047a126004484a846b0a1a411402480a70972016441f88cb09b6190c3598aed0b6e211443488210cde00140f28047130e422407380bf020e423c08990610372006c01883fb1a0d044e22086ed002242542e192090f160e5491b41078a561f6475940e78376041c0739060820f06ec01c9017012a071492c8fe92116010407480a081cf001c7b84047a126004484a846b0a1a411402480a70972016441f88cb09b62bb4422886900ae426ca0886ff0df60a9c83780470b7e418205fc1e5000a5132023c06b002242540488039202e042423580470ffe079400283ed211e076405f944d0072405c02388371042001c0dd81c5026e3fa411d80a4817f11042104059802242548499045009211ac28680570072405c084806b0122001c08988a32c024264830908f054e41bc023805909b62334400821f040d01660028095227a004402c40a78072405c0848011212a11ac2868007000a22ec45f88cb229a136c08988a32c024264830908f012a44f402cc3ed2821015e82290930022425401c9017000e3df401d805700b2041ca8f405980ae00e480b8f7d00760124822810900224254849846b0a1a01ac0488007111a049484d80a72132076c08992a9107e211c10d88cb1186136c25c86b328221bfc45e80ed01ce422c7f482df2a35015e7be8049208a004484a90930a1a15ec2be909903ca18c402b888d095644b489d90f70e6216dc3df812501622bb484d821511a1015e31881e50072405c01d8011212a424c235850d000e029c84b80ef00fa204c40e88b9115e2374ae98aed09b6150c37785b72b0a426a024c039202e41140848011212a424c2868007000a3c4c02c9097017e424427c8fe9012646947be9413027242640f2851d0c6648042a980490af643dc02b833c8093012495e8107917e230c8a6881d223a404a05fd04500b2425c84981071fd204640738039202e042400890950a1a024400380050c6e153458280bf2132076c05888bc820f411402c90971e264c540e680458c6e011202cc011212a13d42788fe92122016446988cf0376418408380ef023349ec7be41078a5a00e480b800724f63df4446803b00fa0cec40940f788e202ba058c74d0e8603da053c0052a29019645988cb09e2111c24c85b70cb6008c30f40518b1a16aa008c119212e02c40ba8007002242440538f7d28da205c0778065016201447f48005020e411405c818b023a07840b9801b20c202340a881d703aa42648478523044210f47bc41518a0e026400291d905f2038c292909b070a0c0484493c12115041e28380b10182001c0089091014e3df4a368813107a205c0778065000a044c84c863108a2088483082f9011a074c8ec40c18072405c083810904c502c60089091000e02c4409946d1efa029e0cd80a6816315ec0089091117220f456090930b1a014c84c40a780a201347f4406f8b224262028c011212200e480b806f0af6029c0cd8051212602c484b80f301d613f45608507099206ec0de91d720c2236418181a48163066c28c8637052647a2028c05101d6248c84b4051814e00140cd806f0b2a41142c690990a4215ec01c901702a206ec0de805120c2425c2848180814f01bc2bd809b011600e480b8007000a3df407380a7037a4184058852108f216342ca90492132411417c810903b622f428b839b213502c67be857b0022424401c9017000e424ca098921102622e441e92bd01821c7480981fc814f3df401c901700224244024800701e618dc0a89413014e02c20a8c92301e501be01c8011202e01bc83081bd01e6054402fc19b00bd01be0458039202e001c08e9045021201bc84c81db02d6470c17c914521261c742be88bd01ce03a47be82ad211505ae08e904500de426401c9017021200448488007212e05ac0bad145212505ae26485070273044c2be884711864af2008c039202e001c9b38fe9002245148498119212e03cc07581bd20c249ec7be888d1242204c08e904510e601bc84c411d823a02e2085d24700f902de7be856b20de001c00287310e9a1d0c845909b01da))))) (q (q (q (ReplayFast.packedGroup 6 0x8e4152893f21ae22441bd8577248903a63498d94807b00f489c88ec80fb1ab40308db30d56367cb1481890c920da43ba800d0472096c13082510c52364c3bf80e901de1a8c03e40ef801a08e4b1486490eea0da431486ab1b3e18ac35b8d930efe1e9c49e910b031203bc07980bb01eb178c69a40f38efe1e9c4a488ad127a442c4a2880d01de03cc48d8d3881e746c437a907d0d0e53f42fc94f505fe0cb42a089f713ea13ba077cbf517f217942eb907d16364ab45fb407d8efe1e9c49e910b0af625ac3558d9f0dc258a4324864d0cda0a94153823904c203a4077807d0dea2fe2077c7a7127e224437086490cda08e41ba875706f624f48858945121602ec4fb8d391a6a1a1ca8c91b120fa402c09881350aee0bfc196850703ba472c7cc40e99a8202ec5fe40e782521c22072c5e3199d03360788509109d03161618763221a0ffc29840bf8f161bd405f40c1921e0b1a05fc41518a102ee3d3893f128a21f44068077a1fe01dca7a40b78eea522a058c341080a060ca1c8425078e071c2308dcb0fee071407a81df042219d42d540438c6e203a013c7b120550046a4e8901125a23fc88586f520fa059c8d88fa92ace1cda003c027002218243f4800722aa10bc41d8a0e804f3d0c00340118d52001e9f186090fd2009c0218203038656b42e78767000e09e40084043804e00240ca814a804f18243f493fd004d00a635686ea804f182401485a7004e1dcc87d87fd260e0c4462340278052009c02180b10051009e00485a70c12009c8bc40b1801210bc2d3801527c6182438a922b25b60f8ca2d83e7158a027e77987408087002401485a70c121c94013c767004e172a014c0430c124c1c01486b0813b2b141d089d2808700a404e86090f7e18ac0f180b1019e03941048203020603ec07a8bb1284e05b423e87730f1e168c3fe8a4306fa008c3e386b3238e3f1c24d8771028a14bc04f87b1210e010c1f686d10b9d010e0ed85b7008617244b180b701762c442848b1f200a3b441678a888177258c2ff88f311be214406282fb20c624e4a25901e816f076c289857d0bfe521447a82fb23ae3b4456084cd1f0d010e7f78f950bfe23d447988df102e232c06282fd05f60f7449c8ed1044a137402190b3035e3e2a058c1e3005210bc9f18609016e02c400740b78052182405d409da7c61824080809d1f1202dc05dd4730d6102de0f1842f0c1202c62928a05041e16a4358409d820218243f487250fc21d9c18a85cb0a4a02da014c42f0c121fa4355802902021c5c1a980ba80531aac3ba842f0c121fa401493050b9e172c31b87670ada1f7c003917925ca0fb40d883e725661ef400a87291b4a16a40ce819b016100a621786090fd200a4a39921722f21f84adb87672b5a0fb4a868015013a07fc0cd843923860f9c0ce90e50163199c4378da8813b18240149473232500a635593e30a4a217c04e8a510e52139405880b701f603d43568028817306645974029805200349f18609122100a63ba8649176204f430493ef284e002401493e3279a2a7c11e8be317a6309c0bd8b28816f4f8c3049049001e0564ad640b1841207dc125409d8d56217c00383210ed2403c29293e3019a20ac00387672b5a4e5c3049047085e1c8400a95b7063e0c8406e84e92a1e007c8dc80b10362083c0bb819d033640ec437817f013a2dc2058c6ab114102be10c8e8c814f08e403940a58b460182041c38d096a12ac54a40818bc62bba03fc00d145901f65fe845b2a0217ac5fb942704c901c63de876307e101be0d886f1089e14d415984d523da0fda036c1dd083d0196372877525e1017e37886d280bb1c6ca7b4059825e04b462640578c9201c412982672c56139401a405387f60af421383f4809340c455d40478efa24c433c4045895a191433b403b8066007c1354039a8ee3e8a014d06b2b9256042e6401194a2001e304917906421c92002c0451efa00a40089095012200e480b8007000a011c84880490af6015c84c850f0076133c84b85950a3618dc82285550212076c058874d117a03b4845403b80ae42640248039202e01147be803b0052001c040805280af01242c680288093015c84b80290092131400286370292155202bc011212a011c84884670072405c0228f7d0076001c07784cf28da017427894a110262054315865b115e019401184470bde4262024c047212201147be802900224254003851b0a4e425c84c84cf28da01746c988130bda2222023c039202e01147be803b0052001c023909701de01244c190992352014a024c04900521d1c33040498c5601147be8047212e03bc008909500520124293909900b21cc402f8057226e59f4029405f808e425c008909501ee00a202cc049008e00a4082909b00fe041423885a3242e12f4721849b16420034391405780fe00a2024c047212e00a4082909b08e2004484a84bf0c464c142d19217015e390c24d800d04f61a7c18b8e24808f011401480050a3602dc2a84045808a004401c9017000e066c93d804d1fd22a3c00480f3157204cc5704045805218dc0cd8293224100a67898029008e07840c580050c6e51d402240298052424c00890950072405c003909700b2547c461881d00923df401d8562809301240dd80f31fd2016402b81ff0099016602481bb01e63fa40e681c5111a219489940578092) (ReplayFast.packedGroup 6 0x178c04683a100c2278c03892a50f7e1bb404889bd12fe04e2048c06500ba110437182c3175a0afc059408d8bc62524456805d02f6179c98e89a280e32974003817a80cb019451a85e314a901960328029011a4ca2032c07114f201943558a8080cb00a40388a79001a01740328a8322fe24fc43e808b011e0b6412d89c880e300a4038808da3922462038c065011a28cc03881510d4629f2038c08d1466024434f8070812300a402e8441002a023451980890122023c53d8a39001a08e435e87570bb2298c1b4939d04aa479c4ed408d8122023c0644065816e1dd40328a33011a24fc48b887d00520174045808f028a0b647d889c912f60ffc93c8360828b1aac048808f1502032632186bc816f0194519808d127e245c014805d08820054048808f14f23ec4321843714f64cec35f4065811a24fc014805d088200543518a79086e245c1a586ed2236018202ec0290f56032402e806502b201c652685e314610196004893f122e224403880650052276c0ca89f080e3062483f89db150205d411c8091011e4dec1ba405d927e032401481490abe060402e8145016e1fac165897b080a29e421582c300e1051649f818100ba00a42af893d2216061c4f78a7914fa1e041618197081e051453685df1461065e3e2907d0dda565c519419592be42c20c3c02912ce060202ec4050052157c48b8091011e4d34a9b834b14661bb40ca8a7d105e1fdc02e41818052157c49f89170122023c0c0934d2a6e0d2c51986ed030e065453e41878052003411c891706961bb40479537146602449a68187139606563f5879512e1061e43e81858116023c16d41818052157c0c089c712f61dd44dc85df08da27120c0c93f10fa023c04582db047200a42af8073001a28c42ef820514d905d6006802882d727542eb89d6829303240ac8148814f029c32f41598abe00a20a4c93f02b205ac49f81590eea0fec0c4814912f605d412f8a7082eb062419b4149927e21f4014808b011e05220b5c029011e3ec43518a3282b3245c0c48a7902a20d2caf48a7c82a300a4048808f209645fa0a4c95f05b503264fc85e313f902363d5802982a200a40ba80c880530524046802902b226f20a4c061029203240b585e50b5225f20b5c18101920524045808f025a05ac44186af0d5a29ea0c0c009019217944ea40c9805200244c8808d131605240c280290192264c0458151132a02344c5808f02921abc4d782d9079e061c44088ab0886103c8768a3310fe240c9c08180830f00a40a88995011a262c0a4832b0d5e26ba064c029001226440a88995011a262c045808f0192061c93990b0830f0cac4d782410d5626a2064c029011a262c004899106ae0524045808f0192061612081818d5a26a2046c08d005206044d285d7134506062ed85e7145102ce58a81ec811b02cc2f0808d000e3cec059408d811a02cc2f38a408167023401489b3000e02cc4d3417f800e018209cc00913a9023604685e1005204e4046c08d0dc6052401483ff25963d32046c02902fe02cc0c083ff029200a4048808f269a1bc448e885d011a179c4d387ef105e26a43209577133102360a48029011a022c4ce8a2b0b5225e40048973025a07020c0c9ad0bce28d20bfc3ff02921dcc0bf818114562ecc51c4181829200a43f685e7135d05fe01480b282eb179c4fc4029805228f401485e314b500a6014806082d7022c047817481d34d3c161837107ea10ec057405d94ee177c5204033815202ac15f81a9035a0b0c06d805d006603a432a402982d60544004802882f71764522402988024b2c4b986310052178c43d808b011e27e44dc8a3902eb0b64889891a80534b2c3f78a230bb229140d890e728b600a20a8c15100c105aeae1911f02d6284c52a8a4d14464ca4246934a82d7024404785e3141a28c485a8a3482cb178c11141598bca262a0a8c151040a268c2f38a2282a317942f182051339053e09780488293296c2f18a3c828b32443b1932c8273177c4ce40b38bc226742f189a2813f002462c409d82ee0a4c357863702ee0fec10682050d5618ac1a787f508821cc404f86e70e7e02cc81d814b013a126c810902b205a00048138fbb0a1613f42a2409f8d561d3c0a5809d013d025e04b809901a6035495f403380661b8c32b82c1027104f601a92552bd504e636b8ba30db504de0f5941480d301a4aea4059951601645a481311659048e360812281c3130c262803301c104d62479110824f0c240ec839908460592092cf891d8504763ce8236822f308c93c405b822e070c02d41198012323a089c6032985042e206917c820f18ac03041018dde190c33c890d121e245c49786fc81fb10549df954a819b45fc3789573128a1784887845b05fe179c40680cd0e6901163c4804481ef062411640f382065452077c77504ad0156206805481d3193c115405786d2015c1ef407da3f2487c356807d016a0da43ba8699080204fc0748da101de17646dd81b107761d9c0d540ef9b420da4a5f8693131d03a61b48699001a259c12880e8816b487c8fc807d0d5a03bc05a825b001a36a205ac6ab0d46044425b8da9001a24d411c82a5016a24fc86b9001112214041bd81bf16d503be90f80ef04a200346d940ef86d2100409f877501de096c4b3807b14ae1d940d540ef8d460da43558111096e1a4c52b800d126a)) (q (ReplayFast.packedGroup 6 0x11e0318d610122075c6b1800918b206fc6ad80470c86357c4b3806d17d5075e0df86ad1ab5011e0df8d5b008e09b44af80910f5624fc448800918b21e641ba806106aa10dc0038985247a104c68041bf81220e440318d610c7e002462c81d71ac61eaca628c43128a20340df80470e6e1cd407888ed05fa46da0dfc1bf1aca002462c80631ac202440eb8d6318862fac37786151abd075e0df8d650122075c37684371099075e0318d610c7e075c69a41bf837e34d20efc6f50c7e0e443d5804724ea1a1ca62910f128a23b4485880d23de402ca7e850701e2065a0dfc63f00c6358437a81d6812301840488d5d037e356c31f810d1ac634d466180631ac2350c2d985371d0a059c47f8d650012168c0038c591aaa3dd46ab41bf821a04763568d62821b34d40488d5d19861e2c3d3893f1202350c74281bf1ab5024669a86a91ac604346ad85b301222faca05809e8123018c6b0810d1ab634d43548d6319861e046a185370e7a0c8c2d98a5304720e840488d65002a04742f582f72151043604f86a91ac625a4661409181221a8c6ad4091801231643548d63012204320ebd5771a8507563b79372837f003411c800923fe316208ec45b0dda53da031cd350d5e358c3558d5b0d4e35742d9806281df360484e8d7c816b0a141a490ad2bf1026e95186a70d46026c2418a0118864e8204dca47081e026c99b82768137291c20792b10d460a143d58945101a02d4971809b213a443c4a88c7f0dda17ac08e87b521cd02d6523840f0f5625244568c43088a4b1a050c483263a0f6204dc3fd18c501b6009800c808321a40c040138472074c497887f00ee004c0ea82270f321924b14877504c201049e68c990ee2048421b91fa808306243cc962900620da407790a8802708e40e9887f125e01dc32496290eea310c1288261031201b415982d705b60c94196809b0e6613fc00993cd06d2354c4f9845b1a8a17ac2fb840b1a8d004e0c4823903a6255c58185d50f4e24fc448837506f61d5c1ac81bf0082004a04dc18904c2094437096290eea08e40e9892f0e6a1bb43518f5501364f3419a80b520da3404200863a8137026c0e9892f160617543d3893f11220dec09481bf03ae53f40508b6883af2d8c050c40126ed004e0c48b030baa1e9c4a2890b07221ccc27f80a11046207c8f782730cf21a8c6c38a07285e004c22d406d8472074c43f892f00ee0624b148c430722543495986ed0e6e1cd4192832d0a5a02d49e68b030baa1e9c49f889106ea0dec1ac806d05b613fc0df80410142208c8f782730cd6075a036c23903a621fc49780770312310c959950d0dda1cd429680b50e6e0c94165806d16b1075e03e839b054e0a441ee40b5872211e423982a5054e21bc05a406d83120984b1486b30472074c4ab8391279a2c0c2ea87a7127e22441ba837b06b204a415d8877113e075ca17806d08b5075e3848cae83ab08e40e9892f2a1a1bb439a852d29ea4acc12787990a4a1924b14877504a209840c481d526de0a9414882a7129621bc132886083ab49a41b6889c83a70d4485341cd80c2071e0038a2c830f061c3fd40698ebe1dd4b0f4029805201a2066c0290199056e014815a801700a400540138052004a0e1c029239506f60149484837300a443641af805246ba0d5c029294d000e0148002834b00a440341a3805250fa0cbc0291f6d061e01487fe830b00a44164181805220ca0bdc029233505d66cc83c482d7183c3104165898e123434741598f6221ba0a8c7bf0d5e0516a19815902a20a340a2816b091a37520a2ccab00c2168c7158145051a1f9447f88f902ea38fc678816482eb1dcc371933c82d752740b2c6a91c7905660a88145016601842d4867100c2178c146848f19561f943b9810b15c652542d18131285619446f24145995605140ac8009281105661468cab028a123c0ac8165120e24244728897011a2ab4098903d0af10596146848f293a1aa46164159851a123c9b18caa828b00246448145182105468548cab02931e3c31341458656180c39d88a70de504e6355945281cf328c6188c431d2503261ff87e90f3210dc30a93fd04de51243078280816f0cac3a440b380123aba048d1a70029023e20092ca811b16a4030408b8b165602044ce090a220b4483940718ee616c2032c7590b01017697680ff2d3d0046014801080af103c1db402980524704004807100ae0194014805d04720224045861522fe2972045c05d0472022402b8029011a1ea202ec05d1122022c4ea90b113c50236014878113c5022e038805711220194014861522fe1e9c88289dc80bb022c02e85d700e22244032816b0c2a42c44f4408b82fe0176038806500ba110404582bf02c9022e2eb8057005245fc53440898bae01c4032805d088200a403985e3057e28a2038c87d00120224004887d00ba022c0478071137a275416c824114b21aac5264071847200a400685e300e102260c28057112200a488389b480af015c51180570112175c032805d088228a42f282bf1339022603881750112175c11c8009112209844e78a290bca0dec073899c811301c443e805d0116023c4de82d90d562962038ca3110fa022c04789b912fe00244e7405780e2178c448887d00ca00a40448a4d001a08e40c289bd00122754858805713c501c649e910b10fa0174014808b011e) (q (ReplayFast.packedGroup 6 0x1b8c3748cd50046487c6e680110d523712008ca1b1b3e0b2c008949b1b5d057e0af802b0d524d040c0921f00461eec02a81831b3e00ac1f0804f0f6a06d466c8943283106d60c0921f06ae1f5c34a41ad8302487a066c6a90055017e02f80cc83071abc015405f80be36fc0c0c6ad0055017e015806f00aa0604027844100561aa46698c6f0f0e0d5cace805f12da2fe20c0c65b0e621acc220802b0302103c59f86ea83031e0c02f415f809e4972066c02b018b1abc6cf406f8d5a487a02ac183005736cc0158009018a487c3d5893f1202015463f8165285101566d9802b00c2031490f80cd09c2204462186950ef608e490f88e10f562514406893f122e240487c942900aa3644aba84f71b3e488499040558f5624fc4809429081a1dec12282391886245c49e8c3d2c46122414f835506b6282418384d529c606c403781b508663b1402a8d9e819b487c3d5893f1202008c6e683cb285103166d980c91b6600ac03080c50cb625a403e40c58d56367c00489cd18fe031459880cd0bb631c40038c68818b08140048967179231fc3558d9f18aa0cac89186a318dd01b637881a8805701846d9806d005649c40c4869900da00ac6cf8db324e20da43d58949115a002490f80c50082319c621881109662fd2062c3690f562524456921f0012178c2eb80c514320afca71809b09ae103c92b8d9a818b28bc69b8c43102212cc5fb402b80da487c0118db30dbe00ac2af8061074206047ea87610ec603140d682830802057a0d6cccd1bf62fca015c6991b6601b40d6800900561a520e3c5e31b69018e2f180628057103401582a8835b1eac49f8009243e180c92e406d9b6600240d681f700da1aac6cf406d8f562514406893f10fa01b4006823900ee071a0fbc1ad0722196c0fb807d019236ca0fbcdb30012259c5e441c7831231520d6c6ab1b66367c0d691f90f02071c00681ed847202ea0e3cdb3001247e4006823904b647fc5e441ad9b6600248fc81ad127e22440e3800d047242c442b41c7a3f2003411c90b118aa31942c393ac835b36cc88491f8835324644ab8bbc8303487c03090710741046e120907681d3098400640c981920182057c3e504d502ae1b790e8812b07dc049c2c308021b8c04982f51f8e0d0c12c809507160264074409585861004371809305ea09647e38343012a02ba049c401012602a405580e9015f06b40d480ae8193060408d81c703da1e8c06441c78302046c3f493e503da1e8c0fb91a70d6103260e3811b03da261406441c7879a1fa49f295ed0d6105fe0ff8bee82370604003817f023608240fc823504221e9c49f8891042a071c0fe820f040e42c20fec7e9000e00240fe41c782fe001c0fc8209046a08443d387e9038d08563f48007198a50145ee420f841e07da108c18103da08240fc8009000e07dc10780e683f3175c0fc92e1081e08240fb84af02fe0434aa8933883f308240fb8181041e175c00482110efe001c3d381f9127d08466078c87188638ba107c7750dc20f02104c18108021fa41b4843729e64ff42f589850f5624f4474800704124f9c1ed828d182230842ad857f041b02d4616420984121eac3f4800702fe046ca0290a8841307b4003943283fb0adc62d41ed8302046c0f687ab127e07f49e8811b25d61aac004840d005629420f6d2eb0fd2001c0fb83390e161b7c3ed81ed0c22080c31041fd83fa2404355800700120b547579495293e081c9ee41fd8d56001c0fcc00903cf3abca29860317e1071e08d810d280a30420c0c0071a11046e0048061000e3abc08d818103fa079c0e38061000e1e640fc82078b72514a0fec1e700c2001c3cc800d047207e68ff83d683cf1e3c0e6411b8f1e1e5c3ca879900c2071c00381f70aba046c0fc87f303ce1de40118a67091e468c1ab838e83f307dc0038009194907de0bf80148237018435580070f1e046c03080070f1e071c0048ca500c2001c3c781c70f320e3c03080070f1e1e5c0e381f70bae39e20fbc0610f1e1e543f98007038e07dc3778ace83ef0d5c3c787950fe6018400387970aba1de40fb828d1d3e12ac36e41f78bae071e030878f038e01840fb80070f321d740bf80150dc20f0468441f780c2001c3c78a2d00c2001ca6e879902fe1de43d4893f002a01843f480070f2a1d7400483a10216008c0fb86031d5d07de1b38c1683d70184003945283031d943b4818083cf18fc3218ebc83034cb43ea90a4828708bc0a140899c1202247b48ff282ff0604030800d0eea05fc68484070cd249e20f2c7df0a561f720c0c18103af081403041bf9cae394ca9b8e548303060403982a51d2106060c087a30d620d3c3054181854a01ca097c049166604bc6394161843a05ea095c415245904766f58e30808301046ae86a300c72d640308d5b1a86027c6b187ab128a203449f891700c6358408e8d550efe04ac6af94d72aea0582095c09129d20afc6ab411d943253aa04fc0410d523572048c0411aba1aa40488d5b17d6358c621809e812301043518d5c808306fc6ad811d00c635840958beb0082002462c81bf1ab61bbc6af806d012104ae0df8d5b03ae259c6b140418082075c6b1404781e214240c04041808e3594048839100c635844fd87ab221e2514207880d06d201045f5932d201e04ac6af4041a4ea077434394fd05fe0cb42848041083d) (ReplayFast.packedGroup 6 0xc415780028063004401e8f290062000c3ba87730d621a1479384c924f63c9201ec51f000603fc2a880318e86000c0188f2701460e6a018c0111e521dd42649604800700c476d803100063b7c00895fd1dba13240628ee2806300c4001c0030ee600f42c6862f0b5500fe3b98050807b000c05e80250f661edc9ca874e806300440018031099e132c0798f38806300443ba849b000603cc01840038006031401f803d000602f43ba801100fa152424d8f2509963c9c2ca86a7098901f600887750ee616ac2ca8f270996581201fc003007a581c01f80bd1e5600943b98efb1e32076c3a18f2d0602145c03e817722b101f60128f1901da070a01ec003007a1dcc03e403d807a000c29687750ee6035c253801109363b741af87ab02aa134a01ec0030ee645640c78eda800702fc01e80031da6165476f8ee32bfa3b74060c4c9002102fe01e8003017a00943d987b70e9e1dd406080cd017e0044267849b018502fe2ca8f3900223d042898f29004a3c84b0b877509963cccae3891523ea49dc78b8f2f0722065c8f788ed017d033601280bd0f661edc3a78003007a03042ca818f01b1030e2ca803081833c0406b8011020a133c77e403d800602f401287b30f6e1d3c3b98017007a3b4c0c585b0807b00443b985b103163c042668efe800702f401287b30f6e1d3c3b980110006005c06180c10079030e00187731db603060ce85b080633cc479984cd1db9000e05e86a702a61cc406b936f018600c400181db1e823b941248f3e806302f439880251e423b641248f1e80071edc01280bd0d4e054c06b936f0f661d3c061839b003e00c42bd801100ce1cc40018ee31dca3b8406084f101ca0bf40668ed681cb142408381a480071ddc2678f411e7a143c07a8f17000605dc0bc814d1ded030e01280bd0f661edc3a7815301ae0e6c00f8031020a15ec7998edd1e363cd428481db0186000c78a829b1e49030e3bb817702f2053477a40c1804a585c0788ed8817b02f400840bf854a3c2a05ec77501ca2c1c07296030186039477184c91dbe1dd43b986b10d0a3b9c285866f017a03c405f8ed7004a0ac476a80c103563b4c0ed8ee50c624502072c0bd017e030c01287750ee61ddcb0b80e51e2e57f479984cb1e721ac43378f29054a03047858f012c1629248d98eef102648440bb817901fa3bda072c0bf0eea133c072849b1e29039626684cf01ca0a947928e431e4d039605e82fd099e02fc06180250eea1dcc15886b1020203947838471168204144c180c109463bac7878f0d1df23bc428581db1c0d040633782fd099a133c01296170ee6582c8d9919f102648440bb95fd1ec61a142d880c11e6e163477e850b03463cd205ec0bf018600943ba87731e423b6478880bd102646cc00884cf099a3c6c78e8e43020a1ac47818f232b8902f601280bd2bfa3c6a07ec1c9029503d614d8f28817f02fc06680c30d1a0a6c06c40e595663c2a06cc03d0021030e3b986370186062c2da40cd85363b6a062c7730c6e44fa061c773020644b431b85550b56146c06b40c18ee6063cb4940bf8eea1dcc358407d8c6e16aa037c4cb00210096037877509360aac7928011004a3e3415584cf1e5100961558f27055600442668f290f721d34b1095cf004901be15582ad1db5017e02f86fb0dde3b02035ceb507aa3ada02fc6d91d7501162d28060807b3ca42668f26805704c44494011819a00449a04023904a452c1264011804600f46db802316e60044047802a807b27fc015402380461a54008802b07fe4b2c03040238f7e008c0c18d9f0dea00f40228011005629ac01e81831b3e008c65f836900561e4c3df807d079e090406c40458e7601f201ec011005629ac0048c550f06008c0c18d9f0dea0caca84840f18960da40d6802b0f26367c37a878329ea0f3c49780c10769008e0118181243e0024008802b2ada29ac62a4023805602fc0624011868a00ac037802b018a00f432d8023008a2ff4008811303d1011600880451a6600f4015805f1b3e1b7c3b981750d31017e022803d17e61cec02286f500561aa46cd404580560314022803d0056178c3548bf51b5a015637a873a808b004407a403d80c2196c01e81b509ad00f6371804500aa01143dd802b0fda367c02f879307221b8c32d802300221dcc378803d06aa1d4c1ac835b079e1aa42d181110756126c86b90df0b36124c243849100d63f3c080892d10b2061a01ec7bb00561fb46cf86f1008a017c2d48adb07221b8c32d802300220f3c35485a3022228446c9849b21ae166c24984870922520c7e78101047e2124453890d125a45b422b88590e6e056c01e817c808b01143dd802b0fda367c3718d9d0de2017c2d487930cb6008c3b983cf0d52168c08880c320aa10d436740458f7600ac3f68d9f0dc63674378805f0f26054c02283550ea606a448783cf0d520ee41638d9a808b1eec01587ed1b3e1b8c6ce86f100be16a456d839101ca24344aa86a90b4628446cd940d1b260a2c3e28045048a055c0dc40e5805616a456d889106ee04c46c8405f8f7600ac3f68d9f0dc6196c008805f199a135c6ce80fd1a65017e3dd802b0fda367c32d802300be168c2d48d9315b6071c008802b01ca05740af954b150e3aaa0dac65b0046071a0afc5e3013d017e37180558bc636ba008c7bb0056015402f815f0fda)))) (q (q (ReplayFast.packedGroup 6 0x3241d080150f5624fc05a8c971bc6310c2ec80a3183d02d644885e319da2bacad48c848167021403081ff0741028e15f8032804b0094408409f8192313467f94a517b5024e042806101260e843d181ff1ec102563bd87811995024e02790a8810b013c9638d1901924ba468e408180121c3203fd2c915e1013e0308205009d01a600182ea809f013c2af8073047247fca0340638bae00ca027c55f00c2013c63d85e7040a2cea02ec00322f500ce0348032807b21bc008403380ba004401980a31ade1abc6b980631ace027c356803d1ad9018e008803300ba1abc6b985a31ad614ec0518d6f013e018c3568d6c80c7004402e8145091e059a019c0091d5e00cc046805c806701fc03180810482018401980a3010a1d54008408580c6024c72080551c7900ce02e86a500ba1fbc03182410126020401980110eaa4e0471e4033800600cc47f8909221623ec44b837506f60d540988e3d0802542c9b88e3e80c7018404280951856024c0518c2d00c630c400886f50c7e55dc60140a38d52017204ac05d0d5201742d18003012601fc04a805d0fde00cc08586af00223a7474c8e770cfe390204ac00300ba1fbc019810b0b4606dc008863f0dea55dc6fc8dd50cfe3792049c05d1956054403f40858d5a0172040c08115c501fe02e86ad28a501f686f92df0985018e357805d945a024c516806300ba5294059405d82720172031c063000601f43598a2d0f5624fc480805d0066515c37280a280fb3384001803300ba1b7c838806080c7000c019805d05d6018202eca2d00fa259c02e8a2d00c61eac49f890100120a3463f8c9d144231da02eca2d019250cc0318ce100ba018c51680150f562504019807d081a32ac3bd807f2ae60cbca29807d145a32acab9877b0f5624f48859375128a2034aad94b303ba1424165893f122e204411f9575089e289c276407f9ada35c43788369035101f6031807d00fe021404a8c2f145a1eac49f8901014730ac320828d2846300a04aca2d00ba310c05b8d6c810b28b4042809300c601f451680a3012a55ca051ca2d00ba00543d58949115a24fc43e80331ae230bca8e90ff08020da49c64095945a1dec02e8063002a1eac49f889100fe01f449e910b122e00cc04a832b1ae20dd49ba840106d21d5c207929b07e10256516877b00ba00543d5893d22162514406893f122e00cc5f689c1185e0c9c19793752ab652cc2008369081e1064284862d037a542ca6f857b041902164af8a2c80ff01f4516805d00c61eac4a488ad128a20340048c5b18fe2f3c030951d22860caca7a840f193e55cc376911b195501f603e8009194501f60318033078a28b41b980e712be000c02e8a2d00c63a7400a87ab127a442c49f8917112200cc1ba875706aa100403e8e992a16045c655407d945a0dcc35180e680c728b4004807f00c6039c0318a6500660b3400186e300661034516805d00c635cc532807f1d26344c030878124f201f4a6280258472009203ec0030066018c516806100ba1b8c20692791956344c6b98e9929ee1bb4612406380fe017403e80631a8d01f6516807d010a310c051917f128a20344a48033025602545ee89c103be30b41b480bd221e1cd422d8737081e105c20c80f10a1218b4a6f81bd0af602d205ec0030c9e1e741b48771050a1bb434e80bf081e02f44a840bf86d21e7414283bd29be166405a40bd8ef61f0499c4095812a00cc20686e305e60b3451680a30066103404a86e305e61dec3df805d004b036c2348024810b28b4051917f127a442c004805d18b602f405f8c4f184a3ea43768084817f028c05e800913b20b3401940bd800601740048c5b145a45fc4a488ad128a20343bd8033179e0cac121955329ea3f9c64f840f0dda313c327828506d21e7420087710d3a48f41de859904dd028e5168093819232aa03ec07f00fa32ac02e8d6d145a00cc04980b7185501f603f8a61145a00cc8bf894901460b3403e40a3945a45fc4a488ad00ba35b448d8c2a812b08e403f8009145a0324655877b012a32746448fe318ed0256408945280ff01748549387145a032403f8251047228b404a80a319561dec05d8003145a1924074962912ce2f743d5893f11220dd41b487570c521a8c6108c2d09ce0042051c96700122f3c3d5893f128a21f4406895f00ed0256516896700121e040068239012a02ec8ff8bce812b28b44b48ca2810b53dc64f407d8066343402e8d6d145a02540958caa80bb28b42af945300660174038c58700c10176019820500b901a6030820500650176516803312ce0f12028c537002100fe2478010807b04d40a240338ce237542f38b8a806300241d08073047247fc2754025802a0b0c37183ff07ea0cfc0198072800700c40018025054e0abc0c68071053a3cb4002859500a219cc7934025807e017401880250f661edc01e80f30e9d00f601880030eba1dcc01e403f80ba00c400187750ebe1d743b187730f6e00fc4c195f30b1a004436a85b1033e082c14e83b9002a2a6c792405d800601a403e808500e2017406b40858336000a03ec66f000601a415382af053a0144042913080d300c400180250eea1ecc3b987b70e9e1ac4157829d054e19bc01880251e0a3cb477d8f2b1e523c6400283010a2e076c078816080a3000c012804d1e0a3c640028a491dd900f614e80688063) (q (ReplayFast.packedGroup 6 0x2f0a049c0c9288d01c601289690101018e012800d04720324040802523fe1aac0068063288e004c0b4406381921022023c0810192011c60f80250d5639b4006825100c6004c1b48b010d2632ba031c025001a08e40648047010247fc67f4047808e0104031820b00e1018e02380910081011e01286ab00c60094351917f127a442c49f89170192110400a8689008e024ca104047a21e106420b845b22fe2514406890b127e245c220801507221deca7a88310e6a26ec60b8c19008e190c38792d50d71024e72f8e031cc9018e01286ab00c60094040877b001a08e48ff80b701762f6a031c025001a08e4040877b03a6024c45485e70bb200cc05080bb263a2e52012c0c90046009472d80631ab6025c9748cf4812f0094011935d004a008c0318d5b0192396c43380250f5624fc004840f148e079a031c061004a08140314091878e03b2031c02326b9009601280810122018404b81310f56252445680c9001208140ff87e7263a018a04bc7ab127e2244040891700c20244064800900460ddc1aa85d70066178c2008f732c26538c04d81b101e210d421992c50566025c706954f1c1d024601193a081030e0400480c9261a018400480a312ce029c5e6808125c6024463f95730656081402040918012020497180a312ce029c5e6858701220cac34386a30231029e03180610146002404092e3014e17ac93a800901461a8c99f40a780124b8c05880a718fd02c6074856504a20032053d17f127a442c3bd86b326ea103c1028a470029028e00480230e19020601186ab0101025e68e80238046028c1d080e711c2018403480c90dc6025c05840238046028c1d080e700c22384034855f0192043466d8ddf1bc6309437a86ed29ee376a011c0a30742039c470806100d203243718097019e008a051c0f50bc6028c06b80c901ce1b8c04b80f501ee039c37187ab127a442c49f89010ca60b0c20786010bae00cc06780a681ef028c06b80c901ce1b8c04b80f50bca2e1c058c0cf00c5028e00480f50bae00cc3d5893f1202032405180b10cba15cc2bb806101ce197c11c8073081a122424a85e3127a245c448817f01ee1dec402835501ce10343d58949115a24fc48b81b1148e0fdc20784330566241426a9321088a353207bc2cb1c4628fc6428a4706ee10cc1ad827f120902c62f187ab129222b43208d4d0bca2e0498e94948147039c05880a305c62a5a051c0e70146018207ac0d701ea377c0648de303be376c3bd87ab1282039c1ff836900da37743298d3b29ed03d61d087ab129222b42ec80332c26291c998804081af002407386e700c202cc1c380e700e6103437380d700c103ce2e5803281cf157c07340ed841603da073c061074203b450c80e681db0e840648021032603b407880e780121eac49f865b01cd03c60d88a471ef610cc52840ed874203240108193173603c40d880ed1ef63de2078c7a7127e196c00480e68137286404d40ed83623dec4db82c514a1039e01985d703cd036e2458010819f06c416182bf26be08041e48428805b1bc42219509114e22ac3a88917101a13ca011c5d900650066340868b00ed003e86a90d10b824192001c6310d5a052400387b10fde1e3c00c85a30d52000c3579473002e16a439286370022003c0048dc30046056407d92fb069a209410c8974804749ec15880db2b1d00663f793fc801f003c15386370b4603b400880190936056200cc25b001f008c1a18023003216a43c787ef01aa183c0f2800f089a10346d240198022168c2d480cf003200b41a684bf093a056431785510e8a51ca067c78f0fde0492007d4730f1e1c943f7882f001e51cc28f8529055a126c0ac801080471e3c07382ed0b46033c079872528e600442d480f10a3e14a4a8983ff07da369401181cf0936510c0ac40f186d6039c3c782ed0b46033c0798725087603c2079c0070c2205aa067c0fb0b461ab4076849b01ce1abc00881590c5e1aa4067833f06f903c607192492b35039e35785a30b521ab40738011009a126c0ac80ed8d52290a073c62f01f21c9c2a840e5800e00ca001c0030285036e001886281b3000c8be40d780064d5a066c003075503160018bb28187000c9c740bf80060e9a05ec003050d02d600192788167000c83840a38006238a04fc0030f7901de0018770803b007400f865880e301dc051809f0012009400880b5019208e403889e7016502de8ff8cfa80e3032411c87ab127e224403880b70ef602f4a4c880a817b08e48ff8aca816f33b46f192d715d501c611c87ab128a203405b83bf0bc646148ff805900e233e205bc0c923fe511a05ac00900ee075c50040778146009412d8076812b04c44d0901480ef1e8c2da80a30472027c00480b50192028c11c800900ee010404a8c57202a47fc0988ac880ef03243d58945101a24fc448887d002a028c11c8009004a01dc05b8c1f15622f54ad48be4816f1eac49f887d128a203400a80a30472009403b893d2216002405b8bdb178e46140988aa4816f47fc7d486a317a102d69718ded016747fc80a8cfb02622b42051c00d0049027e35580248127377c05d8bfe804b0024012404f8c3a0042012c08500c20e843d180b3004a175c7b08032804b000c04280a30ef6013c064809300c20e8400a80b5013e31344f282eb004902d605192e90125028e04280b3009e) (ReplayFast.packedGroup 6 0xd68698f9f00de436a011c0210dc20032010c06100d2024c010400d80960032010c40101f20084011813f07e60fdc18c86cb0286042c5284023880203e405580a7004202fc011876f06c60dc40128125015e042c04c86cb006a0fd4432820503fe29446e1805280d303a4011819280c7008c039402d880200b420780bb07e5012e2eb8020801b0034010c0f900d2012c04c80c701a2034c06a80210286030c312404b8802027c025806300d61dbc1f983f706322942035c6350049018e06180b3080201a401180df021600940a1876f09aa045c290852507e64dcc04091df081e02f406780b71e9e01c403182a300d5012e01183c5016a02a408b8143024a14ac02540b5880254cc1fb83f50eda3c22054c1f30b69029e07b810d024901a620080b500c1008e0588023012603e2029c3a51011008e049806103fe008c01280f50b61008e03082050042100402981f50406042c011931903aa0492029c40107ea0fcc15e876f14a2042c012402389aa01841028021004601a407484010f9e042ca88872b03e202049e2931913121204071864126e6014c18e876900c6017c34e80b7237e13ec9b64053881e020407c840107ee1dbc3b4876d06d2049401284d5278a014c7af8f4f063a1a74067407b81ea02a401240238126008a029c40107ee0fd40f8938a804701ec35580530802008c41786350ff1014e03d8401014e03e4011882f00a6148c092876f08aa0fca029c023040a03e4029820103f602a608081030c49029e10280a680f7100437480b5014e01ea042c14521c101ee0048085068e020420080f9105e008c08281070fa258c41fa83f305660af43b783550eda038c09280a909aa54ec0e786a300f604a4067823906f2190c447402381f210040a18023004a02643b5847f0dd204f449290c50cd9050e07c8032812f017c2f18046804f009c0a1407380e6178c04b41478bc6026a09bcfa321ae01bc86f40bb8bb203e204ac0950a7d009e3568205004d01767ac806f2051009e2d186a907c2002402e814b0936409c04e8637004d0276060813520521f8c7ac405d840a002410580bb07c2052402c814d0d56027402e89d300922a240a38136829b0814004820b0176052402c8003094a1aa425a85a307c21fdc3828231029a103c9928a8907f611841918737125a24bc4808891121e054435689d282a318fca4e9415201600fc1c9414d840a002410580bb0d5212d41188003094a1c143c187c512aa255c480890f0e061ab44e9863f293a030480541498b52168c38c406580ca45d20a3c03f02ca0254076812d16e9051687185c120d1050e10280c48023134400841418952004209cc4cd002104d6267801080f301e4008413389560042095c5b70ae100ce2e78032824b1744019411789c600ca086c4e50065042e3038032820f186c01941058c3200ca081c6130065040630b803281ff181401940f9836200ca07bc56d006503d62b38032813b002404e40f183d6396a04ac65b0a65021604285e3012903beaef938d26e9028e04885e3014503b6246801081630184003c003000e02c2053c5b7014d024e2ec85d70141020604085e30125003600694d281d300343cd40e7801a073206bc00d0281033e00687f2819300341e940c5801a292a05dc00d158902de00687228163003451640a7801a37f2051c00d1ac502860068de0813700346754097801a302a04ac00d1905024e0068e20812300346a84085801a3252040c00d1ccd01fe0068cfc80e7003460e4071801a3122035c00d1b1d018e0068ece80bf00347144047801a39ba018c00d1cd500962e6803280472874019401580be01aa009c36900ed003600989670019004e009802300fe03240118d1d01021dec0129499047201cc04080250bae00cc0988061008e00340648009004610340bf8069019e06c400a9461081e34440778d7e804b1dec0308031001a03148bf80231cae011c0208949025633d4012840f148e514a018c047004600240208013001a02044e98031171e33d43d59339230e24fc4a4840f06b2216c44888ad28c20dec22481a10bce051c0e0404780c2008c10293a0802700344b3806103fe004c01192cc802700344b3800d0046021400980c500c1004e0118e57004a0da400940258f5624f488580c90046396c3bd800d26ea443c92b8e550dda53dc72940138f5624fc48b8023001a103c9968349201e0acc0df400d80c20094048800d0312161c0388b46801b018c012808122fe24fc448819500c600940488047002600342eb8097006500360098093008e018c8bf893f01221dec0128081001a08e404a809b03fe2a9204dc00d047202ec71c40138126018c02385e501221dec0128013001a2c640f68b448027020402385e5004a024400680131f09024e01286ab0126508204bd0ef0161024e012895f004a011c031917f127e2244074808106f604a42eb870900650246031917f127e2244023802501020244006823904a247fc2eb8033168e0dd41aa869281230244031917f127a442c49f89171122011c01286ab01020da4049823904a209841bd81330bae00cc3498097273a517c3e1935a812f45fc4a2880d0ade1a8c4d58997131a090c4d84093801a0092031c025001a009403180c90d5601c404987ab129222b402385d700660da404882510d26179497b8b2b1236))) (q (ReplayFast.packedGroup 6 0xa8414b805b01523ddc26280390482394a00ec06b004e01fc00483291cae306c7cd8241098600ec7bb401b80fe009c037804100d605e400c83291cbe395c60d8e330482180c45388eb0f4216142224019808201ac01380190dea394c0898c16803301fc00380410136025c00489811512305c74480138802015a008c0070722408400087112021003e80882d320410036003809728fa22140094007804601ac003800f008a165403f800d002205b4ae3805e8023009c033806b000e003c022906b0b22165403f8093001a037406580df03de36e401e929f051201ec03480b708e64f2c03980a6801f00dc003808b02e605c406e802f023e003c00c8288801f001c0b980df02e256ac065800d001e06cc053400f800e05c4ad5817301be032c0d9800900d61c7c158400d816a3f94003400b8022231ca4e400780c2009c006807f0136001c00587e3098a02940238f968017026c004800b0036001c006807f003a003c041801e801f002404d800b0296001c007837e803b026c004800b0036016400384a5001a01fc0108005003a002c04d8007003d0086026800922020a3c14a808905da2a2200fc00f2195007625a81330ce630a4046401b801a002404d800b0296001c812800f813e02ca006c0090016026c0a5807f000e0034804800f1eb201c400480070136002c006814b2012003c03186370049003e0268001054e0ab414e9011204233cc002400d894a016420a80a30042053c020400b806a002c013807f0136002431b800d25be014a006c00d004e01fc005809b000e01ac00784c5014a0dfc04a90c8801f18dc005803c801b18dc0128631001601fc00681c5007a45140078032801b18dc01286310016009c03f800700d600f48a2801709860384547847b000a02ac057808f061202ec09a8071209e05e4016400b813601fc01387e3009a0d340038009001600d400684010c6e44cc5668203004a006c00f8865017e03e40528f8924a20fac09582ed011202640358077003a1b1c5478bcb00f230345ec8bff00562aa2005d27b013601fc01387e3009a06ec31b8631159a080c0c88025001603048288ffb21ba07640758fa50a120a7440f80290009002e03a807f0136413c8139075015a030c08e8141053a002c00240c38136413c86a857d015902fe86480c1219502f6ac68bca8177001c7cc8fa10bee013a05cce1f1c4e1bec70c40b7ab8e11cc9348575056102b686780ad1f3502d603f8060811f45149c980f28043008405c400d811e0032059c02125f5010e0108042815f008442040ab8042254a054c0210a95029e0108682814b008458a40a380420662050d5c30019027e0108894813716a400640998f5a003204bc7930019024e3c8800c811b00847e9404180420102043c0211a9502160108c5c81031ec4006407980422fa2033c7af0019016e01086c4809306ec0244037811a0032012c00d011a00345b28025001900d65b2800c804b434c01286ad012900960048177006e00940d3806700b6451434b803480b7009401b81a702ee01e4318805b010a00ca03cc06702ee16b2033c021001a00240128037034e05dc2d1806725be29d40e587af013e01e4333854e80f34ee401e4025801a02940f08177215a05bc6d38121001a1e4c1b68077006e05dc2d68631004a02148a280350cca571a033c02102ee084a032c1152b7d00de01b839102ee2b34026829d055a41e47ff80050e2242ea01bc00d01f605dc03285a31b4e2b34a21804d010e02b482990792056007c01b90d300ce042431890e303b601e486d86a9098501e62328513053a0ab400290bb2076087417e81ae80cb05dc07d8065006e021a032c065053a0012032c02113da414c0bb95bd03c6433453a80fb216e4124834810f03a249ec8698065210a41e2032c39903725a6c231846510d6436c8a684bf0af6058a001c049001a000c7ad4049801a16a40498081009209a4010809300823a2c5a34049804200243c28041189a012420a815d00ca506c2fc85fb11522294425889b0f1a442c0be839f073a04cc952807906ba0c2c0bd40938702003400480610b52052c2f380810af61aa41e786af1bbe01841348091801a0084001812d09be369431b872d098a40ac3e682ad00c502062f380611ba601fe2d1800c80e70ffc06c40718cc227848138135205501be3c18785023901ae356800c80c73d6409c902880bf153401e4053898600f2023c66113c2432409a90cc805b3e6486a904f1ff21c4c86b40278d520032011c6af001b0034010c0610416009a006c0c501ce025c03180a305960084023832b0802008c1b4800d010200b406486f101421e142eb950901f24d22010c02101ad011e01080d70162008c0408063008e017c011808100c6014c64d8146808f011c0208c9b00fd008606286ab004100460998010801f003c09a88c480d30214462813921ba419c2e090d880bb01747cc8139219d017606081351f35012e02e9026806324b44958917221603ba006c0c5001a008c1e285a5004d00360628021001a1b94011808100c6012c034806b0062010403f80a106560da4016406b818a008c1e285d701ea03fc07c802480d3025c0628023078a012c4c280e50bb2026a025c04b01ce025a02fc5e300bd012e0628021001a1b9403180230096028a029c5e30121012e0408c9b01ad) (q (ReplayFast.packedGroup 5 0x1bd4099832b001a04dc05490b8800f178c00040058002178c0048061013601ac00080130006009c03f9645000a2b9c5548ae915d61e0c37a800e800b0024030809b00d6000400980050006009c03f8131017a321463e8c8100de001a009c095007e036cb21401180c201ac24d8001004e01fc04d9027007e036c7de8011013a384437a8025024640b2002c06100d6126c0018001004e01fc04d80090296001400a84a515121c144e984b5046201bc01f800e800f001c03f809b012e002437a800f010a004c628400fa93a18fc47f890111f224b433b94f502660232001c061004e005c0508111000600040358011001e178c70e8e270dde388a00bc00300020184035809b0012052c252849b002b409c008c03f0a29000e00180058012018404d814b000201ac013807f000a025401f80db1c222df40488c7a800b0184035849b0012026c0a58001004e01fc813870513a612d411890d702ce005c02890cf025e04c40414003800201840358027014204440018005007e003c2f180b90dea04ea007c49b21ad0016030802701420444000806b00fe026c00480150936435c04a80db026238346f4902d026601f2001c0a10012171c24d90d7007e1212000c06100d6009c03f8009000232346498c970232321c31f813320162434480816529390006030804100d6009c03f862b0002000c024800f26ba4d547eb8411133e2e2431f8004801f018403f8007004e000c037806b081a028408886890936435c0078e571ca6376472a80510c861cd41b48030801f01bc07684910b3e374c6ee863f0266402c1b4890f00d9000e030806b004e01fc71b80f11cc604cc00180a102221a2486f8661009e435a001c00317310006030804100d6009c03f80011c6e39b40788c1f1cc604cc3c4832b0c7e180c3eb88a711d624343ac8359088619ec093858280030184020806b004e026c0008af315ee2bc402a8aaa80030184024804100d6009c03f862b0032000460b8c151836303c4dd863f026600168058707121a244c48785fb0bee17e448088ad125e52748b6885901da17a40c2400180c201ac013807f001a007c000800500e2126c02540058136002407e400180c2003400f800f00d6009c03f8001052e016c0548005098a0044808902d205209043398e52801f001c04d807f012e09f4035802700121834ac780710095000600680270022003c0004011800e01fc04b8369019a026c0048697008600f2006c0090136013415682a7053a0014006806500210066030806b004e01fc04d801b003a0a9c3f180190652395c08d8c1a803b018400c801c803f018400e804100d6009c03f832b1f1e) (ReplayFast.packedGroup 2 0x4080b10046018403f809b0012009c03580010006126c002801125be130c003800f007e433c00582ef1811002e035849b004e01fc004800d0cc6017463a800b18f9003e0038061004e01fc004809b000a004496f84c300d6126c0018e151c1a37a40438e11180e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37240 : (runProg 6 (evenMask 217) (s37240,get4 s37240 0) p37240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h80 h84 h93 h100 h102 h106 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37240 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R Z7000 u28 28),(R u1 Z4 1)⟩,⟨(R u80 Z798 80),Z4434,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5259 u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2426,(R Z5732 u102 102),Z2426,Z2426⟩⟩,⟨⟨(R Z165 u20 20),Z3531,Z7543,(R Z165 u20 20)⟩,⟨(R u84 Z948 84),Z4711,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1704 65),(R Z5370 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2643 116),Z5815,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3776,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1139 7),Z4875,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z1942 46),Z5473,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2847,Z6214,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z573 80),Z4022,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1326,(R Z5008 u102 102),Z1326,Z1326⟩,⟨(R Z2212 u44 44),Z5642,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3022 57),Z6811,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3373,(R Z7118 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R (R Z4514 u102 102) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1577 u29 29),Z5277,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2449,(R Z5748 u102 102),Z2449,Z2449⟩⟩,⟨⟨Z269,Z3611,Z7607,Z269⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4750,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5393,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 Z2694 116),Z5835,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3821,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z4928,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z5496,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2866,Z6514,Z2866,Z2866⟩⟩,⟨⟨Z599,(R Z4082 u106 106),Z599,Z599⟩,⟨(R Z1365 u28 28),Z5034,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2241,(R (R Z5661 u100 100) u102 102),Z2241,Z2241⟩,⟨Z3069,(R Z6845 u28 28),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3425,Z7204,(R u1 Z40 1)⟩,⟨Z882,(R Z4551 u102 102),Z882,Z882⟩,⟨Z1606,Z5306,Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R Z5765 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3649,Z7707,(R u7 Z315 7)⟩,⟨Z1056,Z4794,Z1056,Z1056⟩,⟨(R Z1814 u100 100),(R Z5432 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2746,Z5861,Z2746,Z2746⟩⟩,⟨⟨Z478,Z3860,Z478,Z478⟩,⟨(R u84 Z1219 84),Z4950,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2052,(R Z5597 u100 100),Z2052,Z2052⟩,⟨(R u116 Z2909 116),Z6678,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4221,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u84 Z1422 84),Z5054,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,(R Z5696 u100 100),Z2310,Z2310⟩,⟨Z3231,Z6887,Z3231,Z3231⟩⟩⟩,⟨⟨⟨Z87,Z3491,(R Z7322 u28 28),Z87⟩,⟨(R u84 Z906 84),Z4628,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1654,Z5348,Z1654,Z1654⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5781 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z3710,(R Z7754 u28 28),(R u71 Z332 71)⟩,⟨Z1106,(R (R Z4849 u102 102) u106 106),Z1106,Z1106⟩,⟨Z1908,(R Z5457 u102 102),Z1908,Z1908⟩,⟨(R u126 Z2803 126),Z6006,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z515,Z3915,Z515,Z515⟩,⟨(R u121 Z1265 121),Z4985,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2097 57),(R Z5614 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2952 121),Z6743,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4330 u106 106),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u84 Z1438 84),Z5217,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5715 u102 102) u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R Z3261 u125 125),Z6910,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3328,(R Z7043 u28 28),(R u1 Z12 1)⟩,⟨(R u80 Z802 80),(R (R Z4469 u100 100) u102 102),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u126 Z1544 126),(R Z5263 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2430,(R Z5736 u102 102),Z2430,Z2430⟩⟩,⟨⟨Z194,Z3547,(R Z7568 u28 28),Z194⟩,⟨Z969,Z4734,Z969,Z969⟩,⟨Z1720,(R Z5374 u106 106),Z1720,Z1720⟩,⟨(R u116 Z2647 116),Z5820,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3783,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),Z4890,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z5480,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2851,Z6374,Z2851,Z2851⟩⟩,⟨⟨(R u80 Z578 80),Z4042,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1337,(R Z5012 u106 106),Z1337,Z1337⟩,⟨(R u108 Z2217 108),Z5649,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u57 Z3032 57),Z6822,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,(R Z7130 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4523 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u93 Z1582 93),Z5285,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2453,(R Z5752 u102 102),Z2453,Z2453⟩⟩,⟨⟨Z287,Z3616,(R Z7633 u28 28),Z287⟩,⟨(R u84 Z1013 84),(R Z4773 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1768,Z5398,Z1768,Z1768⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5844,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z440,Z3825,Z440,Z440⟩,⟨Z1196,Z4935,Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z5502,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2874,(R Z6550 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u93 Z628 93),Z4099,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1373,Z5038,Z1373,Z1373⟩,⟨(R u108 Z2287 108),(R (R Z5665 u100 100) u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6857,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,Z7227,(R u1 Z44 1)⟩,⟨(R Z887 u20 20),(R Z4564 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5312,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z5769 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3661,(R Z7733 u28 28),(R u71 Z319 71)⟩,⟨Z1072,Z4800,Z1072,Z1072⟩,⟨Z1819,Z5441,Z1819,Z1819⟩,⟨Z2752,Z5869,Z2752,Z2752⟩⟩,⟨⟨(R Z488 u106 106),Z3864,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1223,(R Z4956 u106 106),Z1223,Z1223⟩,⟨Z2064,(R Z5601 u102 102),Z2064,Z2064⟩,⟨(R u116 Z2917 116),Z6720,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u80 Z689 80),Z4239,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1426,(R Z5196 u100 100),Z1426,Z1426⟩,⟨Z2339,(R Z5701 u100 100),Z2339,Z2339⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6891 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R Z7357 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,Z4647,Z910,Z910⟩,⟨(R u1 Z1668 1),(R Z5355 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2599 116),(R Z5785 u106 106),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3716,Z7798,(R u7 Z337 7)⟩,⟨Z1119,(R Z4856 u102 102),Z1119,Z1119⟩,⟨(R Z1920 u102 102),(R Z5461 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2816 126),Z6030,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z529,Z3947,Z529,Z529⟩,⟨(R u121 (R u93 Z1274 93) 121),Z4990,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2123 121),Z5624,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),Z6756,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4339,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1484 93),(R Z5236 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u46 Z2370 46),(R Z5719 u102 102),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R u126 Z3293 126),(R Z6961 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3341,(R Z7085 u28 28),(R u1 Z16 1)⟩,⟨(R u80 Z806 80),(R (R Z4474 u100 100) u106 106),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1558,(R Z5269 u106 106),Z1558,Z1558⟩,⟨Z2437,(R Z5740 u102 102),Z2437,Z2437⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3564,(R Z7589 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4740 u102 102),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1729,(R Z5378 u106 106),Z1729,Z1729⟩,⟨Z2652,Z5824,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z401 1),Z3789,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1161 71),Z4897,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z5484,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2856,Z6406,Z2856,Z2856⟩⟩,⟨⟨(R u80 Z583 80),Z4059,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1341,(R Z5016 u106 106),Z1341,Z1341⟩,⟨(R u108 Z2222 108),(R (R (R Z5653 u100 100) u102 102) u106 106),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3047 121),Z6831,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,Z7145,(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R Z4531 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1589,Z5289,Z1589,Z1589⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z5756 u106 106),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩⟩,⟨⟨(R Z296 u102 102),Z3632,Z7662,(R Z296 u102 102)⟩,⟨(R u84 Z1017 84),Z4783,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1787,Z5402,Z1787,Z1787⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5849,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z456,Z3829,Z456,Z456⟩,⟨(R Z1203 u20 20),(R Z4940 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2035,Z5507,Z2035,Z2035⟩,⟨Z2878,Z6602,Z2878,Z2878⟩⟩,⟨⟨(R u93 Z635 93),Z4112,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1386,Z5044,Z1386,Z1386⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),(R (R Z5669 u100 100) u106 106),(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6863,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3443,(R Z7250 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),(R Z4571 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u80 Z1638 80),Z5320,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2547 121),(R Z5773 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3668,(R Z7742 u28 28),(R u71 Z324 71)⟩,⟨Z1082,Z4810,Z1082,Z1082⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5448 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2761,Z5958,Z2761,Z2761⟩⟩,⟨⟨(R Z492 u106 106),Z3880,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1228,Z4963,Z1228,Z1228⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5606 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z2939 57),Z6726,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z705,(R Z4272 u102 102),Z705,Z705⟩,⟨Z1430,Z5203,Z1430,Z1430⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5707 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3247,Z6895,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3517,(R Z7502 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z4659,Z935,Z935⟩,⟨(R u65 Z1689 65),(R Z5362 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,Z5789,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z344 7),Z3743,Z7809,(R u7 Z344 7)⟩,⟨Z1125,(R Z4862 u106 106),Z1125,Z1125⟩,⟨Z1925,(R Z5465 u106 106),Z1925,Z1925⟩,⟨Z2827,Z6114,Z2827,Z2827⟩⟩,⟨⟨Z543,Z3990,Z543,Z543⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5000 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2131 u106 106),Z5628,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6772,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z751 71),Z4359,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5246,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2407,(R Z5724 u102 102),Z2407,Z2407⟩,⟨(R u126 Z3303 126),Z6977,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,Z7100,(R u65 Z20 65)⟩,⟨(R u80 Z810 80),(R Z4490 u100 100),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1563,(R Z5273 u106 106),Z1563,Z1563⟩,⟨Z2441,(R Z5744 u102 102),Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3572,(R Z7594 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1004 84),Z4746,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1735,Z5382,Z1735,Z1735⟩,⟨Z2658,Z5829,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z421 65),Z3805,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z4922,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z5488,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2862,(R Z6494 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u108 Z588 108),(R Z4075 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1358,(R Z5020 u106 106),Z1358,Z1358⟩,⟨Z2230,(R (R Z5657 u100 100) u102 102),Z2230,Z2230⟩,⟨(R u121 Z3057 121),(R Z6840 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3415,Z7155,(R u1 Z36 1)⟩,⟨Z864,(R Z4543 u102 102),Z864,Z864⟩,⟨(R u93 Z1594 93),Z5297,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z5761 u106 106),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩⟩,⟨⟨(R u7 Z306 7),Z3642,(R Z7690 u28 28),(R u7 Z306 7)⟩,⟨Z1046,(R Z4788 u102 102),Z1046,Z1046⟩,⟨Z1791,Z5411,Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),Z5856,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z462,Z3839,Z462,Z462⟩,⟨Z1212,Z4945,Z1212,Z1212⟩,⟨Z2044,(R Z5593 u100 100),Z2044,Z2044⟩,⟨(R (R Z2901 u52 52) u54 54),Z6634,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨Z647,(R Z4211 u102 102),Z647,Z647⟩,⟨Z1391,Z5049,Z1391,Z1391⟩,⟨(R u46 Z2297 46),(R Z5679 u100 100),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 Z3206 126),Z6875,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3449,Z7265,(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R Z4579 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u80 Z1646 80),(R Z5342 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2556,(R Z5777 u106 106),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z328 71),Z3691,(R Z7748 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4837,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1893,(R Z5453 u100 100),Z1893,Z1893⟩,⟨(R Z2769 u125 125),Z5986,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z499,Z3884,Z499,Z499⟩,⟨(R u57 Z1244 57),(R Z4980 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,(R Z5610 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z6738 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4284,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1434 84),(R Z5211 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5711 u102 102) u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3257,Z6903,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z159,Z3524,(R Z7526 u28 28),Z159⟩,⟨Z943,Z4679,Z943,Z943⟩,⟨(R u65 Z1698 65),(R Z5366 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z5794,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z364 71),Z3756,Z7824,(R u71 Z364 71)⟩,⟨Z1129,(R Z4866 u106 106),Z1129,Z1129⟩,⟨Z1931,(R Z5469 u106 106),Z1931,Z1931⟩,⟨Z2832,Z6178,Z2832,Z2832⟩⟩,⟨⟨Z548,(R Z4007 u102 102),Z548,Z548⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5004 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5637,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3018,Z6797,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z794 80),(R Z4427 u102 102),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5253 u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2418,(R Z5728 u102 102),Z2418,Z2418⟩,⟨Z3315,(R Z6993 u28 28),Z3315,Z3315⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,Z7009,(R u1 Z5 1)⟩,⟨(R u80 Z799 80),Z4438,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u126 Z1539 126),(R Z5260 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2427,(R Z5733 u102 102),Z2427,Z2427⟩⟩,⟨⟨(R Z166 u20 20),Z3534,Z7547,(R Z166 u20 20)⟩,⟨(R u84 Z950 84),Z4719,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1706,(R Z5371 u102 102),Z1706,Z1706⟩,⟨(R u116 Z2644 116),Z5816,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3778,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1141 7),Z4876,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z5474,Z1977,Z1977⟩,⟨Z2848,Z6358,Z2848,Z2848⟩⟩,⟨⟨Z575,Z4030,Z575,Z575⟩,⟨Z1328,(R Z5009 u102 102),Z1328,Z1328⟩,⟨(R Z2213 u44 44),Z5644,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3029 57),Z6813,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3375,Z7123,(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R (R Z4515 u102 102) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1579 u29 29),Z5278,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2450,(R Z5749 u102 102),Z2450,Z2450⟩⟩,⟨⟨Z270,Z3613,Z7613,Z270⟩,⟨(R u84 Z1010 84),Z4768,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5394,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5836,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3822,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z4929,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5498,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2868,Z6530,Z2868,Z2868⟩⟩,⟨⟨(R Z620 u29 29),(R Z4083 u106 106),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1366 u28 28),Z5035,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2274 108),(R (R Z5662 u100 100) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3071,(R Z6847 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,Z7208,(R u1 Z41 1)⟩,⟨Z883,(R Z4558 u106 106),Z883,Z883⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5307,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z5766 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3651,Z7713,(R u7 Z316 7)⟩,⟨(R u93 Z1058 93),Z4796,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1815 u100 100),(R Z5433 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2748,Z5864,Z2748,Z2748⟩⟩,⟨⟨Z480,Z3861,Z480,Z480⟩,⟨(R u84 Z1220 84),Z4951,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2053,(R (R Z5598 u102 102) u106 106),Z2053,Z2053⟩,⟨(R u116 Z2910 116),Z6713,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u80 Z679 80),Z4222,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1423,Z5055,Z1423,Z1423⟩,⟨Z2313,(R Z5697 u100 100),Z2313,Z2313⟩,⟨(R (R Z3232 u61 61) u64 64),Z6888,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7336,Z88⟩,⟨Z907,Z4639,Z907,Z907⟩,⟨Z1659,Z5351,Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5782 u106 106),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z333 71),Z3712,(R Z7760 u28 28),(R u71 Z333 71)⟩,⟨Z1109,(R Z4851 u102 102),Z1109,Z1109⟩,⟨Z1911,(R Z5458 u102 102),Z1911,Z1911⟩,⟨(R u126 Z2807 126),Z6010,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z519,(R Z3927 u100 100),Z519,Z519⟩,⟨(R u121 (R u93 Z1268 93) 121),Z4986,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u57 Z2099 57),(R Z5615 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2953 121),Z6745,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4331 u106 106),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1443,Z5220,Z1443,Z1443⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5716 u102 102) u106 106),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R Z3263 u125 125),Z6920,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3333,Z7048,(R u1 Z13 1)⟩,⟨(R u80 Z803 80),(R (R Z4470 u100 100) u102 102),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u126 Z1545 126),(R Z5266 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2431,(R Z5737 u102 102),Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3550,(R Z7578 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),Z4736,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1723,(R Z5375 u106 106),Z1723,Z1723⟩,⟨(R u116 Z2648 116),Z5821,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3784,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z4893,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z5481,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2853,Z6382,Z2853,Z2853⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z4055,(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨Z1338,(R Z5013 u106 106),Z1338,Z1338⟩,⟨(R u108 Z2219 108),Z5650,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u57 Z3033 57),Z6823,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,(R Z7132 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4527 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u93 Z1583 93),Z5286,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2454,(R Z5753 u106 106),Z2454,Z2454⟩⟩,⟨⟨Z290,Z3617,(R Z7644 u28 28),Z290⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4774 u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1773,Z5399,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5846,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z446,Z3826,Z446,Z446⟩,⟨Z1197,Z4936,Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z5504,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2875,(R Z6558 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z629,Z4104,Z629,Z629⟩,⟨Z1375,Z5039,Z1375,Z1375⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R (R Z5666 u100 100) u106 106),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6858,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,Z7241,(R u1 Z45 1)⟩,⟨(R Z888 u20 20),(R Z4566 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1633,(R Z5315 u100 100),Z1633,Z1633⟩,⟨(R u121 Z2541 121),(R Z5770 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3663,(R Z7734 u28 28),(R u71 Z320 71)⟩,⟨Z1076,(R Z4802 u102 102),Z1076,Z1076⟩,⟨Z1822,Z5442,Z1822,Z1822⟩,⟨Z2755,Z5870,Z2755,Z2755⟩⟩,⟨⟨(R Z489 u106 106),Z3866,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1224,Z4958,Z1224,Z1224⟩,⟨Z2076,(R Z5602 u102 102),Z2076,Z2076⟩,⟨(R u116 Z2921 116),(R Z6721 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u80 Z690 80),Z4251,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1427,(R Z5197 u102 102),Z1427,Z1427⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5702 u100 100),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3242,Z6892,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3503,Z7370,(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,Z4650,Z915,Z915⟩,⟨(R u1 Z1672 1),(R Z5356 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),(R Z5786 u106 106),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3718,Z7800,(R u7 Z338 7)⟩,⟨Z1121,(R Z4858 u102 102),Z1121,Z1121⟩,⟨(R Z1921 u102 102),(R Z5462 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2821 u102 102),Z6046,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z535,Z3951,Z535,Z535⟩,⟨(R u121 Z1276 121),(R (R Z4991 u100 100) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z5625,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),Z6757,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4342,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1485 93),(R Z5237 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2401,(R Z5720 u102 102),Z2401,Z2401⟩,⟨(R u126 Z3294 126),(R Z6972 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3351,Z7087,(R u1 Z17 1)⟩,⟨(R u80 Z807 80),(R (R Z4475 u100 100) u106 106),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1559,(R Z5270 u106 106),Z1559,Z1559⟩,⟨Z2438,(R Z5741 u102 102),Z2438,Z2438⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3566,(R Z7590 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1001 84),(R Z4741 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1731,(R Z5379 u106 106),Z1731,Z1731⟩,⟨Z2655,Z5825,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z402 1),Z3792,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1163 71),Z4898,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z5485,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2858,(R Z6410 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u80 Z584 80),Z4063,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1352,(R Z5017 u106 106),Z1352,Z1352⟩,⟨(R u108 Z2223 108),(R (R Z5654 u100 100) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3048 121),Z6832,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3388,Z7147,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4535 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u93 Z1590 93),Z5291,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2489 80),(R Z5758 u106 106),(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R Z297 u102 102),Z3633,Z7667,(R Z297 u102 102)⟩,⟨Z1023,Z4784,Z1023,Z1023⟩,⟨Z1788,Z5405,Z1788,Z1788⟩,⟨Z2719,Z5851,Z2719,Z2719⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨(R Z1205 u20 20),(R Z4941 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2036,(R (R Z5587 u100 100) u102 102),Z2036,Z2036⟩,⟨Z2888,Z6610,Z2888,Z2888⟩⟩,⟨⟨(R u93 Z637 93),Z4119,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1388,Z5046,Z1388,Z1388⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z5670 u100 100) u106 106),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u126 Z3200 126),Z6864,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3445,(R Z7252 u28 28),(R u65 Z65 65)⟩,⟨Z897,(R Z4574 u106 106),Z897,Z897⟩,⟨(R u80 Z1640 80),Z5321,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2548 121),(R Z5774 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3670,(R Z7743 u28 28),(R u71 Z325 71)⟩,⟨Z1088,(R Z4828 u106 106),Z1088,Z1088⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5449 u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2764,Z5962,Z2764,Z2764⟩⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,⟨Z1232,Z4964,Z1232,Z1232⟩,⟨(R Z2080 u102 102),(R Z5607 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2941 57),Z6731,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4274 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1431 84),Z5206,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2347 u125 125),(R (R Z5708 u102 102) u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3254,Z6896,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3519,(R Z7512 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),Z4662,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1692 65),(R (R Z5363 u102 102) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z5791,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z3752,Z7811,(R u71 Z361 71)⟩,⟨Z1126,(R Z4863 u106 106),Z1126,Z1126⟩,⟨(R u46 Z1926 46),(R Z5466 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2828,(R Z6130 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z544,Z3998,Z544,Z544⟩,⟨Z1288,(R Z5001 u100 100),Z1288,Z1288⟩,⟨(R u46 Z2141 46),Z5629,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6794,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 Z785 80),Z4362,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5247 u100 100) u102 102),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2408,(R Z5725 u102 102),Z2408,Z2408⟩,⟨(R u126 Z3304 126),(R Z6982 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z7102,(R u65 Z21 65)⟩,⟨Z811,(R Z4497 u100 100),Z811,Z811⟩,⟨Z1571,(R Z5274 u106 106),Z1571,Z1571⟩,⟨Z2443,(R Z5745 u102 102),Z2443,Z2443⟩⟩,⟨⟨Z247,Z3575,(R Z7596 u28 28),Z247⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4747,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5390,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2659,Z5831,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z422 65),Z3806,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R Z4925 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z5490,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2863,Z6502,Z2863,Z2863⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R Z4077 u102 102),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨Z1361,Z5021,Z1361,Z1361⟩,⟨Z2233,(R (R Z5658 u100 100) u102 102),Z2233,Z2233⟩,⟨(R u121 Z3058 121),(R Z6841 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,Z7158,(R u1 Z37 1)⟩,⟨Z869,(R Z4546 u102 102),Z869,Z869⟩,⟨(R u93 Z1595 93),Z5299,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2500 80),(R Z5762 u106 106),(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨(R u7 Z309 7),Z3644,(R Z7692 u28 28),(R u7 Z309 7)⟩,⟨(R Z1049 u29 29),(R Z4789 u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1805,Z5412,Z1805,Z1805⟩,⟨(R (R Z2743 u54 54) u61 61),Z5857,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,⟨(R u84 Z1213 84),Z4946,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2047,(R Z5594 u100 100),Z2047,Z2047⟩,⟨(R (R Z2902 u54 54) u64 64),Z6642,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z652,(R Z4213 u106 106),Z652,Z652⟩,⟨Z1392,Z5050,Z1392,Z1392⟩,⟨(R u46 Z2299 46),(R Z5685 u100 100),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u126 Z3208 126),Z6877,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,Z7267,(R u65 Z69 65)⟩,⟨(R u84 Z903 84),(R Z4583 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u80 Z1649 80),Z5344,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2560,(R Z5778 u106 106),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z329 71),Z3694,(R Z7749 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4838 u100 100) u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1894,(R (R Z5454 u102 102) u106 106),Z1894,Z1894⟩,⟨(R Z2770 u125 125),(R Z5990 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨(R u57 Z1245 57),(R Z4981 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2086 57),(R Z5611 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6739,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z723 7),Z4303,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1435 84),(R Z5212 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5712 u102 102) u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R Z3258 u125 125),Z6905,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3527,Z7532,(R Z162 u20 20)⟩,⟨(R u84 Z944 84),Z4683,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1700 65),(R Z5367 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),Z5800,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3757,Z7826,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1132 7),(R Z4867 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z1935 46),(R Z5470 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2836,(R Z6194 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4010 u106 106),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5005 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2189,Z5638,Z2189,Z2189⟩,⟨(R u57 Z3019 57),Z6798,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 Z795 80),(R Z4429 u106 106),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5256 u100 100),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2420,(R Z5729 u102 102),Z2420,Z2420⟩,⟨Z3317,(R Z6994 u28 28),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,Z7017,(R u1 Z6 1)⟩,⟨(R u80 Z800 80),Z4442,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u126 Z1541 126),(R Z5261 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2428,(R Z5734 u102 102),Z2428,Z2428⟩⟩,⟨⟨(R u84 Z181 84),Z3545,Z7552,(R u84 Z181 84)⟩,⟨(R u84 Z952 84),Z4722,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1712,(R Z5372 u102 102),Z1712,Z1712⟩,⟨(R u116 Z2645 116),Z5818,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3780,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z4882,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z5476,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2849,(R Z6362 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u108 Z576 108),Z4034,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1331,(R Z5010 u102 102),Z1331,Z1331⟩,⟨(R Z2214 u44 44),Z5645,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u57 Z3030 57),Z6818,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,(R Z7128 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z4516 u102 102) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u93 Z1580 93),Z5281,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2451,(R Z5750 u102 102),Z2451,Z2451⟩⟩,⟨⟨Z272,Z3614,Z7615,Z272⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4769,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),Z5395,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u116 Z2697 116),Z5837,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3823,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1186,Z4932,Z1186,Z1186⟩,⟨(R u71 Z2019 71),Z5500,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2872,(R Z6538 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z621,Z4091,Z621,Z621⟩,⟨Z1368,Z5036,Z1368,Z1368⟩,⟨(R u108 Z2275 108),(R (R Z5663 u100 100) u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6849,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3428,(R Z7217 u28 28),(R u1 Z42 1)⟩,⟨Z884,(R Z4559 u106 106),Z884,Z884⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5309,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),(R Z5767 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3656,Z7715,(R u7 Z317 7)⟩,⟨(R u93 Z1064 93),Z4797,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1816 u100 100),Z5435,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2749,Z5866,Z2749,Z2749⟩⟩,⟨⟨Z483,Z3862,Z483,Z483⟩,⟨(R u84 Z1221 84),Z4953,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2054,(R Z5599 u102 102),Z2054,Z2054⟩,⟨Z2914,Z6717,Z2914,Z2914⟩⟩,⟨⟨(R u80 Z680 80),Z4227,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1424,Z5056,Z1424,Z1424⟩,⟨Z2332,(R Z5698 u100 100),Z2332,Z2332⟩,⟨(R (R Z3233 u61 61) u64 64),Z6889,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3498,(R Z7354 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,Z4640,Z908,Z908⟩,⟨(R u1 Z1663 1),(R (R Z5352 u100 100) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2589 116),(R Z5783 u106 106),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z334,Z3713,Z7769,Z334⟩,⟨Z1112,(R Z4853 u102 102),Z1112,Z1112⟩,⟨Z1914,(R Z5459 u102 102),Z1914,Z1914⟩,⟨(R u126 Z2809 126),Z6018,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z522,(R Z3931 u102 102),Z522,Z522⟩,⟨(R u121 Z1270 121),Z4987,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2105,(R Z5616 u106 106),Z2105,Z2105⟩,⟨(R u121 Z2955 121),Z6747,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4332 u106 106),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u93 Z1475 93),Z5221,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5717 u102 102),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R u126 Z3291 126),(R Z6949 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3335,Z7083,(R u1 Z14 1)⟩,⟨(R u80 Z804 80),(R (R Z4471 u100 100) u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u126 Z1546 126),(R Z5267 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2433,(R Z5738 u102 102),Z2433,Z2433⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3551,Z7581,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z4738,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1724,(R Z5376 u106 106),Z1724,Z1724⟩,⟨(R u116 Z2649 116),Z5822,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z396 1),Z3786,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1149 7),Z4894,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5482,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2854,Z6390,Z2854,Z2854⟩⟩,⟨⟨(R u108 Z581 108),Z4056,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1339,(R Z5014 u106 106),Z1339,Z1339⟩,⟨(R u108 Z2220 108),Z5651,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u57 Z3034 57),Z6824,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,(R Z7136 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4528 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1586,Z5287,Z1586,Z1586⟩,⟨(R u46 Z2456 46),(R Z5754 u106 106),(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨Z294,Z3619,(R Z7645 u28 28),Z294⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4776,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1779,Z5400,Z1779,Z1779⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5847,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z452,Z3827,Z452,Z452⟩,⟨Z1198,Z4937,Z1198,Z1198⟩,⟨Z2030,Z5505,Z2030,Z2030⟩,⟨Z2876,(R Z6566 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u93 Z631 93),Z4107,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1379,Z5040,Z1379,Z1379⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),(R (R Z5667 u100 100) u106 106),(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6860,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,(R Z7248 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),(R Z4567 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u80 Z1635 80),(R Z5317 u106 106),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2542 121),(R Z5771 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3665,(R Z7736 u28 28),(R u71 Z321 71)⟩,⟨Z1077,(R Z4803 u106 106),Z1077,Z1077⟩,⟨Z1825,(R (R Z5443 u100 100) u102 102),Z1825,Z1825⟩,⟨Z2757,Z5871,Z2757,Z2757⟩⟩,⟨⟨(R Z490 u106 106),Z3868,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1225 84),Z4960,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5604 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u116 Z2923 116),Z6723,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4265 u100 100),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u84 Z1428 84),(R Z5198 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5704 u100 100),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3245,Z6893,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3505,Z7372,(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z4651,Z917,Z917⟩,⟨(R u1 Z1674 1),(R Z5357 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2611,(R Z5787 u106 106),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z340 7),Z3719,Z7802,(R u7 Z340 7)⟩,⟨Z1123,(R Z4859 u106 106),Z1123,Z1123⟩,⟨(R Z1922 u102 102),(R Z5463 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2825,(R Z6062 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z540,Z3974,Z540,Z540⟩,⟨(R u121 Z1277 121),(R (R Z4992 u100 100) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z5626,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z6759,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4346,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1487 93),Z5239,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2402,(R Z5722 u102 102),Z2402,Z2402⟩,⟨(R u126 Z3301 126),Z6975,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z7090,(R u1 Z18 1)⟩,⟨(R u80 Z808 80),(R (R Z4476 u100 100) u106 106),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1560,(R Z5271 u106 106),Z1560,Z1560⟩,⟨Z2439,(R Z5742 u102 102),Z2439,Z2439⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3568,(R Z7591 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),Z4742,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1732,(R Z5380 u106 106),Z1732,Z1732⟩,⟨Z2656,Z5826,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z415 65),Z3801,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z4900,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z5486,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2859,Z6418,Z2859,Z2859⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z4071,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨Z1353,(R Z5018 u106 106),Z1353,Z1353⟩,⟨(R u108 Z2224 108),(R (R Z5655 u100 100) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z3055 121),Z6834,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3390,Z7149,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z4539 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u93 Z1591 93),Z5294,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2490 80),(R Z5759 u106 106),(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨(R Z298 u102 102),Z3635,Z7668,(R Z298 u102 102)⟩,⟨Z1030,Z4786,Z1030,Z1030⟩,⟨Z1789,Z5407,Z1789,Z1789⟩,⟨Z2735,Z5853,Z2735,Z2735⟩⟩,⟨⟨Z460,Z3833,Z460,Z460⟩,⟨(R Z1207 u20 20),(R Z4942 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2041,(R (R Z5588 u100 100) u106 106),Z2041,Z2041⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6618,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4191,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1389,Z5047,Z1389,Z1389⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),(R (R Z5671 u100 100) u106 106),(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,⟨(R u126 Z3201 126),Z6866,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R Z7256 u28 28),(R u65 Z66 65)⟩,⟨Z899,(R Z4575 u106 106),Z899,Z899⟩,⟨(R u80 Z1642 80),(R Z5340 u100 100),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2550 121),(R Z5775 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3689,(R Z7745 u28 28),(R u71 Z326 71)⟩,⟨(R Z1097 u30 30),Z4830,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1871,(R Z5450 u100 100),Z1871,Z1871⟩,⟨(R Z2766 u125 125),Z5974,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z496,Z3882,Z496,Z496⟩,⟨Z1235,Z4965,Z1235,Z1235⟩,⟨(R Z2081 u100 100),(R Z5608 u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2945 57),Z6735,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4275 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1432,Z5207,Z1432,Z1432⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5709 u102 102) u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3255,Z6898,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z141,Z3521,(R Z7523 u28 28),Z141⟩,⟨(R Z940 u20 20),Z4666,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5364 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,Z5792,Z2633,Z2633⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3753,Z7818,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1127,(R Z4864 u106 106),Z1127,Z1127⟩,⟨Z1928,(R Z5467 u106 106),Z1928,Z1928⟩,⟨Z2830,Z6138,Z2830,Z2830⟩⟩,⟨⟨Z545,(R Z4002 u100 100),Z545,Z545⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5002 u102 102) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2143 46),Z5630,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6795,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 Z788 80),(R Z4421 u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5248 u100 100) u106 106),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2411,(R Z5726 u102 102),Z2411,Z2411⟩,⟨(R u126 Z3305 126),Z6987,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7107,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z4510 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1572,(R Z5275 u106 106),Z1572,Z1572⟩,⟨Z2444,(R Z5746 u102 102),Z2444,Z2444⟩⟩,⟨⟨Z267,Z3609,Z7598,Z267⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4748,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5391,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2665,Z5832,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z424 65),Z3809,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R Z4926 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z5492,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2864,Z6506,Z2864,Z2864⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R Z4079 u102 102),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨(R Z1362 u28 28),Z5029,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2234,(R (R Z5659 u100 100) u102 102),Z2234,Z2234⟩,⟨(R u121 Z3059 121),(R Z6842 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3422,Z7181,(R u1 Z38 1)⟩,⟨Z871,(R Z4547 u102 102),Z871,Z871⟩,⟨Z1597,Z5302,Z1597,Z1597⟩,⟨Z2507,(R Z5763 u106 106),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z312 7),Z3645,Z7698,(R u7 Z312 7)⟩,⟨(R u93 Z1051 93),Z4790,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1808,Z5416,Z1808,Z1808⟩,⟨(R (R Z2744 u54 54) u61 61),Z5858,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z472,Z3858,Z472,Z472⟩,⟨(R u84 Z1215 84),Z4947,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2048,(R Z5595 u100 100),Z2048,Z2048⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6654,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z657,(R Z4215 u106 106),Z657,Z657⟩,⟨Z1393,Z5052,Z1393,Z1393⟩,⟨(R u46 Z2300 46),(R Z5686 u100 100),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6884,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z7273,(R u65 Z70 65)⟩,⟨(R u84 Z904 84),(R Z4587 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u80 Z1651 80),Z5346,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5779 u106 106),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z3696,(R Z7751 u28 28),(R u71 Z330 71)⟩,⟨Z1103,(R (R Z4839 u100 100) u106 106),Z1103,Z1103⟩,⟨Z1895,(R Z5455 u102 102),Z1895,Z1895⟩,⟨(R Z2771 u125 125),Z5998,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z503,Z3886,Z503,Z503⟩,⟨(R u57 Z1250 57),Z4983,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2089 57),(R Z5612 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z6740,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4311,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1436,Z5214,Z1436,Z1436⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5713 u102 102) u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R Z3259 u125 125),Z6906,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨Z163,Z3528,Z7539,Z163⟩,⟨(R u84 Z945 84),Z4691,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1701 65),(R Z5368 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),Z5810,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3763,Z7834,(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z4868,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,(R Z5471 u106 106),Z1937,Z1937⟩,⟨Z2837,Z6202,Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4011 u106 106),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1317,(R Z5006 u102 102),Z1317,Z1317⟩,⟨Z2207,Z5639,Z2207,Z2207⟩,⟨(R u57 Z3020 57),(R Z6808 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z796 80),(R Z4431 u106 106),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5257 u100 100),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2423,(R Z5730 u102 102),Z2423,Z2423⟩,⟨Z3318,(R Z6995 u28 28),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3326,Z7022,(R u1 Z7 1)⟩,⟨(R u80 Z801 80),Z4449,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u126 Z1542 126),(R Z5262 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,(R Z5735 u102 102),Z2429,Z2429⟩⟩,⟨⟨(R Z189 u100 100),Z3546,Z7558,(R Z189 u100 100)⟩,⟨Z958,Z4730,Z958,Z958⟩,⟨Z1718,(R Z5373 u106 106),Z1718,Z1718⟩,⟨(R u116 Z2646 116),Z5819,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z387,Z3782,Z387,Z387⟩,⟨(R u7 Z1145 7),Z4888,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z5478,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2850,Z6370,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z577 80),Z4038,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1336,(R Z5011 u102 102),Z1336,Z1336⟩,⟨(R u108 Z2216 108),Z5646,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z3031 57),Z6821,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3378,(R Z7129 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z4521 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u93 Z1581 93),Z5283,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2452,(R Z5751 u102 102),Z2452,Z2452⟩⟩,⟨⟨Z285,Z3615,Z7618,Z285⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4771,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1765,Z5396,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5843,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z436,Z3824,Z436,Z436⟩,⟨Z1191,Z4933,Z1191,Z1191⟩,⟨(R u71 Z2021 71),Z5501,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2873,(R Z6542 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R Z625 u29 29),Z4095,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1372,Z5037,Z1372,Z1372⟩,⟨(R u108 Z2278 108),(R (R Z5664 u100 100) u106 106),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6856,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3430,Z7220,(R u1 Z43 1)⟩,⟨(R Z885 u20 20),(R Z4562 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5311,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2535 121),(R Z5768 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3658,Z7718,(R u71 Z318 71)⟩,⟨(R u93 Z1067 93),Z4798,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1817,Z5438,Z1817,Z1817⟩,⟨Z2751,Z5868,Z2751,Z2751⟩⟩,⟨⟨Z487,Z3863,Z487,Z487⟩,⟨Z1222,(R Z4955 u102 102),Z1222,Z1222⟩,⟨Z2055,(R Z5600 u102 102),Z2055,Z2055⟩,⟨(R u116 Z2916 116),Z6719,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u80 Z681 80),Z4231,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u84 Z1425 84),Z5193,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2336,(R Z5699 u100 100),Z2336,Z2336⟩,⟨(R (R Z3234 u61 61) u64 64),Z6890,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3500,(R Z7355 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z4642,Z909,Z909⟩,⟨(R u1 Z1666 1),(R (R Z5353 u100 100) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2598 116),(R Z5784 u106 106),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3715,Z7797,(R u7 Z335 7)⟩,⟨Z1118,(R Z4854 u102 102),Z1118,Z1118⟩,⟨(R Z1919 u102 102),(R Z5460 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z2813 126),Z6026,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z523,Z3939,Z523,Z523⟩,⟨(R u121 Z1271 121),Z4988,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z5617,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),(R Z6754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4338,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1476 93),(R Z5235 u100 100),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5718 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R u126 Z3292 126),Z6956,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,Z7084,(R u1 Z15 1)⟩,⟨(R u80 Z805 80),(R (R Z4472 u100 100) u102 102),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1553,(R Z5268 u106 106),Z1553,Z1553⟩,⟨Z2435,(R Z5739 u102 102),Z2435,Z2435⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3563,(R Z7588 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R Z4739 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1726,(R Z5377 u106 106),Z1726,Z1726⟩,⟨Z2651,Z5823,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z398 1),Z3787,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z4895,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z5483,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2855,Z6398,Z2855,Z2855⟩⟩,⟨⟨(R u108 Z582 108),Z4058,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1340,(R Z5015 u106 106),Z1340,Z1340⟩,⟨(R u108 Z2221 108),Z5652,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3045 121),(R Z6829 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,Z7140,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4530 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1588,Z5288,Z1588,Z1588⟩,⟨(R u108 Z2485 108),(R Z5755 u106 106),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R Z295 u102 102),Z3620,Z7660,(R Z295 u102 102)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4780,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1782,Z5401,Z1782,Z1782⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5848,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z453,Z3828,Z453,Z453⟩,⟨Z1202,Z4939,Z1202,Z1202⟩,⟨Z2031,Z5506,Z2031,Z2031⟩,⟨Z2877,Z6582,Z2877,Z2877⟩⟩,⟨⟨Z632,Z4111,Z632,Z632⟩,⟨Z1384,Z5043,Z1384,Z1384⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5668 u100 100) u106 106),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6862,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3441,(R Z7249 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),(R Z4568 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1637,Z5319,Z1637,Z1637⟩,⟨(R u121 Z2544 121),(R Z5772 u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3666,(R Z7741 u28 28),(R u71 Z322 71)⟩,⟨Z1079,Z4805,Z1079,Z1079⟩,⟨Z1831,(R (R Z5444 u100 100) u106 106),Z1831,Z1831⟩,⟨Z2758,Z5872,Z2758,Z2758⟩⟩,⟨⟨(R Z491 u106 106),Z3875,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u84 Z1226 84),Z4962,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5605 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2928,Z6724,Z2928,Z2928⟩⟩,⟨⟨(R Z703 u110 110),(R Z4271 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1429 84),Z5200,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5706 u100 100),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3246,Z6894,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3506,(R Z7491 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,Z4654,Z932,Z932⟩,⟨(R u1 Z1675 1),(R Z5358 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z5788 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z3722,Z7803,(R u7 Z341 7)⟩,⟨Z1124,(R Z4860 u106 106),Z1124,Z1124⟩,⟨Z1923,(R Z5464 u106 106),Z1923,Z1923⟩,⟨Z2826,Z6082,Z2826,Z2826⟩⟩,⟨⟨Z541,Z3986,Z541,Z541⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4996 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2128 121),Z5627,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R Z6769 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4347,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1490 93),Z5243,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2404,(R Z5723 u102 102),Z2404,Z2404⟩,⟨(R u126 Z3302 126),Z6976,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R Z7097 u28 28),(R u65 Z19 65)⟩,⟨(R u80 Z809 80),(R Z4486 u100 100),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1562,(R Z5272 u106 106),Z1562,Z1562⟩,⟨Z2440,(R Z5743 u102 102),Z2440,Z2440⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3570,(R Z7592 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4745,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1734,(R Z5381 u106 106),Z1734,Z1734⟩,⟨Z2657,Z5827,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z418 65),Z3803,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z4921,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z5487,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2860,Z6430,Z2860,Z2860⟩⟩,⟨⟨(R u108 Z587 108),Z4072,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1355,(R Z5019 u106 106),Z1355,Z1355⟩,⟨Z2226,(R (R Z5656 u100 100) u102 102),Z2226,Z2226⟩,⟨(R u121 Z3056 121),(R Z6839 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨Z35,Z3413,Z7153,Z35⟩,⟨Z859,(R Z4542 u102 102),Z859,Z859⟩,⟨(R u93 Z1592 93),Z5296,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z5760 u106 106),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩⟩,⟨⟨(R u7 Z304 7),Z3641,(R Z7689 u28 28),(R u7 Z304 7)⟩,⟨(R Z1044 u29 29),(R Z4787 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1790,Z5409,Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),Z5854,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z461,Z3835,Z461,Z461⟩,⟨(R u84 Z1209 84),Z4944,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2042,(R Z5590 u100 100),Z2042,Z2042⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6626,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4210 u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1390,Z5048,Z1390,Z1390⟩,⟨Z2295,(R Z5675 u100 100),Z2295,Z2295⟩,⟨(R u126 Z3204 126),Z6868,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3447,Z7258,(R u65 Z67 65)⟩,⟨(R u84 Z901 84),(R Z4578 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u80 Z1644 80),(R Z5341 u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2551 121),(R Z5776 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3690,(R Z7747 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4832,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,(R Z5452 u100 100),Z1879,Z1879⟩,⟨(R Z2767 u125 125),Z5978,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z497,Z3883,Z497,Z497⟩,⟨(R u57 Z1239 57),(R Z4979 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5609 u106 106),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z2946 57),Z6737,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4283,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1433,(R Z5210 u100 100),Z1433,Z1433⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5710 u102 102) u106 106),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3256,Z6900,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z156,Z3522,(R Z7524 u28 28),Z156⟩,⟨(R Z942 u20 20),Z4671,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5365 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),Z5793,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3754,Z7820,(R u71 Z363 71)⟩,⟨Z1128,(R Z4865 u106 106),Z1128,Z1128⟩,⟨(R u46 Z1929 46),(R Z5468 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2831,Z6150,Z2831,Z2831⟩⟩,⟨⟨Z546,(R Z4006 u102 102),Z546,Z546⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5003 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2154 46),Z5631,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 Z791 80),(R Z4423 u100 100),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5250 u100 100),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2413,(R Z5727 u102 102),Z2413,Z2413⟩,⟨(R u126 Z3306 126),(R Z6992 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,Z7111,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R Z4513 u102 102) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1574 u29 29),(R Z5276 u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2448,(R Z5747 u102 102),Z2448,Z2448⟩⟩,⟨⟨Z268,Z3610,Z7605,Z268⟩,⟨(R u84 Z1007 84),Z4749,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5392,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 Z2693 116),Z5833,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3818,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z4927 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z5493,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2865,Z6510,Z2865,Z2865⟩⟩,⟨⟨(R u108 Z592 108),(R Z4081 u106 106),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1364 u28 28),Z5033,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2235,(R (R Z5660 u100 100) u102 102),Z2235,Z2235⟩,⟨(R u121 Z3060 121),(R Z6843 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3424,Z7203,(R u1 Z39 1)⟩,⟨Z873,(R Z4549 u102 102),Z873,Z873⟩,⟨Z1604,Z5305,Z1604,Z1604⟩,⟨(R u57 Z2509 57),(R Z5764 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3647,Z7705,(R u7 Z314 7)⟩,⟨(R u93 Z1054 93),Z4793,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1813 u100 100),(R Z5431 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2745 u61 61),Z5859,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z477,Z3859,Z477,Z477⟩,⟨Z1217,Z4949,Z1217,Z1217⟩,⟨Z2049,(R Z5596 u100 100),Z2049,Z2049⟩,⟨(R u116 Z2905 116),Z6662,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u46 Z670 46),Z4218,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1421,Z5053,Z1421,Z1421⟩,⟨(R u46 Z2304 46),(R Z5692 u100 100),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3211,Z6885,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,Z7275,(R u65 Z71 65)⟩,⟨(R u84 Z905 84),Z4610,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u80 Z1652 80),Z5347,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5780 u106 106),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z3703,(R Z7753 u28 28),(R u71 Z331 71)⟩,⟨Z1105,(R Z4843 u100 100),Z1105,Z1105⟩,⟨Z1897,(R Z5456 u102 102),Z1897,Z1897⟩,⟨(R u126 Z2800 126),Z6002,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z514,Z3895,Z514,Z514⟩,⟨(R u57 Z1251 57),Z4984,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2095 57),(R Z5613 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),Z6741,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4322 u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u84 Z1437 84),Z5215,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5714 u102 102) u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R Z3260 u125 125),(R Z6907 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3530,Z7541,(R Z164 u20 20)⟩,⟨(R u84 Z947 84),Z4702,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1703 65),(R Z5369 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),Z5813,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3775,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),Z4869,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z1939 46),(R Z5472 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2838,Z6206,Z2838,Z2838⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4014,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1322,(R Z5007 u102 102),Z1322,Z1322⟩,⟨(R Z2210 u44 44),Z5640,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3021 57),Z6810,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 Z797 80),(R Z4432 u106 106),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5258 u102 102) u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2425,(R Z5731 u102 102),Z2425,Z2425⟩,⟨Z3319,(R Z6996 u28 28),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37240 ok37240)
