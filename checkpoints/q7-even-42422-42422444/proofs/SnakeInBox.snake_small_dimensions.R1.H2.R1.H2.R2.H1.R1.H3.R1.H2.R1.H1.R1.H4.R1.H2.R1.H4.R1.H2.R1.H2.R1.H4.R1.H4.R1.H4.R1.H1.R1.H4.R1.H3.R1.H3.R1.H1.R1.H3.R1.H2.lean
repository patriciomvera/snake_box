import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s15407 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 138004682096660) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 47833655337027) (lf 2040053) (lf 9150638988642703196188)) (node (node (lf 14966841503) (lf 1103509466953613406) (lf 14966841503) (lf 14966841503)) (lf 1835217) (lf 3162391) (lf 8634112153373526245428)) (node (node (lf 8707655931444491223180) (lf 127550328602644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 122610177982622) (lf 3318163) (lf 8634112156672061128762)) (node (node (lf 9224227824150620029082) (lf 1044928579018096682) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16712016101) (lf 105562445430848) (lf 1008922873220038740))) (node (node (node (lf 1663115) (lf 1130534358689366042) (lf 1663115) (lf 1663115)) (lf 1477237857751474246) (lf 16712130775) (lf 9150539918246993887276)) (node (node (lf 55528894341157) (lf 1044912086343385100) (lf 55528894341157) (lf 55528894341157)) (lf 1098999269653364932) (lf 3375405) (lf 7896071254737473241142)) (node (node (lf 62126769446957) (lf 999895880608120854) (lf 62126769446957) (lf 62126769446957)) (lf 15772459235) (lf 3391859) (lf 9150548936441364922432)) (node (node (lf 35738356244535) (lf 7674755370644922777670) (lf 35738356244535) (lf 35738356244535)) (lf 15906726093) (lf 117657073221718) (lf 1026938371241181270))) (node (node (node (lf 115460667555987) (lf 137999849816102) (lf 115460667555987) (lf 115460667555987)) (lf 44535388921869) (lf 2007277) (lf 9150620983040286703660)) (node (node (lf 1450151) (lf 8191102043237306908684) (lf 1450151) (lf 1450151)) (lf 136354475983060) (lf 3473723) (lf 8634103147273783115830)) (node (node (lf 1482805) (lf 999883785980280858) (lf 1482805) (lf 1482805)) (lf 9003074083391570215076) (lf 774704907143184412) (lf 1117004865827602504)) (node (lf 106115691421873) (lf 1958122) (lf 126453166358630) (lf 1035951068054077536))) (node (node (node (lf 8043618172539944263818) (lf 138002265882680) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 8117504253868195217548) (lf 925761) (lf 8486367063997741006900)) (node (node (lf 8633913990596238000266) (lf 891797393312530452) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 15101305037) (lf 3211601) (lf 1008908577555415098)) (node (node (lf 135252682399922) (lf 8191147093527231856678) (lf 135252682399922) (lf 135252682399922)) (lf 9076870068535266394278) (lf 1116991672963498036) (lf 8456634440)) (node (lf 15235342531) (lf 2023669) (lf 1035913683047874588) (lf 9150639029324633423974)))) (node (node (node (node (lf 1335443) (lf 138001460477974) (lf 1335443) (lf 1335443)) (lf 1468229559387742274) (lf 2023543) (lf 810742498443296812)) (node (node (lf 1335331) (lf 693631310173995020) (lf 1335331) (lf 1335331)) (lf 6107619411) (lf 3293463) (lf 9150639001836842729524)) (node (node (lf 401451) (lf 999907975236206612) (lf 401451) (lf 401451)) (lf 15101321437) (lf 3375461) (lf 1116994970223247418)) (node (node (lf 12953559227) (lf 855780690384846896) (lf 12953559227) (lf 12953559227)) (lf 61030076604459) (lf 136348770959432) (lf 9150621005030519259220))) (node (node (node (lf 1207006483456303108) (lf 138004682096672) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 58829979607107) (lf 16577650871) (lf 963864885774172204)) (node (node (lf 15369347237) (lf 999876089398607884) (lf 15369347237) (lf 15369347237)) (lf 65426780905495) (lf 3178801) (lf 100064014434358)) (node (node (lf 1466419) (lf 747682203089240090) (lf 1466419) (lf 1466419)) (lf 15504007363) (lf 3252619) (lf 1008911878103760960)) (node (node (lf 69823216705591) (lf 8781695128555888640080) (lf 69823216705591) (lf 69823216705591)) (lf 15906480301) (lf 119856096591962) (lf 1053959968065929302))) (node (node (node (lf 47832446984211) (lf 1130534359494672422) (lf 47832446984211) (lf 47832446984211)) (lf 1495237412451287052) (lf 1941693) (lf 1116987273641852972)) (node (node (lf 15637815461) (lf 882782497342423052) (lf 15637815461) (lf 15637815461)) (lf 1558297154224275482) (lf 3227973) (lf 9150620988537844842550)) (node (node (lf 1387139475112869908) (lf 127550328602656) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 57731273482279) (lf 837764098019508268) (lf 123152819290184)) (node (lf 12953567408) (lf 62129856913489) (lf 136348770959472) (lf 1117015860944175200))) (node (node (node (lf 18143888236565) (lf 1103489673596534846) (lf 18143888236565) (lf 18143888236565)) (lf 8707854109071898083468) (lf 3219847) (lf 954862084565925940)) (node (node (lf 24741897609229) (lf 3758358548) (lf 24741897609229) (lf 24741897609229)) (lf 14832738461) (lf 3375445) (lf 954865384040333370)) (node (node (lf 66524279136309) (lf 909818389160460326) (lf 66524279136309) (lf 66524279136309)) (lf 62129454243941) (lf 981884783653765174) (lf 963882477960216652)) (node (lf 55530505183301) (lf 2007219) (lf 8486457122796149047324) (lf 1117019159881777254)))) (node (node (node (node (lf 1409392645) (lf 1130494776270176282) (lf 1409392645) (lf 1409392645)) (lf 126458200121538) (lf 8121147447) (lf 9150404810258172526636)) (node (node (lf 11476983971) (lf 765688905285664780) (lf 11476983971) (lf 11476983971)) (lf 14698602707) (lf 3277083) (lf 1116991672091082804)) (node (node (lf 352295) (lf 1071971067906097172) (lf 352295) (lf 352295)) (lf 1859683) (lf 3539301) (lf 1116998268757803072)) (node (node (lf 12953559221) (lf 891817184522125368) (lf 12953559221) (lf 12953559221)) (lf 131407411765419) (lf 1117004867103031372) (lf 116556689178708))) (node (node (node (lf 112161729912970) (lf 1130507971080994852) (lf 112161729912970) (lf 112161729912970)) (lf 129207314784459) (lf 16712130793) (lf 8634085127377715462188)) (node (node (lf 1324114369164140578) (lf 7010456379322219577356) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 1108007568553951430) (lf 3473717) (lf 954863184077553718)) (node (node (lf 3959873587) (lf 6272640667264605274138) (lf 3959873587) (lf 3959873587)) (lf 1603338648727339076) (lf 3473785) (lf 9150620994035402981440)) (node (lf 864796144299327646) (lf 69826572574827) (lf 1117015862219309152) (lf 1008926170815397978))) (node (node (node (lf 1269787) (lf 1130507971483648042) (lf 1269787) (lf 1269787)) (lf 112713566560397) (lf 1040505) (lf 7896026217641687826484)) (node (node (lf 1400875) (lf 7231979437793722482700) (lf 1400875) (lf 1400875)) (lf 9224371956933029675162) (lf 3260743) (lf 1116992771199991862)) (node (node (lf 134153036538034) (lf 936838887815708708) (lf 134153036538034) (lf 134153036538034)) (lf 56631493189671) (lf 981879286095626284) (lf 125351842578504)) (node (lf 5033730115) (lf 62129454063665) (lf 8486276978811053899804) (lf 1035953266137808996))) (node (node (node (lf 103364630364300) (lf 1103492972534120516) (lf 103364630364300) (lf 103364630364300)) (lf 62128917192781) (lf 3318163) (lf 963869284760207412)) (node (node (lf 1351106279510409228) (lf 91263223513108) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 69825498701911) (lf 3490133) (lf 8634058113476532584506)) (node (node (lf 11511308769138242404404) (lf 1071947978161717286) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 62129454243913) (lf 100064887291958) (lf 9150611993433217990732)) (node (lf 117111747289283) (lf 2023603) (lf 8634040082585348653084) (lf 136347898544240)))) (node (node (node (node (lf 4630814725) (lf 137999044509722) (lf 4630814725) (lf 4630814725)) (lf 57729796874311) (lf 7986798679) (lf 837764097147093036)) (node (node (lf 1351717) (lf 891789696731086860) (lf 1351717) (lf 1351717)) (lf 186922681647172) (lf 3277089) (lf 837769593765707830)) (node (node (lf 909351) (lf 999889283538255894) (lf 909351) (lf 909351)) (lf 6913024067) (lf 3457387) (lf 9150539929242110165056)) (node (node (lf 12685058205) (lf 936856480001851448) (lf 12685058205) (lf 12685058205)) (lf 9224444023324234301610) (lf 1117009265149542484) (lf 8486511197877514797142))) (node (node (node (lf 1204243) (lf 1103509463061299236) (lf 1204243) (lf 1204243)) (lf 1053962173263995018) (lf 2056379) (lf 1026915280557473836)) (node (node (lf 126456052375714) (lf 76969572302860) (lf 126456052375714) (lf 126456052375714)) (lf 2040023) (lf 3211577) (lf 8634058111277509328950)) (node (node (lf 12282388643) (lf 765696602806763546) (lf 12282388643) (lf 12282388643)) (lf 1603338648727093284) (lf 3416479) (lf 1116998268758130752)) (node (lf 105015844192414) (lf 69826438324327) (lf 1117018061242564708) (lf 1117012562812010586))) (node (node (node (lf 120407060603027) (lf 1130534359763107882) (lf 120407060603027) (lf 120407060603027)) (lf 114912724033677) (lf 991345) (lf 8633913994989921583156)) (node (node (lf 7181131819) (lf 108856348950548) (lf 7181131819) (lf 7181131819)) (lf 15101305051) (lf 3195211) (lf 8265006138411358617658)) (node (node (lf 31339772698647) (lf 8560181053094384680996) (lf 31339772698647) (lf 31339772698647)) (lf 131407277777063) (lf 94567329038380) (lf 1117019159478976584)) (node (lf 14161584323) (lf 811091) (lf 864776895194464284) (lf 1053967665586847844))) (node (node (node (lf 990895282651873420) (lf 1103509465343000646) (lf 990895282651873420) (lf 990895282651873420)) (lf 1513271053890756684) (lf 3244301) (lf 9150593965840568942644)) (node (node (lf 97318390243469) (lf 96760781733908) (lf 97318390243469) (lf 97318390243469)) (lf 123160269373654) (lf 3391835) (lf 1008908578629353530)) (node (node (lf 1414164371814629402) (lf 8781587019075087368230) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 66527500738633) (lf 1116994971498381370) (lf 963886876006727764)) (node (lf 125358554259650) (lf 1859795) (lf 8486529180390187106332) (lf 1130534357749841932))))) (node (node (node (node (node (lf 1204363) (lf 137999044263958) (lf 1204363) (lf 1204363)) (lf 56630687899719) (lf 2007269) (lf 1116978477548830748)) (node (node (lf 158333969637404) (lf 1130534363252768862) (lf 158333969637404) (lf 158333969637404)) (lf 1728595) (lf 3211543) (lf 1035926877858742324)) (node (node (lf 8707709976289488486540) (lf 891820483057057812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1843297) (lf 3342687) (lf 1053944574903140410)) (node (node (lf 9224227824150619963546) (lf 8781505956480817807402) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 136355080093924) (lf 123154631229512) (lf 1026937270790029396))) (node (node (node (lf 1155085) (lf 134701180551200) (lf 1155085) (lf 1155085)) (lf 1477237857751474244) (lf 16712130743) (lf 8265105209906579554348)) (node (node (lf 55528894275589) (lf 1071933684510261260) (lf 55528894275589) (lf 55528894275589)) (lf 1761367) (lf 3440941) (lf 8265006136212335362102)) (node (node (lf 1369155863667154988) (lf 114354578456598) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 15369789635) (lf 3424627) (lf 8634085138372831739968)) (node (node (lf 69823350956091) (lf 8560226107782356140102) (lf 69823350956091) (lf 69823350956091)) (lf 15906726061) (lf 1008926172627337306) (lf 1035945569556414550))) (node (node (node (lf 46732801187861) (lf 1130507971215212582) (lf 46732801187861) (lf 46732801187861)) (lf 42336231399437) (lf 2007261) (lf 1053936878321745964)) (node (node (lf 15637815463) (lf 765688906225369100) (lf 15637815463) (lf 15637815463)) (lf 1794139) (lf 3506491) (lf 1026920778115612726)) (node (node (lf 31339638579237) (lf 1044919782925074458) (lf 31339638579237) (lf 31339638579237)) (lf 9003074085041038983332) (lf 1008892087766876188) (lf 116555749425224)) (node (lf 106115624304816) (lf 1958118) (lf 128652189499498) (lf 1053965465624068192))) (node (node (node (lf 8043618171440365453450) (lf 134704133701688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8707800064226900869260) (lf 794689) (lf 1008905279020531764)) (node (node (lf 1053944578863022218) (lf 1071941381091704852) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 15101304989) (lf 3244369) (lf 102263037689914)) (node (node (lf 135252212596902) (lf 855775192826708006) (lf 135252212596902) (lf 135252212596902)) (lf 9076843046387410583718) (lf 98965375664180) (lf 136347898544200)) (node (lf 14161633475) (lf 2056437) (lf 9150503880653881835548) (lf 1053968765098475622)))) (node (node (node (node (lf 1597587) (lf 134705744510998) (lf 1597587) (lf 1597587)) (lf 127008023044291) (lf 8523817079) (lf 8412535047308448284716)) (node (node (lf 2617548835) (lf 76967961591820) (lf 2617548835) (lf 2617548835)) (lf 14698586323) (lf 3326231) (lf 1053941277307781172)) (node (node (lf 401447) (lf 1044943972181000212) (lf 401447) (lf 401447)) (lf 15101321425) (lf 3391845) (lf 102263038017594)) (node (node (lf 12685107381) (lf 936845484885475376) (lf 12685107381) (lf 12685107381)) (lf 1630363545429098570) (lf 1008918476045942860) (lf 1053958868554301524))) (node (node (node (lf 112711552966797) (lf 1103473179177041956) (lf 112711552966797) (lf 112711552966797)) (lf 1486237360156401730) (lf 2039929) (lf 9150548925446248644652)) (node (node (lf 15369412773) (lf 6051225687487578062860) (lf 15369412773) (lf 15369412773)) (lf 12618104422856248672326) (lf 3375413) (lf 918834387058524214)) (node (node (lf 3691421747) (lf 84666153697306) (lf 3691421747) (lf 3691421747)) (lf 1876069) (lf 3375481) (lf 8634103152771341254720)) (node (lf 106115691405495) (lf 1067481769849749676) (lf 1026943869671735392) (lf 1117010363386036310))) (node (node (node (lf 152835740327954) (lf 1130500274902138922) (lf 152835740327954) (lf 152835740327954)) (lf 1495239061920055308) (lf 1810621) (lf 94566456623148)) (node (node (lf 1908901) (lf 909804095509299212) (lf 1908901) (lf 1908901)) (lf 1558295504352788506) (lf 3162439) (lf 1053942375879884854)) (node (node (lf 1387137825643986964) (lf 747687701855387684) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 61029942616135) (lf 864785695783780396) (lf 123153758814280)) (node (lf 12953551024) (lf 7584210993) (lf 9329164400) (lf 123153758945376))) (node (node (node (lf 18143888236557) (lf 1130531062570352702) (lf 18143888236557) (lf 18143888236557)) (lf 1712209) (lf 3227907) (lf 9150539922645040398388)) (node (node (lf 26941055082509) (lf 107756703186964) (lf 26941055082509) (lf 26941055082509)) (lf 1826911) (lf 3391829) (lf 8265105217603160948794)) (node (node (lf 66524816023607) (lf 936839987327336486) (lf 66524816023607) (lf 66524816023607)) (lf 66527500755045) (lf 1008906381418037302) (lf 963882478899740748)) (node (lf 55531042054213) (lf 2056439) (lf 954848890426392604) (lf 1117021358502314090)))) (node (node (node (node (lf 2483134469) (lf 1103475377529241626) (lf 2483134469) (lf 2483134469)) (lf 15436792007) (lf 8523800679) (lf 819749698637578284)) (node (node (lf 12013887651) (lf 792710503452540940) (lf 12013887651) (lf 12013887651)) (lf 14698569923) (lf 3178785) (lf 837769591081353270)) (node (node (lf 516139) (lf 765696601867108374) (lf 516139) (lf 516139)) (lf 6913040483) (lf 3359079) (lf 105561572573248)) (node (node (lf 12953559213) (lf 999903577189630008) (lf 12953559213) (lf 12953559213)) (lf 129207851638955) (lf 112159515197516) (lf 1117009264277127252))) (node (node (node (lf 918828892453707914) (lf 1103489671851704356) (lf 918828892453707914) (lf 918828892453707914)) (lf 129207314768067) (lf 136905708437736) (lf 1008900882047959084)) (node (node (lf 12282290339) (lf 7305604284502109274124) (lf 12282290339) (lf 12282290339)) (lf 1761493) (lf 3506485) (lf 9150539923744552026166)) (node (node (lf 12282405043) (lf 747682204297248794) (lf 12282405043) (lf 12282405043)) (lf 1603338648727339044) (lf 3539321) (lf 1053947873438023744)) (node (lf 105565935583414) (lf 7584211051) (lf 123154631475296) (lf 1008926171754922074))) (node (node (node (lf 50031738724379) (lf 1103489672254357546) (lf 50031738724379) (lf 50031738724379)) (lf 121509793849485) (lf 1040497) (lf 8486322028001467220020)) (node (node (lf 3959791659) (lf 7674737324360576057356) (lf 3959791659) (lf 3959791659)) (lf 9224371956933029609626) (lf 3408201) (lf 100064014762038)) (node (node (lf 134153036538020) (lf 999889283538419748) (lf 134153036538020) (lf 134153036538020)) (lf 61029808136231) (lf 1008900883859898412) (lf 1117018059967332424)) (node (lf 5033746499) (lf 974947) (lf 8486313007608072929308) (lf 9150621013826612281444))) (node (node (node (lf 120956816408716) (lf 1103496271069052996) (lf 120956816408716) (lf 120956816408716)) (lf 62128917192777) (lf 3514795) (lf 8486511179185817124916)) (node (node (lf 97318390292645) (lf 891803990382395412) (lf 97318390292645) (lf 97318390292645)) (lf 69825364451415) (lf 3539285) (lf 8412724206189379584058)) (node (node (lf 1405189058732695606) (lf 8191210143922015158310) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 66527500755017) (lf 864793392365174842) (lf 1117004865827897420)) (node (lf 125908377247941) (lf 2056419) (lf 963856089681149980) (lf 1103489670241091596)))) (node (node (node (node (lf 1155211) (lf 1130507970409906202) (lf 1155211) (lf 1155211)) (lf 57729796874309) (lf 7986798647) (lf 864785693971841068)) (node (node (lf 29140078338083) (lf 909804095509004300) (lf 29140078338083) (lf 29140078338083)) (lf 186922681647124) (lf 3326241) (lf 9150422830154240180278)) (node (node (lf 909375) (lf 91263223513110) (lf 909375) (lf 909375)) (lf 7181459491) (lf 3285391) (lf 954868682575216704)) (node (node (lf 12684992669) (lf 1044943972181000248) (lf 12684992669) (lf 12684992669)) (lf 9224435015574619766954) (lf 116557561708628) (lf 1008923971792142422))) (node (node (node (lf 1543675923) (lf 1130534359360454692) (lf 1543675923) (lf 1543675923)) (lf 1053962173196812426) (lf 2056429) (lf 1026915281496997932)) (node (node (lf 11879637157) (lf 891789696731185164) (lf 11879637157) (lf 11879637157)) (lf 1843413) (lf 3359035) (lf 1008906379606097974)) (node (node (lf 12282388627) (lf 7010528444612839030810) (lf 12282388627) (lf 12282388627)) (lf 9003074085041039229124) (lf 3359103) (lf 105561572900928)) (node (lf 1581121) (lf 8523735147) (lf 125353654730852) (lf 1026943867859796064))) (node (node (node (lf 120409073885339) (lf 1130507971886301232) (lf 120409073885339) (lf 120409073885339)) (lf 130306155323533) (lf 991329) (lf 837768494254080052)) (node (node (lf 837764100167843978) (lf 738675003700232212) (lf 837764100167843978) (lf 837764100167843978)) (lf 14832853205) (lf 3260747) (lf 8633941019886220738618)) (node (node (lf 34638307581975) (lf 765703199876530214) (lf 34638307581975) (lf 34638307581975)) (lf 135805726941351) (lf 1116987274916986924) (lf 128650377510984)) (node (lf 15235326147) (lf 811059) (lf 864776897878818844) (lf 1117018059967430756))) (node (node (node (lf 120958896808076) (lf 1103509465611436106) (lf 120958896808076) (lf 120958896808076)) (lf 15034097868) (lf 3260685) (lf 1008905281033994292)) (node (node (lf 130304007577741) (lf 107756703383572) (lf 130304007577741) (lf 130304007577741)) (lf 1008928926708973726) (lf 3440987) (lf 9150593969139103825978)) (node (node (lf 1414164371814563866) (lf 792726996664057898) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 66528037642313) (lf 1053947875249963072) (lf 9150548947436481200212)) (node (lf 1026937276964839618) (lf 1859763) (lf 1026906484464451612) (lf 134703328296980))))) (node (node (node (node (node (lf 1335435) (lf 134701180551190) (lf 1335435) (lf 1335435)) (lf 1468220762355195970) (lf 2007253) (lf 85770363600924)) (node (node (lf 158336117121052) (lf 1103512766159634536) (lf 158336117121052) (lf 158336117121052)) (lf 5839167571) (lf 3227927) (lf 9150620987438333214772)) (node (node (lf 8707709974640019669132) (lf 999906875724562452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53332689952801) (lf 3514795) (lf 9150639005135377612858)) (node (node (lf 9224218816401005428890) (lf 7674728333653995716650) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1925227) (lf 125353654517832) (lf 9150611997831264501844))) (node (node (node (lf 42334217805837) (lf 138001460477984) (lf 42334217805837) (lf 42334217805837)) (lf 1663051) (lf 16577781975) (lf 8412679162496524402732)) (node (node (lf 11611185315) (lf 693631310174011404) (lf 11611185315) (lf 11611185315)) (lf 47834326425623) (lf 3457325) (lf 8486367065097252634678)) (node (node (lf 12953460909) (lf 999903577189629974) (lf 12953460909) (lf 12953460909)) (lf 15369789603) (lf 3473779) (lf 1008911877164236864)) (node (node (lf 4362592311) (lf 8781587036667273412678) (lf 4362592311) (lf 4362592311)) (lf 15906676941) (lf 119856096477274) (lf 9150621006130030886998))) (node (node (node (lf 10182836931262867980292) (lf 1103489671985922086) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 44535388872717) (lf 2007229) (lf 9150638997438796218412)) (node (node (lf 1908903) (lf 7010528436916257636364) (lf 1908903) (lf 1908903)) (lf 52232909840411) (lf 3350935) (lf 1026920779055136822)) (node (node (lf 31339638464533) (lf 91263223513120) (lf 31339638464533) (lf 31339638464533)) (lf 1892455) (lf 1116978478823964700) (lf 1117009263874179144)) (node (lf 12953567420) (lf 16040935654) (lf 1117021359777448042) (lf 9150639026026098540640))) (node (node (node (lf 8043618172539877081226) (lf 134705744511032) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8707854109071898132620) (lf 3187075) (lf 918833287546896436)) (node (node (lf 1417261) (lf 90162369658900) (lf 1417261) (lf 1417261)) (lf 14832804045) (lf 3260753) (lf 8265060181606887161914)) (node (node (lf 135252682399910) (lf 882796790993584166) (lf 135252682399910) (lf 135252682399910)) (lf 9076870068535266164902) (lf 837769595577647158) (lf 954875278705459276)) (node (lf 1613893) (lf 2007267) (lf 918820094346887196) (lf 1117019159479058534)))) (node (node (node (node (lf 1597603) (lf 138004682096662) (lf 1597603) (lf 1597603)) (lf 14362927298) (lf 8121147495) (lf 8633895976193365557292)) (node (node (lf 2885984291) (lf 738667307118788620) (lf 2885984291) (lf 2885984291)) (lf 14295916739) (lf 3162395) (lf 1116991671688364084)) (node (node (lf 516145) (lf 999913472794427412) (lf 516145) (lf 516145)) (lf 15101305041) (lf 3457381) (lf 1116994970625966138)) (node (node (lf 12685107373) (lf 999895880608186416) (lf 12685107373) (lf 12685107373)) (lf 1630363545429098538) (lf 1026932874555457612) (lf 9150639019429028773972))) (node (node (node (lf 94568470126730) (lf 1103478676735262756) (lf 94568470126730) (lf 94568470126730)) (lf 1486246156249423938) (lf 8121032761) (lf 8634058105779951190060)) (node (node (lf 125906229502117) (lf 6125012663782550487052) (lf 125906229502117) (lf 125906229502117)) (lf 12618104422856248672278) (lf 3391797) (lf 918834387998048310)) (node (node (lf 3959857203) (lf 891797393312579610) (lf 3959857203) (lf 3959857203)) (lf 57731139264581) (lf 3408249) (lf 1026926275673751616)) (node (lf 106115691405471) (lf 1957999) (lf 1053965467436007520) (lf 117656200806486))) (node (node (node (lf 152837887811602) (lf 134701583368234) (lf 152837887811602) (lf 152837887811602)) (lf 114912724082885) (lf 1126034063100707004) (lf 1116987274044571692)) (node (node (lf 1908913) (lf 936825693676175372) (lf 1908913) (lf 1908913)) (lf 122610245001371) (lf 3211591) (lf 9150639002936354357302)) (node (node (lf 1387139475112755220) (lf 8191102056431446442020) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 61029942616103) (lf 954857688331354156) (lf 1035953265466703944)) (node (lf 1597507) (lf 62129856716849) (lf 136348771008632) (lf 1117015861346893920))) (node (node (node (lf 15944730714125) (lf 1130534361105285182) (lf 15944730714125) (lf 15944730714125)) (lf 53331750395977) (lf 3260675) (lf 954862085505450036)) (node (node (lf 11068262641749675245580) (lf 108856349032468) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 53332690034775) (lf 3424597) (lf 963872582355566650)) (node (node (lf 66524816023605) (lf 999890383050047526) (lf 66524816023605) (lf 66524816023605)) (lf 57731273498697) (lf 100064887177270) (lf 1008918474234003532)) (node (lf 55531042086981) (lf 2023651) (lf 954848891365916700) (lf 128651317084266)))) (node (node (node (node (lf 4630618117) (lf 1130496975293464602) (lf 4630618117) (lf 4630618117)) (lf 44535120453701) (lf 8523800663) (lf 8043618180232095678508)) (node (node (lf 15235113123) (lf 76969572204556) (lf 15235113123) (lf 15235113123)) (lf 14698569875) (lf 3211553) (lf 8264979114614571089974)) (node (node (lf 909355) (lf 999883785980035094) (lf 909355) (lf 909355)) (lf 7181475939) (lf 3408231) (lf 918839884616663104)) (node (node (lf 12953559197) (lf 1044939574134423608) (lf 12953559197) (lf 12953559197)) (lf 9224444023324234498250) (lf 1008922874092453972) (lf 9150566962934502342742))) (node (node (node (lf 1302667) (lf 1103490771363348516) (lf 1302667) (lf 1302667)) (lf 981896882577490058) (lf 2056427) (lf 1008900882987483180)) (node (node (lf 15503515811) (lf 738667307118886924) (lf 15503515811) (lf 15503515811)) (lf 16711950551) (lf 3522869) (lf 963870383332311094)) (node (node (lf 12550840499) (lf 8191102050933888303130) (lf 12550840499) (lf 12550840499)) (lf 13134550210374361710628) (lf 3187075) (lf 9150639008433912496192)) (node (lf 105565935583390) (lf 69826572574823) (lf 1035953267949748324) (lf 1117012562409291866))) (node (node (node (lf 1270046982634954770) (lf 1103490771766001706) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 130305886871693) (lf 1040481) (lf 8633895980591412068404)) (node (node (lf 7181017131) (lf 8560181039900245147660) (lf 7181017131) (lf 7181017131)) (lf 9224362949183415074970) (lf 3457353) (lf 1116992771602710582)) (node (node (lf 1499191) (lf 7305793448880598712356) (lf 1499191) (lf 1499191)) (lf 108203214782563847118798918) (lf 1026915282369413164) (lf 125352782102600)) (node (lf 13356277955) (lf 974931) (lf 7896026204447548293148) (lf 1053967664647323748))) (node (node (node (lf 120958896808090) (lf 1103509465208782916) (lf 120958896808090) (lf 120958896808090)) (lf 1513262256791060552) (lf 3178765) (lf 8634085131775761973300)) (node (node (lf 97318390292621) (lf 936839987327189012) (lf 97318390292621) (lf 97318390292621)) (lf 1576312652513886294) (lf 3359063) (lf 8486511182484352008250)) (node (node (lf 1531963) (lf 7674737338654227218470) (lf 1531963) (lf 1531963)) (lf 66528037642341) (lf 1008908580441292858) (lf 112158642667596)) (node (lf 116561924366530) (lf 2056403) (lf 1008892085954936860) (lf 1103496267310956556)))) (node (node (node (node (lf 1269899) (lf 1130525562596212762) (lf 1269899) (lf 1269899)) (lf 12101532530700077023300) (lf 7986667575) (lf 864785694911365164)) (node (node (lf 55528894275619) (lf 936825693675880460) (lf 55528894275619) (lf 55528894275619)) (lf 1531270608053633044) (lf 3260711) (lf 864791188845625398)) (node (node (lf 11142328850567661961254) (lf 999892582073188374) (lf 11142328850567661961254) (lf 11142328850567661961254)) (lf 106993846205060452603936802) (lf 3482023) (lf 8265105220901695832128)) (node (node (lf 7084401006900703232156) (lf 936859778536783928) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9224444022773874507946) (lf 1008923973604081750) (lf 1008923972731666518))) (node (node (node (lf 1812111379) (lf 1130500274633703462) (lf 1812111379) (lf 1812111379)) (lf 1679437) (lf 2056413) (lf 8634112148975479734316)) (node (node (lf 1368229) (lf 7231862344203410636812) (lf 1368229) (lf 1368229)) (lf 2040021) (lf 3391803) (lf 9150593966940080570422)) (node (node (lf 12550824099) (lf 8560054946807259938842) (lf 12550824099) (lf 12550824099)) (lf 9003074085041039229092) (lf 3383707) (lf 1116998269160849472)) (node (lf 35738356162593) (lf 16040935654) (lf 126453166243942) (lf 1026943868799320160))) (node (node (node (lf 6862900449933387776138) (lf 1130534360165761072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 121509793800333) (lf 991297) (lf 7822284277342989189172)) (node (node (lf 1053936882281627786) (lf 747682203089190932) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 14832853197) (lf 3457357) (lf 864793390553235514)) (node (node (lf 104465887019174) (lf 8191120071929467584550) (lf 104465887019174) (lf 104465887019174)) (lf 131407143297191) (lf 94567329153068) (lf 1117021358502264904)) (node (lf 13624729795) (lf 679987) (lf 9150449837458353291292) (lf 125352782200932))) (node (node (node (lf 12819095707) (lf 1130534361910591562) (lf 12819095707) (lf 12819095707)) (lf 15034097868) (lf 3195157) (lf 1026919678603984948)) (node (node (lf 6936768500368374268044) (lf 108856349229076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 123160269373598) (lf 3473755) (lf 1008908579568877626)) (node (node (lf 1414162721943142426) (lf 7010555475006696325162) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15638257893) (lf 105562445316160) (lf 9150566961834990714964)) (node (lf 125358554316997) (lf 1728691) (lf 1035913683719208988) (lf 134705744510996))))) (node (node (node (node (node (lf 1597579) (lf 138000118136854) (lf 1597579) (lf 1597579)) (lf 1468229558448218178) (lf 2007221) (lf 1116978477951549468)) (node (node (lf 158336117375009) (lf 76967290503180) (lf 158336117375009) (lf 158336117375009)) (lf 6107603027) (lf 3277079) (lf 1053941276368257076)) (node (node (lf 8707709976289488437388) (lf 1044942872669356052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510223393) (lf 3309923) (lf 1053944575842664506)) (node (node (lf 9224227823600260169882) (lf 8560181056392919564330) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 61030076801099) (lf 9329049672) (lf 1035944470044786772))) (node (node (node (lf 1206988891270258692) (lf 134703328296992) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 58829979623499) (lf 16577781943) (lf 8634040091381441675308)) (node (node (lf 15369281699) (lf 765688905285681164) (lf 15369281699) (lf 15369281699)) (lf 52232641372183) (lf 3506479) (lf 8633941017687197483062)) (node (node (lf 12886352044) (lf 738675003700281370) (lf 12886352044) (lf 12886352044)) (lf 15772475619) (lf 3506547) (lf 9150593972437638709312)) (node (node (lf 69823350956087) (lf 8781650089261079969866) (lf 69823350956087) (lf 69823350956087)) (lf 15906676909) (lf 1117012563684425818) (lf 1035945570495938646))) (node (node (node (lf 10182981046450943836164) (lf 1103509463195516966) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1495239061920104516) (lf 1941725) (lf 1053936879261270060)) (node (node (lf 1450149) (lf 7231889365801174908940) (lf 1450149) (lf 1450149)) (lf 1558297154224275530) (lf 3547567) (lf 1035927977370370102)) (node (node (lf 1387139475112869924) (lf 114354578456608) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 61029942616163) (lf 85771236130844) (lf 1035951066443415624)) (node (lf 106115624304816) (lf 7584211049) (lf 128652189614186) (lf 1053965466563592288))) (node (node (node (lf 1286173) (lf 138004682096696) (lf 1286173) (lf 1286173)) (lf 8707854107422429315212) (lf 3195139) (lf 9150503893848021368884)) (node (node (lf 26941055131661) (lf 91262015504404) (lf 26941055131661) (lf 26941055131661)) (lf 14832803997) (lf 3342673) (lf 8634031091878768312378)) (node (node (lf 35737953558581) (lf 891803990382542886) (lf 35737953558581) (lf 35737953558581)) (lf 1908841) (lf 864791193341919286) (lf 9150539935839179931724)) (node (lf 46734412161093) (lf 2007251) (lf 7896161312436369653788) (lf 126452293828710)))) (node (node (node (node (lf 106663500726410) (lf 1130493676758532122) (lf 106663500726410) (lf 106663500726410)) (lf 15436669122) (lf 8121147479) (lf 819749697698054188)) (node (node (lf 11476967587) (lf 747674506507747340) (lf 11476967587) (lf 11476967587)) (lf 14295916691) (lf 3195163) (lf 98964503134260)) (node (node (lf 909361) (lf 1044949469739221012) (lf 909361) (lf 909361)) (lf 123709958095056) (lf 3506533) (lf 105560633049152)) (node (node (lf 12685107357) (lf 1044931877552980016) (lf 12685107357) (lf 12685107357)) (lf 1630361895557480490) (lf 112159515082828) (lf 1117009263874408532))) (node (node (node (lf 112160656171146) (lf 134701180715044) (lf 112160656171146) (lf 112160656171146)) (lf 1486246157188948034) (lf 1693419988264484920) (lf 8486511174787770613804)) (node (node (lf 1026919682631049378) (lf 693631312187310092) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14967038151) (lf 3424565) (lf 8634031089679745056822)) (node (node (lf 3557187619) (lf 8560027925209495666714) (lf 3557187619) (lf 3557187619)) (lf 57731139018789) (lf 3449251) (lf 9150611986836148224064)) (node (lf 106115691372703) (lf 62129856929895) (lf 123154631360608) (lf 1117010363788755030))) (node (node (node (lf 152837888065559) (lf 138000118251562) (lf 152837888065559) (lf 152837888065559)) (lf 114912724082829) (lf 14093884494345342271550) (lf 7822239241346715402292)) (node (node (lf 127555161342116) (lf 999876089398886412) (lf 127555161342116) (lf 127555161342116)) (lf 9224371956933029675210) (lf 3227975) (lf 1053942376819408950)) (node (node (lf 1098981675319574692) (lf 7010528450110397169700) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 57731273252903) (lf 963864887586111532) (lf 1053967664244621384)) (node (lf 4765294659) (lf 7584161841) (lf 7895981168451274506268) (lf 8634112179761805312100))) (node (node (node (lf 18143888187405) (lf 1103490773510832196) (lf 18143888187405) (lf 18143888187405)) (lf 62127843418185) (lf 3293443) (lf 9150548929844295155764)) (node (node (lf 1351106279510458404) (lf 130849265942548) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 69825498701915) (lf 3473749) (lf 8265123232001670463546)) (node (node (lf 1405158271937331252) (lf 1044926379994841126) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 66528037642343) (lf 1116992772475125814) (lf 1008918475173527628)) (node (lf 97926090784102505085681668) (lf 2023635) (lf 8412679153700431380508) (lf 1117021358905032810)))) (node (node (node (node (lf 4630683653) (lf 1130500273828397082) (lf 4630683653) (lf 4630683653)) (lf 57729259987013) (lf 8523800631) (lf 8633913990591875072044)) (node (node (lf 8338730055520019054755) (lf 855760899175251980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1744981) (lf 3244321) (lf 8633913996089433210934)) (node (node (lf 516135) (lf 882795691481792534) (lf 516135) (lf 516135)) (lf 7181492323) (lf 3391851) (lf 954868681635692608)) (node (node (lf 12685058221) (lf 909834881834975288) (lf 12685058221) (lf 12685058221)) (lf 9224444023324234498218) (lf 116557561593940) (lf 8412724221582542372950))) (node (node (node (lf 1294474) (lf 1103496268921569316) (lf 1294474) (lf 1294474)) (lf 1053954476615417994) (lf 2056411) (lf 8486529189186280128556)) (node (node (lf 15503646887) (lf 747674506507845644) (lf 15503646887) (lf 15503646887)) (lf 1843415) (lf 3178809) (lf 9150548930943806783542)) (node (node (lf 12550856883) (lf 6494019610548032061466) (lf 12550856883) (lf 12550856883)) (lf 1603336999258325028) (lf 3219847) (lf 1053947874377547840)) (node (lf 105565935550622) (lf 7584211047) (lf 125353654616164) (lf 119855224062042))) (node (node (node (lf 1270064574820999186) (lf 1103509463463952426) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 130306155323589) (lf 1040449) (lf 8264979113515059462196)) (node (node (lf 58827831877675) (lf 107756703105044) (lf 58827831877675) (lf 58827831877675)) (lf 9224371956382669815962) (lf 3162443) (lf 864793387868880954)) (node (node (lf 34638441930775) (lf 8191237164420267802660) (lf 34638441930775) (lf 34638441930775)) (lf 131407277777095) (lf 1053936880133685292) (lf 126451354222664)) (node (lf 13624713411) (lf 974899) (lf 819740901605031964) (lf 9150639028225121796196))) (node (node (node (lf 990895282651873420) (lf 1103496271203270726) (lf 990895282651873420) (lf 990895282651873420)) (lf 1513271052884082760) (lf 3195149) (lf 1008905280094470196)) (node (node (lf 95119232770189) (lf 936842186350477332) (lf 95119232770189) (lf 95119232770189)) (lf 123710025195735) (lf 3359067) (lf 8634085135074296856634)) (node (node (lf 1414164371814629418) (lf 8560226090190170095654) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 62129454227529) (lf 102263910432826) (lf 1117004866230616140)) (node (lf 125358017388738) (lf 2056371) (lf 1008892086894460956) (lf 1103509461450686476)))) (node (node (node (node (lf 1400971) (lf 1130531060154433562) (lf 1400971) (lf 1400971)) (lf 1477224663142154308) (lf 16712130791) (lf 1116987273641525292)) (node (node (lf 29140078338053) (lf 999876089398591500) (lf 29140078338053) (lf 29140078338053)) (lf 186922681532436) (lf 3309863) (lf 7822284278442500816950)) (node (node (lf 1450033) (lf 96760781733910) (lf 1450033) (lf 1450033)) (lf 15504023779) (lf 3359091) (lf 963875880890449984)) (node (node (lf 1564735) (lf 7674737355146901635140) (lf 1564735) (lf 1564735)) (lf 15906726117) (lf 1026938372113596502) (lf 1026938370301657174))) (node (node (node (lf 1812127763) (lf 134701314932774) (lf 1812127763) (lf 1812127763)) (lf 44535388921925) (lf 2056381) (lf 1035922479812231212)) (node (node (lf 15637733541) (lf 747674507715854348) (lf 15637733541) (lf 15637733541)) (lf 2040033) (lf 3440955) (lf 1008906380545622070)) (node (node (lf 6863008549520194945170) (lf 8781415875692177211418) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 9003056068993060733092) (lf 3441023) (lf 112157702848584)) (node (lf 35737953509409) (lf 16040935654) (lf 1117019160754192486) (lf 1035951067114553440))) (node (node (node (lf 8043492070650799079562) (lf 138001460478008) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8707854109071898132676) (lf 925793) (lf 7896071253637961613364)) (node (node (lf 1053944578930204810) (lf 84666153648148) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 14832853149) (lf 3178833) (lf 864793391492759610)) (node (node (lf 1107989974220161190) (lf 792724797640802342) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9076870068535266394310) (lf 837768496066019380) (lf 136347495825480)) (node (lf 14161600707) (lf 1666396739890462770) (lf 954848888547246108) (lf 1117018060370149476))) (node (node (node (lf 14966579355) (lf 1103509466014089296) (lf 14966579355) (lf 14966579355)) (lf 1712332) (lf 3227925) (lf 1026919679543509044)) (node (node (lf 8707709976289488486564) (lf 114354578456596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 123160269340830) (lf 3490139) (lf 8634103149472806371386)) (node (node (lf 9224227824150620029098) (lf 999892582073303082) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16712016103) (lf 1116998270033264704) (lf 1008922872280514644)) (node (lf 1630279) (lf 9224480056518695862450) (lf 1035913684658733084) (lf 138004279394324))))))
set_option maxRecDepth 524288 in
private def p15407 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc0d4880910be056442180bb018610cc19e886b0e6a0dd439540ed87ee0fac0b080bf086a03b40d181a10d9d03b61fb83eb02c202fc1f18435101203b430684bb019202a4219886b0d821b341ba86ca897710dc21a86b910be10fc1f183f7029e20c432a8145028605b40bc86cd09760af429e86af094313a44e840ed90be10fc1f183f707d610d40ac816702d6210c05d80c3029e200205fc43f07c60fdc1f584350872137c30b81250db602fc0b08697034e202442f815902ce210c32c80bb029d02fe21c84350e06137c0d981b500fa0f0401c8615076a02dc380406187ee0fac21a843900c2137c05f80ed0ff2058c05b87030e020ef431c40ed81ca05c40768061102a1284311c1111021128621f83e307ee0fcc21d8435087202ec061880f029e0cf425086588c2b200c40c83f707d610d421c881102c6056434b40bf80c202fa0bdc1a70d2d02fe26f843f07c60fdc1f584350872058434b817b0db6069c404885f02ce05ac0ac86590e0a210c0a780bf086505ee21f81c481db0184076817a8943028437f417b89be10fc1fb83eb086a10e40e181610db61a5c0d3885b10be06fc41240ed81e60fdc1f584390c4606cc2e9816281bf10e421f807d039606d2030c43f07c60fdc1f5843502f612ec29e84a101be1c1c3fc816302a202dc406801d086e10e403e80610ff202dc30a843f087a0f8c1f9843b086a02ec061807b067a0ef401180390d161a0407680a10f9e0ed43ea40ed81a603b2345c4350d161f6405080f0903711643f6480d877a03ca403c12d028d037e06f881b01ca201c0698850900f00744f3480188661a223fcc43900fa06e2383c0e502e2034c40a40df81a61c1c0d484350b8e039421c80df100e055c4274707833e1c1a0bdc17b033e034c0be81310e0f1c1c0d1843f07ee0fac21a8161038a1a9a383c3f707d610d40b086ce82f7034c0bd46f1804601ea340c07d087e0f8c1fb83eb086a10e40dc815102c602dc34383bd0d0218e61da80388c4710fc0e5461580fa0fdc1f584350872047c07981b90c2a058a30cc131035205e230ac0b70779174e21c81b3016e2762267c4cf0ba310d41e044cf823e03ca25bc0690105127e29e84ba88ef14dc23b422987be08a428440f38072043c079402d803600b2248c5d10ba602842fc448f8a52133a04ec01b086e10d404e4485887e10e41fb83eb02c6072c0d940f38072035408c883c81ab00e408a80f3093e05c406a803889030e244304467804200da232c529090903e629a848081ef146c24840f38036019401c811501ab043c4254065887210d407c4039887e10ec21c8435007203cc00d806501aa03dc07f80f98122038a07bc0c101ab2124079803901aa217407a811110b10196079803901ee03e4032885881e700e421f843b01e6007c232810481e700e424f843f087603cc42c8105022202ec42444658072031c24f423b8a6e123a079c7f90072127c41480e5087210dc21a80f301c620ec004800d0026119c410806b004e11d4232848d096e06d4040823b1106203443e803f058a015a25bc039024a127e21f843b087210d40818107003e023c07140d582162122032c10910b900e6032817110b220a401c808100fa220c406882113ca00fc21c8437086a034c06a870700aa1bc424682ef08ca11c62498084807311c40aa8829087220340da81bb0072012c24084650926020c033849f13ca208224fc439086e11f600e806088e310e40dc4469810a015c176804c88cf01f44ee42b1892a036629b847c80cb05c442c84370872019430a843501b218b2032c17110b210e421a80650c32036432342298a7a147a0b8c439086a028e00f80de813b093c11c4065856210e403281b4807300e401f89e080cb06ec40682b113c618e421c8437086a0fdc1f581b902aa219c0b180b300ca208401f804b013a0734051887d02df008411d40a3886a08a42ab8036813b00fc0dd84810906119423484b708ce05bc0578171014620ec04e800082df06ec0a0816e814702bc0b880a3107505c6228817080cb219c21f8439086e0fdc1f1801d00ca00e44008151015e012c41d8481028a119425b816e87eb11c424f42b1887e10f421b843507ea0fac01a808100fa220c410882905e60bbc16289e510fa26f411c82b10b9e188c03b824f061d145e29c851693cf10e421a80de93cb01a440049e393be0fac1f183810865277e4ef89db88a2276a4f0c9dd1041277e32684530c91277621c8437003a01924edc4590c95276621a83c493a7274c25d44ad8a7212b24ebc41904060aaa4eac18f080204d40a849d38a7a12aa4e8c2870535148e29183de89db14bc27649cf82f213fc28284c2939b13a427bc53d09ed272e15584e909eb14f427a413d887206040c1813d01b918ee0a48473896611cc278829a8c7318ec2298638895f14bc25749c9883a0ab24e3c2b5060127160ca844c93870a1414c49c1801607d24dfc9bb003e023c06e49bd8042077411d4185887206340c249bb887206124dcc1930899134626884878a36121a0c5c18b026a053a36fc4390e19187630e818d0dbd137e21a84390e0d132e265853509bd08d6010823487cf0fd41f38195136f0ba4226450b8a72142a4dac2e1089926ce11382ca93630d744d5453b8a7a14ea4d7c28d051e003a4d6c131034205da4d5c0910171) (ReplayFast.packedGroup 6 0xd417d80c901cf039c2d182f30b65039e176845f0b49032600d801f0a86154c2a8895d01ce03a44b080c91299154e00f891d01ce03a449080c91231154600f815912fe039c074898d0192254a2a1c8cf115205644604541800a0dfc05c4521854600d417d8131003a154c2a0854d0aa2014c14382ed12820b2448a8157139d034e418803500420074069852105a5034e145856b083a04c400d8007003e111c16e81f501a6160c2a985430b2a162c0f38025050a21ac46380d70b59034e16e828b08be15642cb858f000e007c13e81f50b0e079c13680d3130915ae43e856b08be15b243ec86d057e15ba436c45108b2172a428c021003e148c00d800707422142395c1a90e5521ae010801f0a460e6c2d5831103da21861ef885f89e20a6242ec4f107bd216e1748264873b0f0c1ce485991d2237c035889490a307e4133484b8a0612c207ec0a901f921260958148904b065400d801d1049210e472806b111920f608f819f038d20ee18a8332906300d40dc8064905311642db482585c601da145c021003a0b6c1454821896613c4284481f896a13ca145c28b05a9207617582c88c1b15fc22b85cc8983035c0be838d0a0e13022d8c60d0b61206628183308b53141c1c64581835216022b4c5a9035215a240bc28104c9205622581ca89d711642bb420983a60824275822e90230754107480f81ea00c2047c08f01b51d461bc83750ead0dbe1b7837306d61d42406c459101311443b048039002200c22984570e71200e3f884610e79200622c845108ba1cea3f1c315066d1f66162822a8f9f00ec01f88888e6f0abc10940fb81f600c2395c0d70762260a383c1ab026e05fa380c2e9005601ea37fc31306651426142829a8a03140428441dd83ba083a36dc3db066d1b3e12886cd83ae07d2365c3ed06791b0625a81468d73037c285833107b20a62357c28b05411a9e0f983408d2f0b7411882ce8d170b7c340c05b05a11966192800e8cab0c94191800e831b0634226407380e61302323c12d02f9070e09281c28c870ba40ca8037003601da31ec2dd05a914560ea820c804f0044013851501f211d2013c06f004d18e6171807a8c630ea4133462d864e0f02291c39f0a45189e173844c8c4703ec080461789f60b1a30ac07301dd04ce099814e8c1b117c2e445d987420e6a238c0f908e1174e190833a8a7b06b401b4535810200da297c3c307820c9c1cd4529839e0812293c085005211dc24a452582b205ea291c3210735147e23f84788a3b04b40bb451b848a00a228cc463010511b6026848708d9144e0ea81f48a1b0c2c140410184b600c207ec101089203f2282c2590061076e0ea81f882cb076c0ec83fe82bb05741f8816489af14bc291446b8a5211aa23fc52908fd131e29a84d6896b131c25a44ff8a0a13fa278c50509e1141e28e851889bb147426e44d58a3a1352281c51d0a1911be29e846e8a0314f428944c5898a140a273c4c509cd0c76280831c8933146c24c43df8a4e0f7a253c52507bd11be28f83de863b141c18e411d894e0472000c46f000111b6236800088d711ac0004031803600c219ec403067908de0108236872f10d41cb40e3803e038a06dc01f01b5037600f80dc81c3007c070418188720602168c43705a10e6e21a839a85a710dc16942d5886e0b52167c437059d00be00d802e8067006c019433b88060cea1a1c40306850cfe201833e8683100c1a042a1880a0a821ccc43507310e7621a839c872b10d41ca4151880e05420a9c40702a5053e203814e8867100421941878872061a0c1c439030505fe21c817e80bf007402f405d803a0172031c01d00c50b5e21b82d68317101c0c545d183ba083229cc3a10899129625880738a3a1292038c073089601c207fc3a901fd14de1d4825e8a430bf417f829105a9123629a848c8a2b00ec02544c988c2021a08cc4590f6d04561aa84c90a2901962e8811900ca045227cc45f0f6d13ae26684d98a6e1362267c01f006d08e601082388233174408c41bd837a176201cc03910d912ee2e884cf0ba2067c08c41158976045226fc2a700990456428811510d9133e03284ba897b068404144bb822612ea08cc4cf023212f2267c849022e21b2264c5390a420f7a25ec11b108512ee08d885888770f041af43f380ce02121f1c5290991019600f8064836b11443ee417b807e012a0bcc07d036905c629c84bc81db14e427c40df8a7213aa05fc12d029102ee096817880c3018405d80bf01be03b442d810910a20194085884281db10fc076817b038e05c20bdc3f707d60582076c3f707d605840dd8435087203b40bd84de82e310d421c80ed0db5037e21f843b086a007c00d81030aad02fe05d80df099e205a05dc06107ee0fac21a8439017e02ec0b887f900fa06d40b18125016e190c1de86390c7905c603080bb017e10dc21a843902e206cc0dc8125010218b440e82f305de189c15b863082e301841f183eb086a0fcc09281710c86205431180c3016e10cc40f863d06de19121f9c061017e0fdc1f58163087206d401a85d300ca00e408a8814817702fc1f183f707e60fac21d84350872191c09287ed036606d403e81630176030c05b881f067a1f8c1b487d881db10d407681a103521cda076c4350d9e068c35340bf887e07141fb83eb02c202fc1f183f3087610d407686a70e66)) (q (ReplayFast.packedGroup 6 0xddc1ea461789ae185a33dc6bf0f3a19ec14484d78256107426b468b80a201d209ec05b031e04f4345481784aa01da123c227048d1f2609a818f02a10c9643e833883c722cc3e4871b064a016c02881e30e561f0c49884fb09fa13b428383810f6210cc20f85a311be205a192c72b0f92063c1c08935064924c63d88931123e114c3b648df88a6237a3d8c7b308a61ec231dc12b050e18ea14cc26f048d078e3e4871b0e56078c22f84550eea1edc45482990ec1109620c828510c1078e0f188b30572063c02d813d827a0bfa192c325084a26fc00681f5067d24d61f8843291bf1ec43b687bf044e237a498c76f123e1eca497c1e71385078e02d82df03c60b4a496c31f067d2496296842e85330a1c0f3826d044e0a64123892189ba13ba48fc2871365247600681f4902f1dbc0f3874a8d3f05b434f432587f60c94212413d806a04f232ec01b0042205a327c66b0cba05ac3274917803a0014212438d862e0ebc1c647cb831e01d2177c2ef0772089c4d3416f82de099a158c047056202123e4c7c9057a1f2a3e4c45308aa114415e87c88fab109c05b831f06fa0d823adc20d06c504f6040813c8e57100c1d2854287f30dfc06941e385be1cac0f183a507f11d3e4aa82a7122d0f5e1eb837506f61d3a1ebc7d506f21d6a064c3d70191109606e89ba87ff10941ff485f850a0f560f583d510be143a3cac2850f29246614381eb0531150e21c85428e9b1d3433c46b983da1ae248ac10b111d150602183dd0fc5108e09b84eb0356108c2a0815e883704ac20d846e8cb3196419e49138256051a1fcc18f05ba016c16883f907fa26fc1a0825100ed23be213816291d3026419e48d1884e2342471c12b02ce051a39ac12b02d2051a395c2df031e1caa0a4c1490e6a12ca46fc31707720e2a124c02504911d3622d874c8cff114433f475188b61d42288c189026e06ac0c043dd8a1e144425a84f107ba052a468c0b706c50f761ee829c8e6b13c414f47238e6a116c39146798d22115433c48cf91c623bc03588a2831b10e40c641078326041a3aec37506ee1d72361c1690d85231e0298646918322ec22984510f1d22ee3c884590f251c6e38d845308aa1dfa38dc79108be1e02071c71b08ae038a38dc71b08ba1e4a459c8b10f9b1f2c22984510f911f2e45887cb08b21f32458c45508be116c3f847c38f8622a622a845f0fd91f163e288a78cee114c33d47c588aa117c347473d8e7a1ca622d845d08a21ca239ec73d08ae118c3e6473d8e7a115439347358e6a118c3e248a588ba1cca083c125020d220e4e9851c90fb13c428747c78a5a12b406f814907ba0a6a39dc1250152041a392c72508c2118c3e347258e76115422987248e771cec22f872890d7010c284485183d6270a425c60300861e3a40dc81b08a611443f5481b90361fba418c45108b21a3a409c75908a6116434847d38f7a114c3dd472388ba1c8a3e3c7cb08ae1c923e1c7c708a61f0a071c4510e31024604880e28eb31a3c228868c8ea311442fb474d88a219ea2acc3690ab11a0600d803686d70dac3a84597833205422b6c0110b2d065e174856c815b065c05641e3847208dc00681e30d020382395c05b05a20ff44dd4707855e1452380c321073e0cf237fc1ed0fc51b3620c840f082a1fa2360c37706e20dec3e9462d86d20ddc1ba875886df1d4c1b7874c8b8b074411f822a836f06e40db8189137516ce1ab820e8b5b0ba403d45a785ca0a822d1c2870531149e0088526861b0c3422645a1847a07d22cec29703e9165e03780288a4f01bc293451f8022147a2cac3f90541162e050814d0b0f212c19c4583863e0cf228fc06f0a3d15d62ba892d00da22ea2bac06f00d222ca2b6c3a9005609a22b5c0a10671147e014851f008d15a61d3844c8ab3032437f436586c618b41b24553884610ca2a8c19b0e01151e41080be87270c7c1b1435f87220e4c1af423584a2075c11a4543831e26da2a0c09101b9148628384fc89d70624383432d895612d42378533065a10ba260c439031211321eac1eb07970c54198439d87aa0f5c31d435985c60c3a193c1e906f20cc2145c6cd067503263608510815b006c00f83a7015a0412061c0c3019213ac2bc415b923e257c0ad89888193030c15f857508be15da061c0c9057e030a0fdc021003e0fb420f839c81870324412856b10da20c401a801f0ab615140fd82e10b92030c2d3828b10a206e42e683c10e561712061c55b0b920b8441285450262007c002801d00a60c9c2e280d71272244c0ac8157126224ec05c84c1127a0d64061893f079624da260c01f003a035c40983cf078e24dc26081c1062a11341d285b8864f0b842ad8021003e001400e8523074221442dc839b080a0c9c22685890b7e0e0c0c8836d0ac202bc050892e83f700d4010801b003e00742c880250a42035c2e2852303f6169c02988af114a055c0dc88b083f716e42c880350036001c145859903f606e42e681ed03522342290c0350036007c46188a702ae06e446240c990da16c415c80c90b3a117c2d042ed8042007416f82d2819303240ca803501cf06e40e240d3883e10ca064c2a30ad600d4002801d01a60bec064841f017206e407382ed0a4206a42b480530a8d14864c9892502b225ca064c2bd01910bb64a0891502b224d2064c56b01a6148421985410546) (ReplayFast.packedGroup 6 0x3c40b6816908c6237c33880f102d20b1c231807308b21ad2039c2c70ce203c40b4804308c6237422281c503560b1c092819f0ce20514078816908c6047c221807b10b6008c02884590c5201cc3764463856e24ac1f4c45b08b21aea163c445039619c4078816d02d2051446f84450396100c1f482b7058e186c48b86f1016e20e4416883707a20dac39642c788b61a8a078c671028a110c201844508021014220840708c603c40e587210e5e1c6415b80430e4e177403d871103d60b1c33c88730d9e07e400680af0c2e07f233cc4450802072c38882730e710b1e163882281e3031c33c407381e201cc05d46798ce2051449584010cf21af435b4679906e208c15b86790d7b20140608159105519e620083070d79118e33c892b08c519e62318671028a19e4378c3e107d21bc233cc82d037e208a231c67102ce100435b82b708c61af2338c401080e19c433782b7080e100433c492b87c20fa40608162922f0f841f488e7818a058a338c671056e1004203874c91c303d40164671880e114433848df88b21c7a46ec4590be5051e1ed81468eff114c3bf45f7849e09fa2fac5f50bed22e638c84590e2d1ace12c802e8ccf0c4c20d464f8086199a211c4230c9e1acc0b3871883b7100c202887303b621da458c403080a076a457c4610e5d05f609680d702f9189e202819b0c4d22b615785d0915302a41d3833c914f111c2248076856300ec158405f85b20b8c02f481d93860a144e54177835204c40bb47a7903a1e9c036892a914b0b9c150485b888a110c03a481d80de1e9a40bc06f00d222b23e9c991069e258a3e6c0b7019d1f2e3e588988f931f2444747cb91da01ac47047c991ba01ac47347a7917201a4457455b8b72156c05085608e631144365c4590c091b260ca80768c7b074c103423b847612520b2c109112104fe006800b027e05922f0c5e106ee17f231ac39f0f4d0f4e18f86c88387064c0e14329846218f2064c3d30191082e10586350c35053e0558935029e1124365420b8652082c1b146cb8d9610ca099c19102651b261be833c8d0b06440558132846708cc16745f588a617d2102c6c90e62059c342405783a6081201ec03d00ad025605180db012a0e523e1c30b04f91e9e190839689a7037c26947a5850a0aaa3cac2a712d91e2e1fd83ed02c51df6096846e8e77064c39d45ad805616b20ccc19902a51a9e1d286a684c70204340405985be0162130c263088e09823b6c50b06711d0602180be8dff006c01082668de302f40b1432386860cf419181f48847108c327416187f60fb40b042118816084235fc1950c711036366840c81df035c07744a38872063c251469f84061eba349c4b50a6610ba290c0210d25016602c85208a37035c0bb4015802a146a349c1d7001d013601d804c84231b34108438987121e543be41a383461a4a33dc12d10c118d609c813b001d18c614482f313ad186e21481628c2f00ac42d4209858a082230ac3a3086a113220bc40b082d16b617486308b2f0b7c1674587825a04ac34a4521852a0b42206c40d0f4d13f6228870a89d7100c1d1819b086a128e171844c88471a7c21581690c9d104e2c38146864f0c5419343fd8816103c3d643ab88161044369438f88b22292114c4590d0d071e06881c68423104c3d241c7844a0e3a09ec1d5042104a609482bb027904d61b687e4825304d4094842b103504d6094845908a2108c09a84eb0da504d6094842b11821164228813d05c6063c21c81c707fa0fa409a844d0d1e0eac11484fd050e1eda0e3c1290856230422c84510b2e071c34784a30f6d13ae0c784ea89470a1c114c3150451108e400812887bf117422c861a87ab11643c5418183da108a094c18109460fa409e82e3031e10e4498813d056e04dc1f4812907fa04f4171818f0872113427e881b027a0b8c0c7831507aa105c290838907be13fc2d6807504b6014440e835889fb063c02d881705a9060627e81808a7f1924050868c89fb0adc09e44fb8ec6114c3af44eb835607120e3c13d05c6016c3e541818946206c40183d503020e240e384d788a61eaa0e3c315027a0b8c0c782f308a619242cb88130142135c36884eb0a2206ac0688051038e0b2408f861509f9135e26b84fb0d160b220c0c1810a43114c3da43d58f5e1e4c3f8828507aa1d8a20bc415082e1ada251c2bf027906060c7805b030206b40c78917006d108e0f5874087130a1c144877a865b14844d940c981920cca114c411045107c60f882a0858f0c1c41b413d827a1f3409e88b0845304ac0b4846f10c20cb42958147065e10ba0f1c2290fa504f609e81e30fa604f40f1822988aa117c3ee413d857a0ae44548725084604f43e488df114e1f0c38d87b1062a0a1c11484530eda1e6c35d82270c2d08a618a879d0c6a1afc3b7841d014204ac11486fe827b22a43928423031e0ba43e1871b062a04f43d8828713aa1f140e281cb033e047c33d84530c661e6c35d80a1083a0bcc26b84a309f614fc07782c70712113a33dc6350cf6028425186f101e104f60c7872500b604f41fe89170a7a0602454c2bd057222a239fc1ed03d61cfa454c7250846275422f84550f8a22a43d687910da604ac18a841d050a21840f58760926f079c4e189210495185e179861692630eac22648df8802078c16f83ab098121f642e829c87ab))) (q (q (ReplayFast.packedGroup 6 0xb6e16d86ae86d313bc1b4831310310cc61898369066115761b180b48a971bec22c86f881df0fb419f406d80da03ba29bc02f005a0b8429b43d787ae1f5c3ae87ea80db01b403780691155152622281ca8a870094027452583f207d427cc3a50b050b561df804305a91186230870f08b21c42230c45d08c21d7a262c8d31342090c4cf44bd90da1722081c1030c1912be39784610fb50a864d782a089531f7c22987da852b114422c877485270a54149800e894b1eec3cf82f10fb9127610181208917181c229860289131eac22987ae875f0ee41d74487805a0992239c02b075205ba113c28900a6089a09dc9c309a60872020c13b008111a60c982b9056e1cf2231c4610df1115e0bd86e288970e04454443f822e044c4ad42d5903e052a167c2cf05a910ee15e8421857622ca20ec417083a1b52094c32b02510ad611f82b483e30b940f8403d80d200f2205c42b0815107e1cf85d2881b10fc03d440b88161032126c2cd0499104e15986ce87ff063c0cd80da87eb01f42674229845219d422f8686879f0f3c42843f1816e05720c6c3a9031908a611482bf0d110f3e40c84ee877f010c14f43b9877e1f941dc87ea877f0ec41da87e0875f1fa43f883af0fdd0e361e1839487170c7c1ff432d8702154a113c227065a0e2a1bac3a10a8502c61cf80b086df028428584ad028f051c199436b86ee0dd43b143658e7e1d0c0f4876486bf10ac45942fd8d92209416f82fc86bb04b420942cf80ba018c03f82ce858f0024006891d058e07e21adc1a103521c4a17ac0d70719092e125815c85df13e43d9413588a61dba05ac0b50d8204d41bc83730fa104d636087db06561b0409a42d7833601d213bc1890389093603f82fa8413100c2b441fb832a07120f0c3a904fd077606b8176837f014432341b784621762054c3a701520f4a0d8c07d00e102d61b7836b0c5a1d7a027c04f036e2284056803681630c841a0408786ae20442d983bf070607841cf8340809f021c44780b5110e021c44781bf112a021c447810b1126031c446808b111206c444e888b060a013c44c81590a4a122424583f5098a02c41a2821303ba0a8c44d82c505e9013e027888682cb085429440b5816a227a027c087111e042c4498165112e021c44780c7111a22540ac804e836307ec0d88893010e223c0638895111a022c443815901620b5c1a2889904260adc14041fb810e223c24e8487110e22542928889037f01f40fd41b1810e24520b2c08704ed048e126827e816b02040fd4087810e03044494087810e03e40d8810f1146042444889b111320bbc03e8081110e1f3c26f889e810f06c424984a90182222c44a8893037e021c18180b51356059205ac0c5114203044498895111606fc08788a3068a02d41ae835b11320d9408681230212225c072889100fa020406e835f110e222444f838511360a9c104436587a20a0444e41b18362228c05b83c2836303040d842ef821a225a15ac1d10459013e15a808b01621274243804f00960a9c3e7889f003a14d216bc08b01620ad6085834f112603344504277822e223a125c0c1039107ee08b8896836f0334449810b018a223a0d8c10f1125069e016826883471e9c42c4187847e09da07bc48701ee1264234417b834e068a02ac03f08f211d423d8465091a12640bd84bd00a90616239814a830707940f940ad90da02b20adc043119d054622d85aa8207117422c857c815b02b408185b0815b001c05682b90419040e0568007029e0ad410640fd804a092a077c84311b501b645a892700da239205cc4a501dd02b605c80ad06ce154c2df85c906e21622061c06d116d02e6056815106ce0c7c46840ad82a20d9c07e80ad063e22a405c8127063e03c401a801f003a040c0c140b9863e02e445480c281730c7c4548126815b054407e801b003e00741b3815b015a0e9c39d88a907f60fb40c280b882b70d9c0ad8126817310cc01a81b1000a02e42b7857f0ac215e42df816703421f4a0adc01f003a118c0e080c302b626ea07ec035003e00741b380fd036e056e1f88433029f172422985cc824315d43e54103836e0fc421d40fd82a207ec081812108ae15c40a780fd0ab9053e0d080f10b8e006c00f80d7135a23144be84bf01d612bc4a788e30156158a090c0fd02060d9c0c385490aee04840c38565029e157c0b380050866056c20f80b882070d9c0c3810305ae15ca0c3c01f003a24d40c342d7820603c42bd856701fa152c06b857d0b02007c1e7897c8207006c00f818301860e9c0c9810283f7118c30640fd8036007c07e415186ca05442dc858906ee17220a8c035004200742c783ef084205442ee82ff05b20b520a8c58f00420fbc00e82d7000a107c05c801f006a0fc40db81fb08c60afc002836705de112c22483a9024e0544067444b8036007c002865d08961654063810302a3054405745958036007c2ca80ce85df0ef4177458f86ce10ca1b2c61706c90bbe2de82ef0b1a0da42c742ef804216ec2e585af0b860bbc2d245bb86d2114c2dd45bd8b7a114c2e0436586ce16e42e483690b7e109c05b83648c2f0d9c2a9406b80d602122eec035138e0bf22cac105024d118e0c181c30185060e00f801d0312060a163c3a50cb107ce1d2833a823f0b940f985950d4d03c600f80210a4501ce0398401080a2302039c2c70ce2) (ReplayFast.packedGroup 6 0x89e1bc880c83e3182421588b3057603ea064c0a101910686096842c833b1a4c489416b88d206720b4c1ed053905260a481690879052632f816b0ca104ce400835f00ba06d415d8133005e118402e81fd08a2116414a89db0c0a0d940508025117904ce0a481331061052602e81a1057618240a4805d03e205240ec816908c2116435886ab0bae183c0f6804301420f742b541f188b215e20ecc6091061052602e81f1029211640ec414980ba07c4230845908a21e443ba86050c9607b40a441f18c1219fc22c83ab0cd2159c33241d98f060e742fd41c18c1203ea0d7c2a3058d035621a8439036602dc1e280c101a9062e412803682ff0ddc2af4121824208ca0a4c0430b1504de0f683388243007401082d281c30a243be405d900210ac02e80e11166209402fc45703f5017602f805c81f71144215813680bf03ec2c480e080bb19c402f812500be030402f805d01c203343c5833e80bb0d7c02f80e100ba0704125405d81c20adc4e08121006607140d7805d027a114422c87e70f5a1b2c24e8760826f116440988c1073a1812090c27701c1017e070805f06fa1f3202fc67106be030c070805f06860d041fd83ed11cd017e2b1814900be030e22481ca80bf10ac07080fb056e062c201891d1382017c2288063027a00cc19186cb08b20314061812110360a543d687e70e161edc1a98351044d017e09b8189098214440bf805e8317100c1cc8189138224740fa852103b20b3a07dc35f0576118407d41498326072a07dc39f064202c407083d304ee24741cb40e18c120384076c0ed02d220c2070c0e101db11640c540e1885622cc0a482e3080603841d380ed100226e403283c101e7049407940ed81c213ac0a440e18576052433c8653082210bc29680ed05c6038422c8801032a10ac2ca845110360a5433a87b681c3194c3048411085e19e40a48801032a07c407d82e30a5a11640b880e102e201d402884fd0c32191c3f680d70c9519e61cf8149080610d42c788008b471edc2d1879081f7016c45380fb0ac519d6345891e83e3100c2c7803103e10e76021839d0f8e10ba0a4c6710c12116422887910eea1814369868f0ec2079c0a4467188561082330c2eb13ad19763a5826f0edd0fa622d845907d205a433b465b84620e3232cc7870ef2080c3a1465386ce1c04055462d8ece0094310460d88b21c0a112c2250a4511ce17484728667106419945e98d3e1d8a199c2030665060630681808a0302cc1cb43d78bd21dca0bfc0dd02fe01f44dd435587ae0ce2199c31306aa14041994629857e1c9230bc78f07621e4a306c60d0c2e1e121ebc7e307ad18260a986090c370afc40145d981b6176230bc1e703d61dc2306c1e903d61d9a29cc4350a710e6621b83988c13054c392439781b60e5a2f4c1ed0f1d179e00581f88ad302042b4419185ce0ba40fe41538322054c063819103950e5e1e183968bbf114c22f874a8bbb114c3bb45db8f561ed417987f08ba711543d645cb88be1e622e4c4530f41171e17886048b87114c3a545c188aa1f9a2d6c4550ec115be22a87dc864b07ac192885082770dc413781e7027510f60b686a0820b007c00d8104883b179c2f482030bbd1036234844c87bf0ba42b742c7881e1072146c005058d07c621e840c81ef0a340f8403f807e03da102c3df0409071e2ac81c70b5916fe1d2833c8b77118440045b185ce0b5a0dcc081037115d64e185f288c3064c09281ca885b04ac34c40c38f92205c061892887bf0f7c0b4816b0cc10f7e352816d0ca50dce04081c4866f00c403d419987b20cda0a4c12b02d2010c0a440ab901a0dcc1bd80ab0ae9062e22886d281570d7c15d80aa81c308a4304865b03ba1a3a055c1a101521654055842b0b761182055c5b1034202ac2dd8367034216c41bd892d0b060e9448e845d085a0f7c0cc87150e6600cc2ed80250316038436e80d7118516ee2d881a1015616c40c881528b63200440685b10132068418f820b08560d9c1bd881308a222cc21686d3122612cc27885bb138616f615b87ac8b7707940f381f30ee916c640681a106ce160c1d285b106ce160c1d2842b116616ce01886be8b630dec019842b1026114432587750c0a0094021804e8b5f04ac0c245a5825a0612167c2d9059d15ee3a08043104115e6361867c883f01440be420b88b215ec10581a106ce0c8445487010856200c13b808f0af1082e0d08367083e082c21380b70a2a0e4a2cac42b1181163e17189c48af715ec0d0858987821f522c0c8130d0a200a105c459041515fe09285628afb0e9c4dc420b841615ee2ba8373101110a6053800e84170d9c21480b7015a082a2bcc3c30c6915de0d7815c87330b642264095812a0e622bac4510fcd06860da83790856068213bc1ab04ed13ee22c845d0e5906d622c81b488af06bc01b4185850a010c0c2436b88aa1d220d0c45103410d6e40684fa83431d541b5876082f705ec34e817b06b61b5a0bdc457034205ec35442458aea0914120823f119109164cb8245119515d6466899d048626621aec0a106b915660cd85588ad301f42b4835904b6229a2b9c07d00e915c64818905054e235a2b7c18d06ea04a22b4c27f06b1159e35c89248acb0c5c42e4559875200ac0824293814215620c0c74503021d4a119c2930466003a2b1c1950395157e0f58313079d)) (q (ReplayFast.packedGroup 6 0xa8c4788413056607d445f8945047a15b448d847908ca0132121c8f100de090c11e856d0a4e11ec24c85188487246c07988f105f225941218527060609f217cc2a3123614544b387c30f2903ce478804d01e6120c18184770ada08f413e406b91e2093c17c88bf08f211ec232849900d624cc18083070ba101ae478806f0a3201aa180c8f1061a01fc1668301060f0a8c183430d92ce23c40e6896c860f013448d42ff8606021217cc8f1047a093c2b688be8477007c29a896d11e225141fa893300d20b14042823b0079073648d803b09bd06ce4b582f9019a0ad44b3830303660f0c1a2837d03fa07e411e81cd04ea132c10341b392be06cc4b542f9856a0be44b342fd854e246a17cc96b12de086417c81d712d20afc181824907920f444b8895f018e0bf438083c085fb08640fe80b5047a0d1413a84cb0c790be60fc896f12d609241e483d112e2257c06385250e020ef215ac51512ca0c0c4b588f10ba225a411f89450a4e22fc29b8067010a125424d84d909ce0ad413c838507660f044b842cb8c460c32161c53512c5091603f82fe844b0c1c04241bf8a2a259a0dec95f128a258c0e481bc836725c41e6824882c70f0c4b840f380de11c402640d58ffe1ff422640b98172201a03cc07901a206fa054c43501520ef403283f707d610e407981b301aa058a108c4030421059e0688225059505863f484530fc9053e02f84228293017c0a4866f0d6e059c3904035829e007400d803505f9053e0ca8373006d03c616182f8812b182413b82bf08c205840028021104a03c40578245012a0e84099814e848b03c4010801b000e007c02f852f074207dc13f8133048a16420b0c45702c103ee10580fa82c3070c0e2844904ee05740b083f10a010bce1ad8249057e177a130c883017d09261ad8761057e0daa117c3810865083e09582d4840b0c7c1be85bf00b905ce00d802104c9056e02f8204811f023c29141038806040a0a8c3570425040e1d289b480db1cc4245405f8c1201b4081832500bd040e036805f074e0cb4081406d82a20adc036815b016e109c1be839300be001c106406d80be056c1fc806d105216e20a8c15102b6017c078858882a3056c1fc815082b7017c10780f1045e20940b982bb10da0f1400d801d0ac217342cc83b902b61512107c22f08c2017c0b98007000a01b42da80af0aaa161410783830492080c15b859e849302b400d801f130e23540748958845f05cc459415180be01b40a885b882e7017c010801b000e01b415f832d05720af42d585b50b0a083c2cf81f90b6e0a04139820304c213142c6405f8c12017a0a1c4530cb9017e0a182bf00be05b62308802828722cc196805f00da0e9c15f8461022b045427d88ae822b05b43ed405f80be200408a405f876a0adc02f83b5022a05cc0a1805d013209dc15d842b0b02114419f4143876a05cc1fd83e9022a0aec13b840b08561604228845911820c8c40d86050fce1eb4142886b028615920b9c06d036a045608a8173065a200a0b9c06d022a12bc15f83b4822b0ed415b8114827717743b94115876a06ec0aa82bf02e609dc25c84d9079e100c1fd82bb02760454108c435073e163a09dc2bf05760fec13b821102761d7c32487ab0d1a180c3f887e50ee61e3c38484150406079c497812d103a109427782f3062e0c6426e822f049104ee22987630f5e1fa43c9877706f204ea108c2bf04ee0fa408ac3af04220ebc3f887630d221ebc3f487930e1a1fbc1bc86cd06e20a1409683170229084610884530c921eac34687e50fd61e3c384831701ae0a1409685a9094d0fa61d28277064214041f443cf876a0afc03684a882db19f40b6872c85eb141c17a43b5916601b419681e2874f01b40f143338a420992167c74f12ad06ae38684530e1105fe0f5833080db06ac00d8005003a1824167832b074e05fc15f882508c215142ad80af00d90c9615f8102835705fc15b843b02fe0e9c1fd8461057e0b3c3048333065602d4409835b079e02840d5832509ad0cce19580b50f261e243c78745076a0cca1fdc0b707d315dc01b43338f1219ac31083330ef50f3e30f862b0abe19021d3c61b02fd06ae3b187af0fd20db4192417f82fe0ae4459417f879e0fa40d5845f02fe0e5e22987c083570fa43928397079e070c0d58609074e1efc3cd86770e921be41898285083207ac33d43a787d20f3c459855306ce0e9c2e043e988761c6a1ccc4550f210e5e21d8609079e1c6c160855306ce0fa41cb839902ff170c0bf84530f390e5e319879b0cee0e5c3a443e988be0fa41d3c5ad03d60e9a1f4c63f0f461d5c1cb86828667028419943cf87f222ca1d3c45f08aa0c4c3b083cf0f590e663a386730f3218bc1cbc0a106490ca6142866084cf174428a8266836f1a5c0db832900fe133a1bcc5e90fd10d461d0865a868702dc47742cf8c120b3a19fc4590647230430287ad0b4a1c2a167c5bb041619c41af82b708a210ac40989db0856028422c88c106b60c943d64227800e07e437f41ad819220020c5c72901931824064412185be016409040c9844e07c42bf81f1019216cc06481f103f60b3c0d6818a859f07c40fd82e9032a0b1e2b980e681930fa42308831019214b41b789da8193114421784110192184a144c68b017507c630480ed03e1092e29e81c4846702842d741f183e2) (ReplayFast.packedGroup 6 0xafc3e2411982321ee415f82ee81a70afc0694115822a07ac0a7407782c61c241ac819505c60aec15b878f00ee1eac12487b5071218e403a817b00a2130420185db0fb60b244e6885082c70aec0b18359032a0b8c3c7863900ea014415b87ab049217dc142817b02fe02ec25f84c309da13fc497877307ce165c0b2417f833e07ea0bdc02304d6096c49b877280ef016c03b41658f6a176c164416382a61d6203bc2e300ee17dc16941518c0618041d88606828700ac35f412f815610ba091c24f0061046e1d184350c4d044e20b81af0f5d03fe31580c90c4900be016802f08d203fa087c45f0285042612b827a81f3049431b40f382c2017c064815a81e3182c064861081b308a4055883a81a7117c022408f82560a4a046c32b06a9022602f8578810f0e7402240858a96021423186d8810b0ae437582bd010e1b84022843106fe021437a84ef0a060e04379817f0df1021e37582bd008a054c32b86e10aa6034c21986950dea0fbc1f6808709d2214449789c30de6060c37240878dfa1bac02282850dc213d420d863106260c5c37786f30dee06dc4548701073e0a2c04740858dc20114428822f0de501fe03f85e10bf101fe1b683710bf5009631680250c9d01e6201838a80d71054142887c80cf1824409403f807e01da02bc4030af9012e174819b005601e42ac40458efe1e0201ec3050f4900a64bb89a906a6268a00bc979069e269200ac94511e2011401e896b002a0c1445f8029047a00bc0338085092e119400b81cd12cd005e01e8015117e005c4b28029047a00bc018819b108207542d081f705ce0822014c91b007a01144b583050052012c23284970991012e478803b002e259402b8044805323c401d801712ca00f4022896b060a09e4271846500ad005e01e8015117e01144b58305005225a447881d1047e005c10d821512de259c06680cb12be043c4b881510572021a00bc609002e079413a84e309ca0f8c24c81ef010a010c03385370cc500fe12d81e1006100f603582a300fe259c1068007006e00340148969107e210401e8933048601f445f8963021a10fc4af88e107fe0b2c140403d808a246c0148969009625940e888f100d20b1401f803d09b612343ec8493047a0bfc13e407f85fa0112035c91b005225a4025896503a223c400b803b009a11b424184d901e622fc03f806b12bd01fe044802912d2031c4a5808d12b603d440780dd047a0e14116406b805225a4086810912c6256c11d83030501012e48d88f1008a01ac0268465092e012c042830301e622fc12c827a80d70a8c15381be80af137c026896705461452025c8f100ce01bc35988be808b25b402289670096015c4b58015043222fc4b780cd12be0434131896280af14344b6404b92da012c02b88f100d6036403f8069048a24ca06cc2bb036501fe0358015117e012c02b80d9126601fc34040d98036014406c802f00620b5c2d8819113820b0432a844a81b3097406c826312c606f408988e112b503660288075032a063c131896302ba05ea00ac8f100de0052035c04b005225a4185827d04b203e2025c02912d201144b381d300ae2594078806b092a120c478891b0076012c06c801b006e14d403f89631266069425b40d981b200a44b480f9848622fa06cc02912d201144b381d300ae2594078806b09c20364103896b030e0d141db816281e32594014896911e20c0c185896b047e09d427084e508ee12642b688bf07e614da06cc057005225a4022896703a6133424784e300d60c0c185896b047e09d2035c4d9005225a4035896b04fa08f4078822a80d713640354057808a259c014896911e20a8c02b81f5123501ae07885c4808b143415782b50e6e0fe402282af041a077c286870705820b6c45282fb005e01fc45f81a301b1011639b82af041a143407b82b507f20b02014c029117e2514478806f002a01ac13f4029825e093c4b5811b04aa094c41f8841008a019c014840d005900a601480f8823700a44568966808b25144b68045060a0212014c0290246008401b808112c610fc08688e112bd00a60b28123025e093c12980290042065c03a818f006e02044b1811b087e25c41c880a282cb0084091807f006d048e097824f12d600a44b28215128a08f44b6830504ea138c2478122825f09fc4b5802912ca23c4097816505460abc4b3891b042a14a40fac4d100990596097883f005e00c40cd816506120b5c30a82cd04710596018802f025e093416b82df05f608e404089630226256c1c8811b12e104be4a2827f12d625b41828045010a019c01740458926011407c802912ca125c247896d02470bf40b240f98ba2259a022c0f905f100a64788029117e048c00a806f128900a6128802f046a0b7c1288031005e075c11b819b107e185200ac8f1060200540f2896b11e2251448d80d912ce01144b481d7025e07d4014412f8022149c158823d0b3900a6010896b06060c144b6824d126600a402ac26d04e20922014c8f1002200a402a82c2808b004412081d30052147c23c847508fe119423584c7008a0134097822d054a0aa418d886081b300544a2896b11e21c1c06c896d0ba20c144b482410a4d00564b58965002a11ec24c822512890c0601d891a81b323c4008891b05f200ec241847701b20054014804712ca08f414b851285f30c1c47841f583ae)))) (q (q (q (ReplayFast.packedGroup 6 0x142c10580c9075200ac04c80a51076201c0a486e680570324043802b00c603240d6820b02fe14b40ec82f3028e00ac07180df002624641d4842b005e0244067806902720cac1a1838280d30344009814102fe14b40b8814901e100be0d680c9005605fc29680df05e6246410583a9005e01a406280150222042c4bd40699202250c06780b70166084c0a48949133601a420e40e381ea0304066801502222602043c1d9028206b410580e305d20b84172808681c703240a383a9020e06b40bf852d01be0bcc0098919085605bc07b80e282930b9437f82a081e3114407841478856051c401410d931e26bc07b800f008205e40868994828f10d4073c0c901f20d7a070c19505d2048a064c9db10020324105805f02fe14b41b781d881b3103c07040d5828e0362040c1e705e501ce0398195100501ce04084a9100601cc045408180be200c01fc0e703f60b8c040807d01aa00fc1ac40a3886a017c051884e81f30ea417080f8827f11a4076407f80fe0bca047c5ef0baa023c2e741278e3e04fc15f8126827f117c38e41278e3e11643904005800a1852091c0050a71047e002858e823300141ba4115800a0632082c005027d03fe00284a281f300144dc40f3800a1302076c005089902be0f382988153200405780ed016a182402e86530856114422c881311661cac1d5870b085e02a429640f18cda17b446386e881db02bc02e811f015e194c05a81c0810f10ac22d874d010e1d4206dc2dd0025035600284c1032a0b1c0fd40b58c1203b2056c2bb0315022e171803504fe0c3a044c3b1045101ee1b882f280e700141ef402583d60ddc1ae402384de0bca010c1eb05e5007e0cf815e8027058c009401b83da06640b440138036004c3da401b857e05943d8401388a20462002c0050a92004a00cc10b0029001e30b878c800b068c00c801b0ba2110c2208005003e09fc13380f50a5d0016063801b034614542e881ff000e0bcc221840308021014220840704be00140ed883710c60cbc0118180800b068c00d85150182001c00282f308861004202821b108a0b041878535022e21a200dc0c1000e0d9c01240078182001c17981a3080610042038021042601cc43c886500be006c09280ff040603cc31b401b85e6068c200840700360522039c40308020e0a010c0cd05e6068c20183e507c21004202840706c61d6c42381d510ea2194010812502290086432805f000e100c200812701e205644054019818200640d1840307ca100422080cd00e617441ca80b5034a008443240738032100c20080b5019a006400384030802101c43c8885108e21941a9815b01e603e200cc0cd07ca0f840608360802710044014007818e039400380190025008e1bd80888033100c1f283e108020334060801f06c6006409180b50fed00661f083e506c6100c20080b50346110c2228401080a110441c87f7108e21e443d85050116074c43a80190391007e06080cd000a068c1f283e1088a110410685d1042600341b08127038a14bc29e80da8027001c07281a308861104009801f019a0304018802310fe009620183e507c210042ae401f800e004c07281a3088611040168031003e008e2e888b104bd007e06080cd08060f941f0840106c6007c05a8878803f033417981a30886111420084050882101c10c886505820d6406a803500e6006e101815a8027110c201840508821fd400987f3015a07f2009c2f3043603343fb40078806101422181a30882008c07280070026006c00f810504ce07f42e88445080200940c0807b026500960728443088a1004202840710e621c412083370266178c01287fa820b0d9c1798443080610142208877043606f4437401f86ce100c1f283e1080204140d184430882099c13f401b8026008c0d184430806111420084050882033443c826703fa21d40c083370265004e01181a3088611142008405088206dc0df801b0026033400f80c110ea211c0e7808b03930b0418580d51102202c01d82a708d906fe06682f30886100c202844110fe085443a81bd83fa179c1468332836f0bcc10b836703fe008c221840307ca0f842228407003e20cc0608363108a1fec03d8827069e01bc248401f800a1114202828d01b6092c09340078046068c221840307ca0f8420084050882001c0fe8267003e0d9c082c0c10ab902b613281d703f1008602f8403015d001e01182f30346110c22080ad0042099c0038217003d00862018401080a0604010805f015f06b40da4021905e03a4426401f803603a406688568037033441c4007906a03a442a4005880610142038005003e001c00d81f9020a02bc01081b7015a1fca0dbc40508061104221822705e610040c084510b36079c2c940ad906603a44294021820a10142018441003e0f94010839b015a0bcc0d185550aae153c42f854c820b110422280c7020906ce386870907621c120d7c1571391069620083bd075e22120d1c401032f0adc45941918fb6180c29f818480530da44e14017802e00a20c7c0cd0391005e00b834d069625d20c3c18f030e05820c7c2bf0b961e8a0c3c4590f45060e214820481a722e4069871681530ba40b88195020612ec144405785c202a402b417f885622cc15b84590416017c1fe842e82cf127c27b805302ce191a0bdc37d0515059622a811882c7114c08c414f8c12) (ReplayFast.packedGroup 6 0xb8440188c1016e0adc0068087005e010400581150742029c003402f801a02343ac812d08c202d2006c0b70eb201840a18195001a000c0708085014e010440d80d7017220f4130401b8c12200c2308803116601ac1ed83d90eb2006c03088c1011200bc04c814b096613c4040829c805f1d64401802f015e0c5c40d82110066016a017c8030eb212f41e98449038a00bc018807700b501ae3ac88031166025c40180690112230415b8061011a02040354097825a04ac02082770049006e40188b300c2230404480b7012e05b43048759014e006c1ee86da81270d040588311063e206c25382f5015d01e6190843501aa148c2ec838d012601e2045c9c309a6022a006c1190019022e071807b01f101e605d8078803707b40a583dd096613c400d407d810203f200fc01f117501ce0be881a80bb038c40e405b8112021c05285430109014645980ff00a2022c401405180a20e8400640518afe200a024c05b019e0362017c4570a7a06e2015c0a90352054c03080b3019200ac1758813005e039c14b8285053602a422984e9016a127c237861902ee0774188805101a2206c06c839f01b618d40bd83c2805702cc00a845310260a140d08041053602d4274853b093e113c0bb81dd075a03440394001816601f402e88bb02620a1440180610c1200ac14d818509d213cc050809f0136127c27a846f096a0ab415588490092038c07981af0002146c18e40e788a60232051c48703ae069a04ec909120a03c4486407581ce019610988fc80c30afc304881300c20194021806c803f00ac021801e80cb0aec46040618d7e15fc1718035061e065403a810100a210d4030809d00ca1fe402f80a30782120443341018d7e0b8c01a830f0afe040408f410b919a262c0758950820f02844ef40db81b6035406c40fb843e0bca07cc21d05e503de11082f281eb088c17940f384020bca078c21505e503b610c82f281cf085c17940e584e60bca071c20305e5037e1bb82f280270b4400940d985a6004a06ac2310025034e17b801280b7016c00940cf85be004a064c2d9002502ee1488012814710e405140738c6a206a017c12d025600ba001c00300e502de00184a8816b000c0c84077800601da059c003022502be0018160815b000c09d40ab80060de2054c0030355029e001853e814b000c425409780060f5a048c0030dbd023600187aa8113000c3b940878006180a042c0030c9101f6001864c80d3000c3f8406380061dda02ec0030e19016600187ae8097000c36a404180061c22017c0030d3500ae0018690804b000c368401f8006181a006c00302521cac2544007903600842a04005800618240028125003e003425480a11166001c17981eb011a143c27883bf02a200d4039812900ee00940d9400d8006206c00683bb0fe1003622980031166001c00683af075a1f541be8609000a1fbc00183b10daa04ac15b81130f5e0bcc142850909de13a427984dd08de12d41c3814b015e026427c8776803f000c32486450762193200ac0030911003600183af0c120014092804302a20654063837d0b06111c1d28336800b000c34880890eb1000e33885bb06be114400180ab001a0764002842b08b2200c13b80a90da60eac04c819c800700342ca800303b20014215839f08b2200c00a80f304ee010c16c86d30c76004a00ac42b08b2200c1088604801b116400680a90132076400283ab0da61cd425a8533025e000c385859503b2001440082110c0a15ec2de400d8b2a000c0ec800502fe14b429584ad01be13d422c870b025a1d0440386050132081417987e7002a02c40f282b70b461eb4194800c802b192c0b8842b0fda146c0cf81fb1005003e17081228007000c0da400d80b20bb41908121001a029c0c1835100b9002e17080f2801315d42f5400580be02d2001c00300be06b2001c0030192003c09980090afe0012004c0ad001500160058003001e04cc17380c9033605fc296850b000a00241c7832705e5003e04c800f0192002c08d8099001207c4105817f0a5a142c19c81e905e5003e30480ab035a05fc296850b095a0352005c1ad0b2a05fc296850b0416000c0648801001204dc04c857f0265002614a80038856200c001843901cd000e00182dd086e03241d4813f001600240a384590f51002e004800305ba10dc0ec8141035a05fc29685170a16082c06483a9062a0f2c41d81e50132071c22e80ed032605ac093400988a2000c064800905ba10dc1d480e508ba116c04280ed01f21872004c1ad02fe14b406f82f310a2103c00182dd086e0764285852b041603241d4812d00120c541e5845d08de079414185a701da064c0694009835a05fc29682f301be214400182dd028e03241d4843708561174076819301a60aec3914003800606b40ec8147001e002c064832b03f211cc0a080fa800706b400780030012082c064828f0aa2010423e807d0386057406080c50219003e00981ad02fe14b4285820b065600ac0f283cb0eda003c00681f9056607640a381ad019218340598139013205fc29681710a56012c00a809706220fb406c85f100a6007c05d40158166034428e81170029003e0d6820b02fe14b428583cb01be0bcc0098919028e03241ea817f0a62135410583a905ca03dc007822304d605ca015c1ad02fe14b406f82f3002624640a381d9095a)) (q (ReplayFast.packedGroup 5 0x2c00780e5008a006622987c10f7a1e74010802880270004135801508c200b4013800b08620e04066818f018a072c40a80c3090a062400c8269021e000400a8461005a09ac06680c3102a009c2188381031e031424281cb03120064134800b057206e40078213002200bc04e80cb087612941b288eb00260c143cd40198c1210ec08281f880230044017800100220ae4007801f12020334062801911f1007e03a80ed11f604f447e4011803e0054230802d001e06ec47f894712462334012803b00de00440418497092a11fc2328477008e01342b68455010217fc045802a804f000400a815500be154c00f8031006611844a380cd019600b449188cd0216009a019c031005f0094072802e8063000415c801f00be003c47f803111f603c403240318002007c1968553002a10ec0fe80cd03f2118440a80c3014500be22a802b802a001c21d879100861812012c061002a001c21d8045008617d200fc00b0501006e050863f0cce183a00ac1950396049400d8195038a00c403881b10029007600080ef0865006e1748195038a15cc3218015803a00da009c0070ae20514167400f87f20002006c001045e0e041f681f280170afc0004007829e0002002c2f100b9000e22a86c48003108403388b302da000400584530122200c00188c100da02a44ef8189000a018c081800f016e0284003400580162304229816d032e016414289df000601b4401806100460a6c490807c800322cc15b80010016200c229846113be000c0a0801f00da23040968059030a274405084e9006602da000c00b100622cc002845308c2277c02f804b0006050400f806d118204b40ba80c9056e01640598001050a0bac0c2829b061e026405084ef09d209ac05b84d509ba1df4188807d00c60e9404983d3067a0794055836701f1001600584530006050446088b300da007c3a084b309e20adc28480148007200c2bf8803032a002c00188b300c2084441281cb038a00d41ac881b056e00140cf826b078200e408f81030ad2119c46080ad08a6020402c829f011613bc05784dd07f6091c024803e800700344598051016e200c0ca800b00c2000c0a6803f0962037c04a85031076206a006c107016d002e459801b100601843048759001a015c1d28085001601040098211032a206c06b802504c2067c0e24025832a017c01f401390060e94005804100ae0214304875900c22304043801300be009401984a0804b200c0128085118201a415b802a80270e94005804100ae02141708061017e12ac24f802f011a00cc03c80bb01a6206c20f80128067127c143805302ce01ca017c0610a8d003600d86090eb2) (ReplayFast.packedGroup 4 0x4005843b008a1184007801f07020064014401f88c2002c007802309de007c26a80290f361efc01880e303ca03ea011c00b08760114012829f05360794010828500621e5a00fc00b08760114012800f09de13541cb807b121e03d407b827b03ca0084071800d0f2d004e00082b9004e10ec0058007005e004c21983ed003e00c40f2802b01ca008c022829f09e612d4016833d0132031c0a581cb0312161a016c3a5026900ae00082b9002200bc0078013003e00c409e81e50866102400a8461005a013c013843b0016001c01580450bea1aec3cd87bf0c660a1414f812b01c62184278818511b2242c1a4834701d603a40ab811c80570004017801f0062079421983ed004e0054003843b00aa00ac35a85f30ef21da409583a511d20b52018c00108660fb400e833b018e030a015c00100aa00bc00f843308120fb4013843b001e079409e802b0cb21d9435888d9074a056419e80bd11e500ae01580e30b8100ae40e830511d9007e00084330812118421d800b001e007c015802903ca174c01887830fa2129402e4031804e0054003843b08aa192c36987910c0a0284107402b88c2007c01485d30ade0004219840908760e64284802109d2241c47584f501da00f2014c02700160054003843b008a17d435d87bb0f3608cc319401f8876))) (q (q (ReplayFast.packedGroup 3 0x118415c80270876003c00a80070c12006c008836707021244009829f138600240a2808e802713bc274850309aa13d400982850832038c07c82ab01ca171a009c5f3066217ba008c00100360264005800f002a001c21983ed0022051414f84ef09aa004c07d80f503fe01fc19e801d0e02030c08483bd0182005c48883c70bf9006e000800700860264230800b0876004c00f843307da006c19e801d0e02030c084828d01ba030447b811111e9006e0008007077e13bc281801908c20ae4007801b030e174c19885c8803f001c1df84ef09aa0d9c07a401b89d2009c005800f000e0a140f1845f0035006600980010572) (ReplayFast.packedGroup 2 0x2c38d800100320ae400780150022000c21984090012117c2fe85f3000a1812004c00100320044001843308120ae4013800f000e0b54095845f0da61b1c00286b480070004013800706ce0e04004804305aa0f741ed812b066a000a004c00107020d9c15c843b001e005422f85fd00260022008c0010032)) (q (ReplayFast.packedGroup 1 0x6400181e5000a0204010800908aa001c3ee400988be0062003c001004e00540038381001a00742f2876b0d5a02642d740058876002c38d40038876) (ReplayFast.packedGroup 0 0x30c520002001c0010572)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15407 : (runProg 6 (evenMask 217) (s15407,get4 s15407 0) p15407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h23 h64 h68 h76 h84 h103 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u76 (R u68 Z581 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z587 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z590 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z592 68) 76) 108)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u44 := (R u108 Z2242 108)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s15407 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6168 u74 74),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1767,(R u126 (R u121 Z2992 121) 126),Z5052⟩,⟨⟨(R u71 Z751 71),Z6702,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),Z3422,Z5408⟩,⟨⟨Z1125,(R (R Z7135 u74 74) u92 92),Z1125,Z1125⟩,(R (R Z2453 u103 103) u127 127),Z3756,Z5577⟩,⟨⟨Z1496,(R Z7650 u92 92),Z1496,Z1496⟩,(R u84 Z2707 84),(R Z4468 u127 127),(R Z5773 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6292,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1843 u4 4) u44 44),(R u121 Z3047 121),Z5275⟩,⟨⟨Z882,(R Z6899 u74 74),Z882,Z882⟩,(R Z2187 u74 74),Z3527,Z5434⟩,⟨⟨Z1197,(R Z7245 u75 75),Z1197,Z1197⟩,(R u121 Z2538 121),Z3835,Z5623⟩,⟨⟨Z1554,Z7818,Z1554,Z1554⟩,(R u126 Z2806 126),(R Z4612 u120 120),(R Z5806 u127 127)⟩⟩,⟨⟨⟨(R (R Z436 u74 74) u75 75),(R Z6412 u92 92),(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,Z1928,(R u126 Z3204 126),Z5305⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),Z6968,(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,(R u108 (R Z2289 u100 100) 108),Z3594,Z5495⟩,⟨⟨Z1288,(R Z7359 u92 92),Z1288,Z1288⟩,Z2611,Z4056,(R Z5661 u100 100)⟩,⟨Z1634,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R Z4708 u127 127),(R Z5846 u127 127)⟩⟩,⟨⟨⟨Z649,(R Z6548 u92 92),Z649,Z649⟩,Z1972,(R u64 (R u62 Z3279 62) 64),Z5347⟩,⟨⟨Z1074,(R Z7061 u74 74),Z1074,Z1074⟩,(R u126 Z2388 126),Z3690,(R Z5525 u100 100)⟩,⟨⟨(R (R Z1390 u75 75) u92 92),Z7585,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2661,Z4308,(R (R (R Z5706 u100 100) u120 120) u127 127)⟩,⟨(R u65 Z1701 65),(R u121 Z2949 121),(R Z4997 u100 100),Z5864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6200 u75 75),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1791 u3 3) u39 39),Z3018,(R Z5205 u120 120)⟩,⟨⟨Z811,(R Z6885 u74 74),Z811,Z811⟩,(R u57 Z2095 57),Z3428,Z5413⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),(R Z7155 u74 74),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,(R u108 Z2481 108),Z3775,(R Z5584 u120 120)⟩,⟨⟨(R u126 Z1530 126),(R Z7688 u92 92),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2735,(R Z4508 u100 100),Z5781⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z6348 u80 80),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,Z1888,(R u121 Z3060 121),(R Z5282 u120 120)⟩,⟨⟨(R u84 Z903 84),(R Z6914 u75 75),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2209,Z3545,(R (R Z5453 u100 100) u127 127)⟩,⟨⟨Z1235,(R Z7294 u80 80),Z1235,Z1235⟩,(R u121 Z2547 121),Z3854,(R Z5637 u127 127)⟩,⟨⟨Z1566,Z7848,Z1566,Z1566⟩,(R u126 Z2818 126),(R Z4648 u127 127),(R Z5811 u120 120)⟩⟩,⟨⟨⟨Z509,Z6448,Z509,Z509⟩,(R (R Z1949 u46 46) u54 54),(R u126 Z3208 126),(R Z5310 u120 120)⟩,⟨⟨(R u84 Z1009 84),(R Z6993 u92 92),(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R (R Z2318 u46 46) u61 61),Z3635,Z5501⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R (R Z7451 u80 80) u92 92),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2617,Z4200,(R (R Z5690 u100 100) u120 120)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z2884,(R Z4724 u120 120),(R Z5850 u120 120)⟩⟩,⟨⟨⟨Z653,Z6570,Z653,Z653⟩,Z1976,Z3320,(R Z5379 u120 120)⟩,⟨⟨Z1082,(R (R (R Z7072 u74 74) u80 80) u92 92),Z1082,Z1082⟩,(R u126 Z2394 126),Z3707,(R Z5550 u127 127)⟩,⟨⟨Z1398,(R Z7591 u92 92),Z1398,Z1398⟩,Z2667,Z4340,(R Z5722 u120 120)⟩,⟨Z1724,(R u121 Z2953 121),Z5016,(R Z5868 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6244,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1815 u67 67) u100 100),(R u57 Z3022 57),Z5220⟩,⟨⟨(R u65 Z849 65),(R Z6889 u74 74),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2121 121),Z3446,(R Z5417 u127 127)⟩,⟨⟨(R u23 (R u7 Z1141 7) 23),(R Z7166 u74 74),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,Z2507,Z3783,(R Z5596 u100 100)⟩,⟨⟨(R u126 Z1539 126),(R Z7734 u92 92),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2761,Z4548,(R (R Z5787 u120 120) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z6368,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1905,(R u108 Z3105 108),Z5294⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z6923,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R Z2241 u75 75),Z3568,(R Z5470 u120 120)⟩,⟨⟨(R u57 Z1248 57),Z7320,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2581 u54 54) u58 58),Z3862,Z5645⟩,⟨(R Z1600 u87 87),Z2827,Z4668,(R Z5820 u120 120)⟩⟩,⟨⟨⟨Z599,Z6460,Z599,Z599⟩,Z1957,(R u64 (R u62 Z3265 62) 64),Z5318⟩,⟨⟨Z1023,Z7001,Z1023,Z1023⟩,Z2344,Z3647,(R Z5506 u120 120)⟩,⟨⟨(R (R Z1337 u74 74) u92 92),(R Z7526 u92 92),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,Z2629,Z4224,(R (R Z5695 u100 100) u120 120)⟩,⟨(R u1 Z1666 1),Z2897,Z4932,(R Z5854 u120 120)⟩⟩,⟨⟨⟨(R (R Z699 u74 74) u80 80),Z6606,(R (R Z699 u74 74) u80 80),(R (R Z699 u74 74) u80 80)⟩,Z2044,Z3326,(R Z5389 u127 127)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z7097 u74 74) u92 92),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2407,Z3713,Z5562⟩,⟨⟨(R Z1416 u20 20),(R Z7596 u92 92),(R Z1416 u20 20),(R Z1416 u20 20)⟩,Z2672,(R Z4368 u127 127),Z5741⟩,⟨Z1743,(R u121 Z2957 121),Z5025,(R (R Z5872 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6256 u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1824,(R u57 Z3032 57),(R Z5234 u127 127)⟩,⟨⟨Z864,(R Z6894 u74 74),Z864,Z864⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3472,(R Z5428 u120 120)⟩,⟨⟨(R u23 (R u7 Z1148 7) 23),(R Z7212 u75 75),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,(R u57 Z2521 57),Z3806,Z5615⟩,⟨⟨(R u126 Z1545 126),(R Z7743 u92 92),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2769,Z4584,Z5797⟩⟩,⟨⟨⟨Z387,Z6394,Z387,Z387⟩,(R Z1921 u103 103),(R u126 (R u121 Z3157 121) 126),(R Z5300 u120 120)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z6936 u80 80) u92 92),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u108 (R u76 Z2278 76) 108),Z3582,Z5484⟩,⟨⟨(R u121 Z1276 121),(R Z7333 u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2586 u54 54) u58 58),Z3875,(R Z5650 u120 120)⟩,⟨(R (R Z1605 u87 87) u127 127),Z2836,Z4688,(R Z5837 u127 127)⟩⟩,⟨⟨⟨Z632,Z6492,Z632,Z632⟩,Z1963,(R u64 (R u62 Z3275 62) 64),Z5336⟩,⟨⟨(R u23 Z1038 23),(R (R Z7046 u74 74) u75 75),(R u23 Z1038 23),(R u23 Z1038 23)⟩,(R u126 Z2377 126),Z3663,Z5514⟩,⟨⟨Z1349,Z7550,Z1349,Z1349⟩,Z2646,(R Z4244 u120 120),(R Z5700 u100 100)⟩,⟨(R u65 Z1694 65),(R u57 Z2945 57),(R Z4979 u100 100),(R Z5859 u127 127)⟩⟩,⟨⟨⟨(R Z703 u74 74),Z6646,(R Z703 u74 74),(R Z703 u74 74)⟩,(R (R Z2054 u8 8) u39 39),Z3375,Z5401⟩,⟨⟨Z1114,(R (R Z7118 u74 74) u92 92),Z1114,Z1114⟩,(R (R Z2448 u103 103) u127 127),Z3735,(R Z5569 u120 120)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),Z7626,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2680,Z4416,(R Z5758 u120 120)⟩,⟨(R (R Z1762 u66 66) u100 100),(R u121 Z2961 121),Z5042,Z6100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6172 u75 75),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1773,(R u126 (R u121 Z2996 121) 126),(R Z5054 u120 120)⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z6708,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,Z2083,Z3424,(R Z5409 u120 120)⟩,⟨⟨Z1126,(R Z7145 u74 74),Z1126,Z1126⟩,Z2454,Z3757,(R Z5581 u120 120)⟩,⟨⟨Z1497,Z7659,Z1497,Z1497⟩,(R (R Z2713 u100 100) u120 120),(R Z4488 u100 100),(R Z5776 u120 120)⟩⟩,⟨⟨⟨Z247,(R Z6294 u80 80),Z247,Z247⟩,(R (R Z1844 u4 4) u44 44),(R u121 Z3048 121),Z5278⟩,⟨⟨Z884,(R Z6900 u74 74),Z884,Z884⟩,Z2189,Z3530,Z5436⟩,⟨⟨(R (R Z1208 u8 8) u20 20),(R (R Z7252 u75 75) u92 92),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,(R u121 Z2541 121),Z3837,Z5634⟩,⟨⟨Z1557,Z7825,Z1557,Z1557⟩,(R u126 Z2807 126),Z4624,(R Z5808 u120 120)⟩⟩,⟨⟨⟨Z459,Z6416,Z459,Z459⟩,Z1931,(R u126 Z3205 126),(R Z5307 u120 120)⟩,⟨⟨(R u84 Z1003 84),(R Z6972 u92 92),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2295,Z3595,(R Z5496 u120 120)⟩,⟨⟨Z1290,(R Z7360 u92 92),Z1290,Z1290⟩,Z2612,Z4096,(R (R Z5669 u100 100) u120 120)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R Z4712 u120 120),(R Z5847 u120 120)⟩⟩,⟨⟨⟨Z650,(R Z6550 u92 92),Z650,Z650⟩,Z1973,(R u64 (R u62 Z3280 62) 64),(R Z5356 u100 100)⟩,⟨⟨(R Z1075 u87 87),(R Z7067 u74 74),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u126 Z2390 126),Z3691,(R (R Z5531 u100 100) u127 127)⟩,⟨⟨(R (R Z1391 u75 75) u92 92),(R Z7588 u92 92),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,Z2663,(R Z4312 u127 127),(R (R Z5707 u100 100) u127 127)⟩,⟨(R u65 Z1703 65),(R u121 Z2950 121),Z5010,(R Z5865 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6226 u75 75),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1805,(R u57 Z3019 57),Z5216⟩,⟨⟨(R u1 Z814 1),(R (R Z6886 u74 74) u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2115 121),Z3430,(R Z5414 u127 127)⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),(R Z7156 u74 74),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,(R u108 Z2485 108),Z3776,(R (R Z5585 u120 120) u127 127)⟩,⟨⟨(R u126 Z1533 126),(R Z7692 u92 92),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2740 u54 54) u61 61),Z4528,(R Z5783 u120 120)⟩⟩,⟨⟨⟨Z293,Z6350,Z293,Z293⟩,(R (R Z1893 u5 5) u39 39),Z3071,Z5283⟩,⟨⟨(R u84 Z905 84),Z6918,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z2210 u44 44),Z3563,(R Z5461 u120 120)⟩,⟨⟨(R u57 Z1239 57),(R (R Z7297 u80 80) u92 92),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2560,Z3858,Z5639⟩,⟨Z1580,(R Z2821 u120 120),Z4652,(R Z5814 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z6452,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,(R (R Z1950 u46 46) u54 54),(R u126 Z3209 126),(R (R Z5311 u120 120) u127 127)⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),(R Z6995 u92 92),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,(R (R Z2320 u46 46) u61 61),Z3642,(R Z5503 u120 120)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z7491 u92 92),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2619,Z4204,(R (R Z5692 u100 100) u127 127)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R u64 Z2887 64),(R (R Z4728 u120 120) u127 127),(R (R Z5851 u120 120) u127 127)⟩⟩,⟨⟨⟨Z654,Z6596,Z654,Z654⟩,Z2030,Z3321,Z5380⟩,⟨⟨Z1088,(R (R Z7074 u74 74) u80 80),Z1088,Z1088⟩,Z2401,Z3708,Z5552⟩,⟨⟨Z1401,(R Z7592 u92 92),Z1401,Z1401⟩,Z2668,Z4344,(R Z5724 u127 127)⟩,⟨Z1726,(R u121 Z2954 121),(R Z5018 u120 120),(R Z5869 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6246,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R u57 Z3029 57),(R Z5221 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z6890 u74 74),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2126 121),Z3469,(R Z5419 u100 100)⟩,⟨⟨(R u23 (R u7 Z1143 7) 23),(R Z7176 u75 75),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,(R u57 Z2509 57),Z3784,(R (R Z5597 u100 100) u127 127)⟩,⟨⟨(R u126 Z1541 126),(R Z7738 u92 92),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2764,(R Z4552 u127 127),(R Z5788 u127 127)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z6370,(R Z297 u72 72),(R Z297 u72 72)⟩,Z1914,(R (R Z3119 u92 92) u128 128),(R Z5295 u120 120)⟩,⟨⟨(R u84 Z945 84),Z6925,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u108 (R u76 Z2272 76) 108),Z3569,Z5471⟩,⟨⟨(R u121 Z1265 121),(R Z7322 u92 92),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2582 u54 54) u58 58),Z3864,(R Z5647 u120 120)⟩,⟨(R (R Z1601 u87 87) u127 127),(R u23 Z2829 23),(R Z4672 u127 127),(R Z5822 u127 127)⟩⟩,⟨⟨⟨Z609,Z6462,Z609,Z609⟩,Z1959,(R u64 (R u62 Z3266 62) 64),Z5322⟩,⟨⟨(R u23 Z1025 23),Z7017,(R u23 Z1025 23),(R u23 Z1025 23)⟩,Z2345,Z3653,(R (R Z5507 u120 120) u127 127)⟩,⟨⟨(R (R Z1340 u74 74) u92 92),(R Z7528 u92 92),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,Z2632,Z4228,(R Z5696 u100 100)⟩,⟨(R u1 Z1672 1),(R u57 Z2939 57),Z4947,Z5855⟩⟩,⟨⟨⟨(R (R Z700 u74 74) u80 80),Z6610,(R (R Z700 u74 74) u80 80),(R (R Z700 u74 74) u80 80)⟩,Z2047,Z3337,Z5398⟩,⟨⟨Z1103,(R Z7100 u74 74),Z1103,Z1103⟩,Z2413,Z3715,Z5566⟩,⟨⟨(R (R Z1419 u12 12) u20 20),Z7602,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,Z2674,Z4372,(R Z5750 u120 120)⟩,⟨Z1755,(R u121 Z2958 121),(R Z5026 u120 120),Z6070⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6260,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1830,(R u57 Z3033 57),(R Z5244 u120 120)⟩,⟨⟨Z869,(R Z6895 u74 74),Z869,Z869⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3475,Z5429⟩,⟨⟨(R u23 (R u7 Z1149 7) 23),(R (R Z7217 u75 75) u92 92),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,(R u57 Z2525 57),Z3823,(R Z5616 u127 127)⟩,⟨⟨(R u126 Z1546 126),(R Z7752 u92 92),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2770,(R Z4588 u127 127),(R Z5799 u120 120)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6400,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1923 u103 103),(R u126 Z3197 126),(R Z5302 u127 127)⟩,⟨⟨(R u84 Z997 84),(R Z6939 u80 80),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u108 (R u76 Z2281 76) 108),Z3589,(R Z5491 u120 120)⟩,⟨⟨(R u121 Z1277 121),Z7334,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2607,Z3880,(R (R Z5651 u120 120) u127 127)⟩,⟨Z1606,(R u23 Z2840 23),(R Z4692 u127 127),(R Z5840 u120 120)⟩⟩,⟨⟨⟨Z635,Z6500,Z635,Z635⟩,Z1966,(R u64 (R u62 Z3276 62) 64),(R Z5337 u120 120)⟩,⟨⟨(R Z1070 u87 87),(R Z7054 u74 74),(R Z1070 u87 87),(R Z1070 u87 87)⟩,(R u126 Z2380 126),Z3666,Z5517⟩,⟨⟨Z1358,(R Z7568 u92 92),Z1358,Z1358⟩,Z2657,Z4248,(R (R Z5702 u100 100) u120 120)⟩,⟨(R u65 Z1695 65),(R u57 Z2946 57),(R Z4988 u120 120),(R Z5860 u120 120)⟩⟩,⟨⟨⟨(R (R Z704 u74 74) u80 80),Z6666,(R (R Z704 u74 74) u80 80),(R (R Z704 u74 74) u80 80)⟩,(R (R (R Z2077 u100 100) u103 103) u120 120),Z3376,(R Z5402 u127 127)⟩,⟨⟨Z1118,(R (R Z7129 u74 74) u92 92),Z1118,Z1118⟩,(R Z2449 u103 103),Z3737,Z5570⟩,⟨⟨(R (R Z1471 u30 30) u61 61),(R Z7633 u92 92),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2683,Z4456,Z5759⟩,⟨(R Z1763 u66 66),(R u121 Z2962 121),(R Z5044 u120 120),(R Z6138 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z6178 u75 75),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1787 u3 3) u39 39),(R u126 (R u121 Z2997 121) 126),(R (R Z5055 u120 120) u127 127)⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z6710,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,(R u57 Z2086 57),Z3425,Z5410⟩,⟨⟨Z1127,(R Z7149 u74 74),Z1127,Z1127⟩,Z2463,Z3763,Z5582⟩,⟨⟨Z1498,Z7662,Z1498,Z1498⟩,Z2719,(R Z4492 u100 100),Z5777⟩⟩,⟨⟨⟨Z267,(R Z6316 u80 80),Z267,Z267⟩,Z1871,(R u121 Z3058 121),Z5279⟩,⟨⟨(R u84 Z891 84),(R Z6901 u75 75),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2204,Z3531,Z5438⟩,⟨⟨(R u84 Z1219 84),(R Z7262 u75 75),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2542 121),Z3839,(R Z5635 u120 120)⟩,⟨⟨(R u23 Z1558 23),Z7826,(R u23 Z1558 23),(R u23 Z1558 23)⟩,(R u126 Z2815 126),(R Z4640 u120 120),Z5809⟩⟩,⟨⟨⟨(R Z461 u12 12),Z6418,(R Z461 u12 12),(R Z461 u12 12)⟩,Z1937,(R u126 Z3206 126),Z5308⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),Z6973,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,Z2310,Z3613,(R Z5498 u127 127)⟩,⟨⟨Z1302,(R (R Z7413 u80 80) u92 92),Z1302,Z1302⟩,Z2613,Z4116,(R Z5670 u100 100)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z2877 u87 87) u103 103) u127 127),Z4716,Z5848⟩⟩,⟨⟨⟨Z651,(R Z6562 u92 92),Z651,Z651⟩,Z1974,Z3318,(R Z5370 u120 120)⟩,⟨⟨Z1076,(R (R Z7068 u74 74) u80 80),Z1076,Z1076⟩,(R u126 Z2391 126),Z3692,Z5535⟩,⟨⟨(R (R Z1392 u75 75) u92 92),(R Z7589 u92 92),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,Z2664,Z4316,(R Z5714 u120 120)⟩,⟨Z1712,(R u121 Z2951 121),(R Z5011 u127 127),(R Z5866 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6232 u75 75),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R u57 Z3020 57),Z5218⟩,⟨⟨(R u1 Z817 1),(R Z6887 u74 74),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2117 121),Z3441,(R Z5415 u120 120)⟩,⟨⟨(R u23 (R u7 Z1137 7) 23),(R Z7164 u74 74),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,(R u108 Z2491 108),Z3780,(R Z5586 u127 127)⟩,⟨⟨(R u126 Z1535 126),(R Z7694 u92 92),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2741 u54 54) u61 61),Z4532,Z5784⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z6358,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,(R (R Z1894 u5 5) u39 39),(R u64 Z3089 64),Z5288⟩,⟨⟨Z908,Z6919,Z908,Z908⟩,(R Z2212 u44 44),Z3564,(R Z5463 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R Z7300 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2563,Z3859,(R Z5640 u120 120)⟩,⟨Z1582,Z2825,Z4660,(R (R Z5815 u120 120) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z6454 u92 92),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,Z1951,(R (R u126 Z3210 126) u128 128),(R Z5312 u127 127)⟩,⟨⟨(R u84 (R u68 Z1015 68) 84),(R Z6996 u92 92),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,Z2336,Z3644,Z5504⟩,⟨⟨(R (R Z1314 u30 30) u58 58),Z7498,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2620,Z4216,(R Z5693 u100 100)⟩,⟨Z1659,Z2888,(R Z4732 u127 127),(R Z5852 u127 127)⟩⟩,⟨⟨⟨Z657,Z6600,Z657,Z657⟩,Z2041,Z3323,(R Z5381 u127 127)⟩,⟨⟨(R Z1097 u30 30),(R (R Z7075 u74 74) u80 80),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2402,Z3710,(R Z5556 u120 120)⟩,⟨⟨Z1407,(R Z7594 u92 92),Z1407,Z1407⟩,Z2669,(R Z4360 u120 120),(R Z5735 u120 120)⟩,⟨Z1729,(R u121 Z2955 121),(R Z5020 u127 127),(R (R Z5870 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6248,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1819,(R u57 Z3030 57),Z5227⟩,⟨⟨(R u65 Z856 65),(R (R Z6891 u74 74) u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2128 121),Z3470,Z5424⟩,⟨⟨(R u23 (R u7 Z1145 7) 23),(R Z7185 u75 75),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,(R u57 Z2512 57),Z3786,(R Z5605 u120 120)⟩,⟨⟨(R u126 Z1542 126),(R Z7739 u92 92),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2766,Z4564,Z5794⟩⟩,⟨⟨⟨(R u71 Z324 71),Z6374,(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1919 u103 103),(R u126 (R u121 Z3155 121) 126),(R Z5297 u127 127)⟩,⟨⟨(R u84 Z947 84),(R Z6932 u80 80),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u108 Z2274 108),Z3570,(R Z5478 u120 120)⟩,⟨⟨(R u121 Z1268 121),Z7329,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2584 u58 58),Z3866,Z5648⟩,⟨(R (R Z1603 u87 87) u127 127),Z2830,Z4676,(R Z5835 u120 120)⟩⟩,⟨⟨⟨(R (R Z620 u5 5) u15 15),Z6466,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,Z1960,(R u64 (R u62 Z3267 62) 64),Z5323⟩,⟨⟨(R u23 Z1027 23),Z7020,(R u23 Z1027 23),(R u23 Z1027 23)⟩,Z2346,Z3656,(R Z5508 u127 127)⟩,⟨⟨Z1341,Z7539,Z1341,Z1341⟩,Z2634,Z4232,(R (R Z5697 u100 100) u127 127)⟩,⟨(R u65 Z1689 65),(R u57 Z2940 57),Z4957,(R Z5857 u120 120)⟩⟩,⟨⟨⟨(R (R Z701 u74 74) u80 80),Z6622,(R (R Z701 u74 74) u80 80),(R (R Z701 u74 74) u80 80)⟩,(R (R Z2052 u8 8) u39 39),Z3372,Z5399⟩,⟨⟨Z1105,(R Z7102 u74 74),Z1105,Z1105⟩,(R (R Z2423 u15 15) u39 39),Z3716,Z5567⟩,⟨⟨Z1447,Z7613,Z1447,Z1447⟩,Z2677,Z4396,(R (R Z5751 u120 120) u127 127)⟩,⟨(R (R Z1760 u66 66) u100 100),(R u121 Z2959 121),(R Z5039 u120 120),Z6082⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6284,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1839 u44 44),(R u57 Z3034 57),(R Z5246 u127 127)⟩,⟨⟨Z873,(R Z6896 u74 74),Z873,Z873⟩,(R (R Z2161 u46 46) u58 58),Z3503,(R Z5431 u100 100)⟩,⟨⟨(R u23 Z1151 23),(R Z7235 u75 75),(R u23 Z1151 23),(R u23 Z1151 23)⟩,Z2530,Z3830,Z5618⟩,⟨⟨Z1547,(R Z7754 u92 92),Z1547,Z1547⟩,Z2771,Z4596,(R Z5801 u127 127)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z6408,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1924,(R u126 Z3198 126),Z5303⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z6951,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,(R u108 (R u76 Z2284 76) 108),Z3591,Z5492⟩,⟨⟨(R u121 Z1279 121),Z7341,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2608,Z3881,(R Z5652 u127 127)⟩,⟨Z1614,(R (R (R Z2873 u87 87) u120 120) u127 127),(R Z4700 u120 120),(R Z5842 u127 127)⟩⟩,⟨⟨⟨Z646,Z6532,Z646,Z646⟩,Z1968,(R u64 (R u62 Z3277 62) 64),Z5342⟩,⟨⟨(R Z1072 u87 87),(R Z7055 u74 74),(R Z1072 u87 87),(R Z1072 u87 87)⟩,(R u126 Z2382 126),Z3675,(R Z5518 u120 120)⟩,⟨⟨(R (R Z1388 u75 75) u92 92),Z7575,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,Z2658,(R Z4252 u127 127),(R Z5703 u100 100)⟩,⟨(R u65 Z1698 65),(R u57 Z2947 57),Z4989,(R (R Z5861 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u71 Z745 71),Z6672,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3413,(R Z5405 u120 120)⟩,⟨⟨Z1123,(R (R Z7130 u74 74) u92 92),Z1123,Z1123⟩,(R (R Z2451 u103 103) u127 127),Z3738,(R Z5571 u127 127)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),Z7634,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u84 Z2696 84),(R Z4460 u120 120),Z5766⟩,⟨(R (R Z1764 u66 66) u100 100),(R u121 Z2963 121),(R Z5048 u120 120),(R Z6162 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z6188 u75 75),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1788 u3 3) u39 39),(R u126 (R u121 Z2998 121) 126),(R Z5056 u127 127)⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R (R Z6884 u74 74) u75 75),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,(R u57 Z2089 57),Z3427,(R Z5412 u120 120)⟩,⟨⟨Z1128,(R Z7150 u74 74),Z1128,Z1128⟩,(R u64 Z2474 64),Z3773,(R Z5583 u127 127)⟩,⟨⟨Z1499,Z7671,Z1499,Z1499⟩,Z2731,(R (R Z4504 u100 100) u120 120),(R Z5780 u120 120)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z6318 u80 80),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,Z1879,(R u121 Z3059 121),Z5281⟩,⟨⟨(R u84 Z894 84),(R Z6905 u75 75),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2207,Z3542,Z5439⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R Z7293 u80 80),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,(R u121 Z2544 121),Z3840,Z5636⟩,⟨⟨Z1560,Z7841,Z1560,Z1560⟩,(R u126 Z2816 126),Z4644,(R Z5810 u127 127)⟩⟩,⟨⟨⟨(R Z462 u12 12),Z6442,(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R Z1945 u46 46) u54 54),(R u126 Z3207 126),(R Z5309 u127 127)⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),Z6974,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,(R (R Z2316 u46 46) u61 61),Z3620,(R Z5500 u120 120)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R (R Z7448 u80 80) u92 92),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2614,(R Z4120 u127 127),(R Z5688 u100 100)⟩,⟨(R (R Z1656 u80 80) u128 128),(R u64 Z2883 64),(R Z4720 u127 127),(R Z5849 u127 127)⟩⟩,⟨⟨⟨Z652,(R Z6568 u92 92),Z652,Z652⟩,Z1975,Z3319,Z5371⟩,⟨⟨Z1079,(R (R Z7069 u74 74) u80 80),Z1079,Z1079⟩,(R u126 Z2393 126),Z3696,Z5547⟩,⟨⟨Z1395,(R Z7590 u92 92),Z1395,Z1395⟩,Z2666,Z4320,Z5715⟩,⟨Z1723,(R u121 Z2952 121),Z5012,(R (R Z5867 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6240,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R u57 Z3021 57),(R Z5219 u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z6888 u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2119 121),Z3443,(R (R Z5416 u120 120) u127 127)⟩,⟨⟨(R u23 (R u7 Z1139 7) 23),(R Z7165 u74 74),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,(R (R Z2504 u80 80) u128 128),Z3782,(R (R Z5595 u100 100) u120 120)⟩,⟨⟨(R u126 Z1536 126),(R Z7695 u92 92),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2744 u54 54) u61 61),(R Z4544 u120 120),(R Z5786 u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R Z6362 u92 92),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,(R (R Z1897 u5 5) u39 39),(R (R Z3095 u44 44) u58 58),Z5293⟩,⟨⟨(R Z915 u66 66),(R Z6922 u92 92),(R Z915 u66 66),(R Z915 u66 66)⟩,(R u108 Z2220 108),Z3566,Z5469⟩,⟨⟨(R u57 Z1244 57),Z7318,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2576,Z3861,Z5641⟩,⟨Z1585,Z2826,(R Z4664 u120 120),(R Z5816 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z6456 u92 92),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,Z1954,(R Z3237 u61 61),Z5317⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z6998 u92 92),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,Z2342,Z3645,(R Z5505 u127 127)⟩,⟨⟨(R Z1336 u92 92),Z7503,(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2623,Z4220,(R Z5694 u100 100)⟩,⟨(R u1 Z1663 1),(R u64 Z2896 64),Z4928,Z5853⟩⟩,⟨⟨⟨Z663,Z6602,Z663,Z663⟩,Z2042,Z3325,Z5388⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z7081 u74 74) u80 80),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2404,Z3712,Z5559⟩,⟨⟨(R (R Z1415 u12 12) u20 20),(R Z7595 u92 92),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,Z2671,Z4364,(R Z5737 u127 127)⟩,⟨Z1734,(R u121 Z2956 121),Z5023,(R Z5871 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6252,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1821,(R u57 Z3031 57),Z5231⟩,⟨⟨Z859,(R Z6892 u74 74),Z859,Z859⟩,Z2136,Z3471,Z5427⟩,⟨⟨(R u23 (R u7 Z1146 7) 23),(R Z7207 u75 75),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,(R u57 Z2518 57),Z3803,(R Z5614 u120 120)⟩,⟨⟨(R u126 Z1544 126),(R Z7742 u92 92),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2767,(R Z4580 u120 120),Z5796⟩⟩,⟨⟨⟨(R (R (R (R u71 (R Z333 u67 67) 71) u72 72) u87 87) u103 103),Z6382,(R (R (R (R u71 (R Z333 u67 67) 71) u72 72) u87 87) u103 103),(R (R (R (R u71 (R Z333 u67 67) 71) u72 72) u87 87) u103 103)⟩,(R Z1920 u103 103),(R u126 (R u121 Z3156 121) 126),Z5298⟩,⟨⟨(R u84 Z952 84),(R Z6933 u80 80),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u108 (R u76 Z2275 76) 108),Z3581,Z5479⟩,⟨⟨(R u121 Z1274 121),Z7332,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2585 u54 54) u58 58),Z3868,(R Z5649 u127 127)⟩,⟨(R (R Z1604 u87 87) u127 127),(R u23 Z2832 23),(R Z4684 u120 120),(R (R Z5836 u120 120) u127 127)⟩⟩,⟨⟨⟨(R (R Z621 u5 5) u15 15),Z6486,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,Z1962,(R u64 (R u62 Z3268 62) 64),Z5333⟩,⟨⟨Z1032,(R (R Z7045 u74 74) u75 75),Z1032,Z1032⟩,Z2347,Z3661,(R Z5509 u100 100)⟩,⟨⟨Z1347,Z7543,Z1347,Z1347⟩,Z2645,Z4240,(R (R Z5699 u100 100) u120 120)⟩,⟨(R u65 Z1692 65),(R u57 Z2941 57),(R Z4963 u120 120),Z5858⟩⟩,⟨⟨⟨(R Z702 u80 80),Z6634,(R Z702 u80 80),(R Z702 u80 80)⟩,(R (R Z2053 u8 8) u39 39),Z3373,(R Z5400 u120 120)⟩,⟨⟨Z1108,(R Z7113 u74 74),Z1108,Z1108⟩,Z2428,Z3733,Z5568⟩,⟨⟨(R (R Z1469 u30 30) u61 61),Z7625,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2678,(R Z4412 u120 120),(R Z5752 u127 127)⟩,⟨(R (R Z1761 u66 66) u100 100),(R u121 Z2960 121),(R Z5041 u127 127),Z6094⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6288,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1840 u4 4) u44 44),(R u121 Z3046 121),(R Z5256 u100 100)⟩,⟨⟨Z881,(R Z6898 u74 74),Z881,Z881⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3505,Z5433⟩,⟨⟨Z1182,(R (R Z7238 u75 75) u92 92),Z1182,Z1182⟩,(R u121 Z2535 121),Z3833,(R Z5622 u120 120)⟩,⟨⟨Z1553,Z7798,Z1553,Z1553⟩,(R u126 Z2803 126),Z4600,(R Z5804 u120 120)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6410 u92 92),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1925,(R u126 Z3199 126),(R Z5304 u120 120)⟩,⟨⟨(R u84 Z1000 84),(R Z6961 u92 92),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u108 (R u76 Z2287 76) 108),Z3593,(R Z5493 u127 127)⟩,⟨⟨Z1282,Z7342,Z1282,Z1282⟩,Z2610,Z3883,(R (R Z5660 u100 100) u120 120)⟩,⟨Z1623,(R (R (R Z2874 u87 87) u103 103) u120 120),Z4704,(R Z5844 u120 120)⟩⟩,⟨⟨⟨Z647,(R Z6536 u92 92),Z647,Z647⟩,Z1971,(R u64 (R u62 Z3278 62) 64),Z5343⟩,⟨⟨(R Z1073 u87 87),(R (R Z7058 u74 74) u92 92),(R Z1073 u87 87),(R Z1073 u87 87)⟩,(R u126 Z2384 126),Z3689,(R Z5520 u127 127)⟩,⟨⟨(R Z1389 u92 92),(R Z7578 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2660,Z4260,(R (R Z5705 u100 100) u120 120)⟩,⟨(R u65 Z1700 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4992 u100 100),(R Z5862 u127 127)⟩⟩,⟨⟨⟨(R u71 Z746 71),Z6682,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),Z3415,(R Z5407 u127 127)⟩,⟨⟨Z1124,(R (R Z7132 u74 74) u92 92),Z1124,Z1124⟩,(R (R Z2452 u103 103) u127 127),Z3739,Z5573⟩,⟨⟨Z1495,(R Z7649 u92 92),Z1495,Z1495⟩,(R u84 Z2701 84),Z4464,(R Z5771 u120 120)⟩,⟨Z1765,(R u121 Z2964 121),(R Z5050 u127 127),(R Z6164 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15407 ok15407)
