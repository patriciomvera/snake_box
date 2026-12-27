import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s19892 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 91268592222216) (lf 155653) (lf 155653)) (node (lf 137451705688242) (lf 8191246156226359771144) (lf 137451705688242) (lf 137451705688242)) (lf 137454793089250) (lf 15302311990)) (node (node (lf 1253401) (lf 138004682096666) (lf 1253401) (lf 1253401)) (node (lf 57730333745223) (lf 7010483405318030360596) (lf 57730333745223) (lf 57730333745223)) (lf 140754200477912) (lf 139653681234026)) (node (node (lf 123708011454621) (lf 138001460576318) (lf 123708011454621) (lf 123708011454621)) (node (lf 123159329734856) (lf 1071946878649974820) (lf 123159329734856) (lf 123159329734856)) (lf 3326235) (lf 136353133527116)) (node (node (lf 4228243495) (lf 882780298318921736) (lf 4228243495) (lf 4228243495)) (node (lf 15101305037) (lf 972885278631592004) (lf 15101305037) (lf 15101305037)) (lf 3219847) (lf 136354744238144))) (node (node (node (lf 9739988966106397196292) (lf 16844537868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 140200686117047) (lf 81370839941132) (lf 140200686117047) (lf 140200686117047)) (lf 69826572574823) (lf 1053944574500093959)) (node (node (lf 119307280507017) (lf 1130500274499485732) (lf 119307280507017) (lf 119307280507017)) (node (lf 114912455614601) (lf 855785094336987158) (lf 114912455614601) (lf 114912455614601)) (lf 2089087) (lf 8855473066865280729112)) (node (node (lf 125356406571173) (lf 138002668585034) (lf 125356406571173) (lf 125356406571173)) (node (lf 14967054535) (lf 891803990651093030) (lf 14967054535) (lf 14967054535)) (lf 3178801) (lf 8043645207327418089526)) (node (node (lf 12282405043) (lf 7010501413119470108680) (lf 12282405043) (lf 12282405043)) (lf 139653010940122) (lf 16644243480) (lf 1117015866581188684))) (node (node (node (lf 647199) (lf 137998641610772) (lf 647199) (lf 647199)) (node (lf 869299194036617376) (lf 855774093314916364) (lf 869299194036617376) (lf 869299194036617376)) (lf 62129856913457) (lf 14228717640)) (node (node (lf 10404224882845128286226) (lf 138000520839210) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 44535388921925) (lf 104457765732378) (lf 44535388921925) (lf 44535388921925)) (lf 17248952513) (lf 1117002669220233244)) (node (node (lf 12416589961) (lf 747672307484426248) (lf 12416589961) (lf 12416589961)) (node (lf 14564368585) (lf 1071961172301299754) (lf 14564368585) (lf 14564368585)) (lf 3162439) (lf 8043645209526441345082)) (node (node (lf 101717107859607) (lf 855758700152176648) (lf 101717107859607) (lf 101717107859607)) (lf 15504023779) (lf 12081004588) (lf 9371999951612480929882))) (node (node (node (lf 99516339658901) (lf 1130534358420930582) (lf 99516339658901) (lf 99516339658901)) (node (lf 125358554316997) (lf 5903633724897170210836) (lf 125358554316997) (lf 125358554316997)) (lf 2056403) (lf 15302656096)) (node (node (lf 4228128799) (lf 138000521052208) (lf 4228128799) (lf 4228128799)) (node (lf 7449731143) (lf 792721500313878560) (lf 7449731143) (lf 7449731143)) (lf 3244301) (lf 8043699245025388494892)) (node (node (lf 26941055131685) (lf 675614713715015688) (lf 26941055131685) (lf 26941055131685)) (node (lf 136904298930329) (lf 7305793463174249873470) (lf 136904298930329) (lf 136904298930329)) (lf 3211615) (lf 136354744188986)) (node (node (lf 12416639129) (lf 7231979435594699227144) (lf 12416639129) (lf 12416639129)) (lf 131407143297191) (lf 13423247432) (lf 1117024664687607914)))) (node (node (node (node (lf 286739) (lf 138001058430984) (lf 286739) (lf 286739)) (node (lf 35738356244535) (lf 999873890375778312) (lf 35738356244535) (lf 35738356244535)) (lf 15906726093) (lf 139650191573046)) (node (node (lf 48930482233367) (lf 138001058627616) (lf 48930482233367) (lf 48930482233367)) (node (lf 57729796874309) (lf 7969714097152671875092) (lf 57729796874309) (lf 57729796874309)) (lf 140754200232120) (lf 1026906487148216344)) (node (node (lf 123158188531868) (lf 1130525565012131902) (lf 123158188531868) (lf 123158188531868)) (node (lf 1745107) (lf 101166210170918) (lf 1745107) (lf 1745107)) (lf 3277089) (lf 136355146793066)) (node (node (lf 35737416622125) (lf 999873890375385096) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738461) (lf 972886378143219782) (lf 14832738461) (lf 14832738461)) (lf 3408255) (lf 8855491103254022799424))) (node (node (node (lf 13423018121) (lf 16844668940) (lf 13423018121) (lf 13423018121)) (node (lf 139650863194298) (lf 12348243980) (lf 139650863194298) (lf 139650863194298)) (lf 132507192090855) (lf 139650460008506)) (node (node (lf 119307817394325) (lf 137999849701414) (lf 119307817394325) (lf 119307817394325)) (node (lf 119311039013001) (lf 8191210135125922136086) (lf 119311039013001) (lf 119311039013001)) (lf 140203773386943) (lf 7084369465202851627036)) (node (node (lf 88859811120685952352403462) (lf 138004682096714) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16577667223) (lf 8781587019075087368230) (lf 16577667223) (lf 16577667223)) (lf 3359035) (lf 1117002670965063734)) (node (node (lf 101716973740181) (lf 747672307753074696) (lf 101716973740181) (lf 101716973740181)) (lf 53332689952801) (lf 100066027552796) (lf 16644866260))) (node (node (node (lf 2214731789) (lf 1130491477466808342) (lf 2214731789) (lf 2214731789)) (node (lf 1153027619828400288) (lf 12348375052) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 132507191877809) (lf 15302492236)) (node (node (lf 1286173) (lf 138001863180330) (lf 1286173) (lf 1286173)) (node (lf 120960239378628) (lf 104465953177626) (lf 120960239378628) (lf 120960239378628)) (lf 3219847) (lf 136354743943196)) (node (node (lf 101166882275464) (lf 891787497707765768) (lf 101166882275464) (lf 101166882275464)) (node (lf 16711950553) (lf 130849266286634) (lf 16711950553) (lf 16711950553)) (lf 3293511) (lf 8043681238323460374586)) (node (node (lf 7010591510958326464662) (lf 936823494652805128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 125909316706469) (lf 105564659515436) (lf 1144050659827368032))) (node (node (node (lf 98966516727957) (lf 344090) (lf 98966516727957) (lf 98966516727957)) (node (lf 12027736546106405347334) (lf 720657306387431444) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1728691) (lf 16644833376)) (node (node (lf 4228112407) (lf 138000521297968) (lf 4228112407) (lf 4228112407)) (node (lf 53331750395977) (lf 999900283084193824) (lf 53331750395977) (lf 53331750395977)) (lf 3260687) (lf 1053967668673855532)) (node (node (lf 1351106279510458404) (lf 7231799291609604079624) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232909840411) (lf 891817186803892286) (lf 52232909840411) (lf 52232909840411)) (lf 3342687) (lf 9371981919621785370682)) (node (node (lf 16711622837) (lf 7969849198544423469064) (lf 16711622837) (lf 16711622837)) (lf 1108012517094375590) (lf 15033860192) (lf 16845684774)))) (node (node (node (node (lf 872488965) (lf 137997836697608) (lf 872488965) (lf 872488965)) (node (lf 69823350956087) (lf 675621309442588684) (lf 69823350956087) (lf 69823350956087)) (lf 16175177901) (lf 918836583665713159)) (node (node (lf 48930482233353) (lf 137999447310368) (lf 48930482233353) (lf 48930482233353)) (node (lf 57729259970569) (lf 720658405899059222) (lf 57729259970569) (lf 57729259970569)) (lf 2056379) (lf 7084387477402337886232)) (node (node (lf 2885984291) (lf 138001863229508) (lf 2885984291) (lf 2885984291)) (node (lf 119311307415701) (lf 1071947978161602598) (lf 119311307415701) (lf 119311307415701)) (lf 3227943) (lf 7527109351664846848054)) (node (node (lf 11215908654132681342992) (lf 7231844327605877866504) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825364451407) (lf 972891875701358672) (lf 69825364451407) (lf 69825364451407)) (lf 12080840728) (lf 136353670561864))) (node (node (node (lf 42333143932933) (lf 138001460477964) (lf 42333143932933) (lf 42333143932933)) (node (lf 35738356162593) (lf 118753161592844) (lf 35738356162593) (lf 35738356162593)) (lf 1144046262788374758) (lf 15302393920)) (node (node (lf 119309428007049) (lf 1130512369261789222) (lf 119309428007049) (lf 119309428007049)) (node (lf 58829979623499) (lf 855771894291628058) (lf 58829979623499) (lf 58829979623499)) (lf 17249067257) (lf 7527109337371195686940)) (node (node (lf 12416508069) (lf 1130534362850115672) (lf 12416508069) (lf 12416508069)) (node (lf 999917878626533526) (lf 891809487940616234) (lf 999917878626533526) (lf 999917878626533526)) (lf 3277119) (lf 9371927874227233570870)) (node (node (lf 99517749035156) (lf 7231871349203642138632) (lf 99517749035156) (lf 99517749035156)) (lf 123710025113761) (lf 119857237147676) (lf 8634085152666482901082))) (node (node (node (lf 3288473609) (lf 138001058545686) (lf 3288473609) (lf 3288473609)) (node (lf 117111747322053) (lf 130849266024460) (lf 117111747322053) (lf 117111747322053)) (lf 9445818464107209818288) (lf 123159932829786)) (node (node (lf 18143888187405) (lf 138003205521450) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436465227) (lf 999903577189629978) (lf 5436465227) (lf 5436465227)) (lf 3449251) (lf 7084387488397454164012)) (node (node (lf 58827831877675) (lf 666607513386516488) (lf 58827831877675) (lf 58827831877675)) (node (lf 16711884953) (lf 7305766433879904206896) (lf 16711884953) (lf 16711884953)) (lf 3244363) (lf 125358554169402)) (node (node (lf 9076653869361651826838) (lf 7305703361494888349704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 129757741613220) (lf 123156845821996) (lf 136355549839472))) (node (node (node (lf 1237015) (lf 12751192090) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 855765297221812244) (lf 1646665) (lf 1646665)) (lf 2040055) (lf 17047519358)) (node (node (lf 35736342732825) (lf 16845832266) (lf 35736342732825) (lf 35736342732825)) (node (lf 101553310987325458780586000) (lf 7305793446681575456800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227927) (lf 9371981911925203976236)) (node (node (lf 15839109284) (lf 7969669054559328321544) (lf 15839109284) (lf 15839109284)) (node (lf 137453853442267) (lf 8781650082664010203198) (lf 137453853442267) (lf 137453853442267)) (lf 3391851) (lf 9372026955618059157562)) (node (node (lf 136902151184537) (lf 7305793433487435923464) (lf 136902151184537) (lf 136902151184537)) (lf 197919610052710) (lf 16107602032) (lf 16845946950)))) (node (node (node (node (lf 188423) (lf 137997836943368) (lf 188423) (lf 188423)) (node (lf 69823216705567) (lf 855765297221763084) (lf 69823216705567) (lf 69823216705567)) (lf 8855504637150434525356) (lf 119859250413626)) (node (node (lf 119307280507029) (lf 10738270240) (lf 119307280507029) (lf 119307280507029)) (node (lf 57730333745161) (lf 7969714098252183502870) (lf 57730333745161) (lf 57730333745161)) (lf 2105581) (lf 1117002668951797784)) (node (node (lf 12148121765) (lf 1130522267014070342) (lf 12148121765) (lf 12148121765)) (node (lf 972894631594852500) (lf 855785095410728998) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195179) (lf 8633913996089433210934)) (node (node (lf 16174686381) (lf 8191075019440519381000) (lf 16174686381) (lf 16174686381)) (lf 15101321435) (lf 109961363914776) (lf 1117019164847685704))) (node (node (node (lf 9887797121270329483268) (lf 138003205521420) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 106115691389105) (lf 882793492458504204) (lf 106115691389105) (lf 106115691389105)) (lf 139654084813030) (lf 131954281152576)) (node (node (lf 32437673631771) (lf 1130525563401519142) (lf 32437673631771) (lf 32437673631771)) (node (lf 12175328513094859710530) (lf 972865486348091418) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 17249018097) (lf 8043645193033766928412)) (node (node (lf 12416508041) (lf 675614712372756488) (lf 12416508041) (lf 12416508041)) (node (lf 1108007568218308758) (lf 891817184522125354) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3440961) (lf 9371999931821271629878)) (node (node (lf 170428463505446) (lf 8191102041038283653128) (lf 170428463505446) (lf 170428463505446)) (lf 9445746397716005191840) (lf 128653330300956) (lf 8855473103149164445786))) (node (node (node (lf 5436219409) (lf 1130517865746268182) (lf 5436219409) (lf 5436219409)) (node (lf 1026937276964864197) (lf 104460584468492) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 2023651) (lf 128657491050586)) (node (node (lf 14765260957) (lf 138004682096682) (lf 14765260957) (lf 14765260957)) (node (lf 5302214727) (lf 130849266286618) (lf 5302214727) (lf 5302214727)) (lf 3211529) (lf 8486340038001930223660)) (node (node (lf 10994736874783114616866) (lf 7305577260705321746440) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 136903762026697) (lf 8781541988576371720240) (lf 136903762026697) (lf 136903762026697)) (lf 3178833) (lf 8486484160886587736122)) (node (node (lf 101717107974297) (lf 891813890416492552) (lf 101717107974297) (lf 101717107974297)) (lf 57731273252903) (lf 131952938975276) (lf 1117021365884239974))) (node (node (node (lf 10256524826167014998022) (lf 138002668584986) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 40136939708425) (lf 972858889278275604) (lf 40136939708425) (lf 40136939708425)) (lf 17114783927) (lf 139653412798566)) (node (node (lf 87045020344130017658339344) (lf 16845832296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 132505178579145) (lf 7010510435711887654948) (lf 132505178579145) (lf 132505178579145)) (lf 3195163) (lf 9372026947921477763116)) (node (node (lf 7449485359) (lf 747672307484540936) (lf 7449485359) (lf 7449485359)) (node (lf 14832853205) (lf 891820485338775620) (lf 14832853205) (lf 14832853205)) (lf 3482023) (lf 1144030866470584384)) (node (node (lf 34638576050203) (lf 882780300735184904) (lf 34638576050203) (lf 34638576050203)) (lf 199018987479082) (lf 105565330604086) (lf 1130485978969063432))))) (node (node (node (node (node (lf 286725) (lf 1130494775062216712) (lf 286725) (lf 286725)) (node (lf 16778772667) (lf 891787499989942280) (lf 16778772667) (lf 16778772667)) (lf 137454927306978) (lf 126456051843126)) (node (node (lf 18143619768341) (lf 1130494776672829472) (lf 18143619768341) (lf 18143619768341)) (node (lf 48933166964745) (lf 7231844334202947633172) (lf 48933166964745) (lf 48933166964745)) (lf 140754200477880) (lf 16644964464)) (node (node (lf 123708011454617) (lf 1130517868430622782) (lf 123708011454617) (lf 123708011454617)) (node (lf 131955422757064) (lf 7010555471708161441828) (lf 131955422757064) (lf 131955422757064)) (lf 3375389) (lf 136354073051226)) (node (node (lf 7449468967) (lf 891787497707880456) (lf 7449468967) (lf 7449468967)) (node (lf 15101304989) (lf 1071965570347909190) (lf 15101304989) (lf 15101304989)) (lf 3416479) (lf 1144039662563606592))) (node (node (node (lf 79791760533807327459983364) (lf 137999446966284) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 140200551866551) (lf 82465117093900) (lf 140200551866551) (lf 140200551866551)) (lf 69826438324327) (lf 128655343566906)) (node (node (lf 119309428007063) (lf 138001058660388) (lf 119309428007063) (lf 119309428007063)) (node (lf 119311039013061) (lf 972878684648833046) (lf 119311039013061) (lf 119311039013061)) (lf 69826438225983) (lf 1144050654995529752)) (node (node (lf 10846928735012479320070) (lf 138003205521482) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14967054487) (lf 7674737338654227218470) (lf 14967054487) (lf 14967054487)) (lf 3211569) (lf 1026926280371077174)) (node (node (lf 12550840499) (lf 7305649318299359805448) (lf 12550840499) (lf 12550840499)) (lf 1843297) (lf 139648178307096) (lf 136354744336460))) (node (node (node (lf 647215) (lf 1130491477332590612) (lf 647215) (lf 647215)) (node (lf 1153027620231119024) (lf 855775192826560524) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 62129856716849) (lf 16644636744)) (node (node (lf 10404368998033204142098) (lf 16845832234) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 44535388921869) (lf 130849266024474) (lf 44535388921869) (lf 44535388921869)) (lf 17248821441) (lf 136353670201372)) (node (node (lf 101166882275492) (lf 74769609359368) (lf 101166882275492) (lf 101166882275492)) (node (lf 16711885013) (lf 108856617779242) (lf 16711885013) (lf 16711885013)) (lf 3211591) (lf 1026926280639512634)) (node (node (lf 105015642841255) (lf 882780298319052808) (lf 105015642841255) (lf 105015642841255)) (lf 15772459235) (lf 100067101294636) (lf 9372026973210245202010))) (node (node (node (lf 117108525703317) (lf 137999446966298) (lf 117108525703317) (lf 117108525703317)) (node (lf 1630279) (lf 675621310784782356) (lf 1630279) (lf 1630279)) (lf 2056371) (lf 126458870415456)) (node (node (lf 2080595991) (lf 1130517867491098672) (lf 2080595991) (lf 2080595991)) (node (lf 7449862223) (lf 8781442900588476366880) (lf 7449862223) (lf 7449862223)) (lf 3162383) (lf 125358554054700)) (node (node (lf 26941055131661) (lf 6493929528659879837704) (lf 26941055131661) (lf 26941055131661)) (node (lf 136903761928345) (lf 7969876249829001691198) (lf 136903761928345) (lf 136903761928345)) (lf 3244383) (lf 1144039662160953402)) (node (node (lf 16711622839) (lf 7305766411889671651336) (lf 16711622839) (lf 16711622839)) (lf 1108016365720846534) (lf 13691682892) (lf 1144050660498456682)))) (node (node (node (node (lf 548883) (lf 1130507969201946632) (lf 548883) (lf 548883)) (node (lf 35738356244527) (lf 7969930263337716285448) (lf 35738356244527) (lf 35738356244527)) (lf 15906726061) (lf 864793387331960839)) (node (node (lf 48929945346057) (lf 104464342564896) (lf 48929945346057) (lf 48929945346057)) (node (lf 44535120437257) (lf 1071938082556952596) (lf 44535120437257) (lf 44535120437257)) (lf 2089211) (lf 6863008534118911098904)) (node (node (lf 123158188531864) (lf 138001460822078) (lf 123158188531864) (lf 123158188531864)) (node (lf 14698586323) (lf 855775192826593318) (lf 14698586323) (lf 14698586323)) (lf 3195173) (lf 1144042960293183594)) (node (node (lf 35737416605713) (lf 6125039683181291503624) (lf 35737416605713) (lf 35737416605713)) (node (lf 1826911) (lf 8781650087062056714310) (lf 1826911) (lf 1826911)) (lf 3539327) (lf 9371999937318829768768))) (node (node (node (lf 24740957921293) (lf 138000520839180) (lf 24740957921293) (lf 24740957921293)) (node (lf 139650863194294) (lf 104457765601292) (lf 139650863194294) (lf 139650863194294)) (lf 140203907735787) (lf 109964048269376)) (node (node (lf 119307280490633) (lf 1130500274633703462) (lf 119307280490633) (lf 119307280490633)) (node (lf 936859236700815496) (lf 747685501624123418) (lf 936859236700815496) (lf 936859236700815496)) (lf 9445881521099734106334) (lf 7527091322972686172188)) (node (node (lf 15503646887) (lf 1130525566220091472) (lf 15503646887) (lf 15503646887)) (node (lf 14967005335) (lf 8781650069469870669862) (lf 14967005335) (lf 14967005335)) (lf 3391803) (lf 8043699250522946633782)) (node (node (lf 101716973625493) (lf 6494001586253917896712) (lf 101716973625493) (lf 101716973625493)) (lf 1585320401054597152) (lf 102265050841116) (lf 1080990368634110054))) (node (node (node (lf 3288473613) (lf 1130494776001740822) (lf 3288473613) (lf 3288473613)) (node (lf 4765294659) (lf 104457765732364) (lf 4765294659) (lf 4765294659)) (lf 1153054011731837136) (lf 126457528238156)) (node (node (lf 18143888236565) (lf 138001997414442) (lf 18143888236565) (lf 18143888236565)) (node (lf 129756332400836) (lf 891817184522125338) (lf 129756332400836) (lf 129756332400836)) (lf 3252619) (lf 8634112140179386712092)) (node (node (lf 101166882259080) (lf 74771756843016) (lf 101166882259080) (lf 101166882259080)) (node (lf 15101272217) (lf 1071971067906097194) (lf 15101272217) (lf 15101272217)) (lf 3342663) (lf 8486403096093294919738)) (node (node (lf 9076653869361651925158) (lf 999873890375516168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 129757741859012) (lf 109962706092076) (lf 136354878750822))) (node (node (node (lf 116558702772373) (lf 16844668954) (lf 116558702772373) (lf 116558702772373)) (node (lf 12027736546106338197510) (lf 747678904554307604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1126035161941164210) (lf 15436906598)) (node (node (lf 6375596055) (lf 1130534360165761072) (lf 6375596055) (lf 6375596055)) (node (lf 62127843418185) (lf 7305766425083811184672) (lf 62127843418185) (lf 62127843418185)) (lf 3293455) (lf 136354744074284)) (node (node (lf 11812577444) (lf 7305586267904576503816) (lf 11812577444) (lf 11812577444)) (node (lf 190221820584010) (lf 104460584566846) (lf 190221820584010) (lf 190221820584010)) (lf 3490145) (lf 8855491099955487916090)) (node (node (lf 136901614280857) (lf 8191210127429340741640) (lf 136901614280857) (lf 136901614280857)) (lf 1108016365720617126) (lf 1867956) (lf 2056234)))) (node (node (node (node (lf 4630585349) (lf 1130517864806744072) (lf 4630585349) (lf 4630585349)) (node (lf 69823350956063) (lf 81365605449740) (lf 69823350956063) (lf 69823350956063)) (lf 15906676941) (lf 112162668904506)) (node (node (lf 88520954929301) (lf 118757993938976) (lf 88520954929301) (lf 88520954929301)) (node (lf 57730333810761) (lf 855766396733440022) (lf 57730333810761) (lf 57730333810761)) (lf 2105595) (lf 9371783742546483036184)) (node (node (lf 2886000675) (lf 138001863475268) (lf 2886000675) (lf 2886000675)) (node (lf 121510330671253) (lf 828759099599880230) (lf 121510330671253) (lf 121510330671253)) (lf 3260711) (lf 954865387798216758)) (node (node (lf 11216124826914795126800) (lf 7305631303900850290696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 12913153249393756454942) (lf 100065759117336) (lf 8634058121173113978952))) (node (node (node (lf 42334217805837) (lf 138001997414412) (lf 42334217805837) (lf 42334217805837)) (node (lf 175926223028272) (lf 130849265893388) (lf 175926223028272) (lf 175926223028272)) (lf 1144046262788374758) (lf 126456722931776)) (node (node (lf 6789122479188201341064) (lf 137999849963558) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 58829979639883) (lf 882793492458504218) (lf 58829979639883) (lf 58829979639883)) (lf 17249067249) (lf 8043618171436002656284)) (node (node (lf 11208532105) (lf 1130534363252768862) (lf 11208532105) (lf 11208532105)) (node (lf 1108007568621060246) (lf 1071953475719790634) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3350935) (lf 1053967669344944182)) (node (node (lf 101167217803412) (lf 7305658325498614562824) (lf 101167217803412) (lf 101167217803412)) (lf 123709622460577) (lf 123155772080156) (lf 9371954915616207143002))) (node (node (node (lf 5435957257) (lf 1130507970141470742) (lf 5435957257) (lf 5435957257)) (node (lf 125907840344261) (lf 855780690384781324) (lf 125907840344261) (lf 125907840344261)) (lf 1153054011731607728) (lf 15302606938)) (node (node (lf 1279039888305635348) (lf 138003608223786) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5436465223) (lf 1071961172301299738) (lf 5436465223) (lf 5436465223)) (lf 3514795) (lf 7379535393577343860780)) (node (node (lf 58827831894059) (lf 5903624711100845686792) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709622493385) (lf 855780691190202416) (lf 123709622493385) (lf 123709622493385)) (lf 3260747) (lf 136353670447162)) (node (node (lf 9076653868811560468630) (lf 792708306174345224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892455) (lf 15302230060) (lf 1144046262049292400))) (node (node (node (lf 30238247673875) (lf 138001460477978) (lf 30238247673875) (lf 30238247673875)) (node (lf 44535120453701) (lf 882786895388688404) (lf 44535120453701) (lf 44535120453701)) (lf 16712130743) (lf 128658296356966)) (node (node (lf 53328528777241) (lf 13960151120) (lf 53328528777241) (lf 53328528777241)) (node (lf 101553901283135817486237712) (lf 7674728328156437577760) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3277079) (lf 8855491092258906521644)) (node (node (lf 3288719403) (lf 8191029983444245594120) (lf 3288719403) (lf 3288719403)) (node (lf 137453719216338) (lf 1071961172301643838) (lf 137453719216338) (lf 137453719216338)) (lf 3457387) (lf 1144050657277231162)) (node (node (lf 16711622809) (lf 882780298721918984) (lf 16711622809) (lf 16711622809)) (lf 1925227) (lf 2031796) (lf 2056266)))) (node (node (node (node (lf 319495) (lf 1130534357481406472) (lf 319495) (lf 319495)) (node (lf 96114251527134608856825886) (lf 891794094777597964) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1957999) (lf 123157785346106)) (node (node (lf 88520954929289) (lf 137999447556128) (lf 88520954929289) (lf 88520954929289)) (node (lf 114912455614661) (lf 7010510428015306260502) (lf 114912455614661) (lf 114912455614661)) (lf 2105565) (lf 136353670168600)) (node (node (lf 15369347237) (lf 1130525565549002822) (lf 15369347237) (lf 15369347237)) (node (lf 990909030104334484) (lf 7305766428382346068006) (lf 990909030104334484) (lf 990909030104334484)) (lf 3260715) (lf 1116994974383554614)) (node (node (lf 132504104607917) (lf 6125057697579801018376) (lf 132504104607917) (lf 132504104607917)) (lf 140202833862875) (lf 119856968712216) (lf 1117024662405906504))) (node (node (node (lf 9887797121271134814221) (lf 138003608223756) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 106115691389089) (lf 891800691847462924) (lf 106115691389089) (lf 106115691389089)) (lf 139654017663206) (lf 16644571200)) (node (node (lf 50029859676187) (lf 137999850209318) (lf 50029859676187) (lf 50029859676187)) (node (lf 12175328519692063703115) (lf 855775192826560538) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 17249018081) (lf 1026926278626246684)) (node (node (lf 12416589989) (lf 74768535617544) (lf 12416589989) (lf 12416589989)) (node (lf 1777753) (lf 104458571202602) (lf 1777753) (lf 1777753)) (lf 3506497) (lf 1144050657008795702)) (node (node (lf 170428463505430) (lf 8781397851398063046664) (lf 170428463505430) (lf 170428463505430)) (lf 9445746397716005126304) (lf 131951865233436) (lf 9371981937213971415130))) (node (node (node (lf 1812111379) (lf 1130522263792844822) (lf 1812111379) (lf 1812111379)) (node (lf 116561924391109) (lf 1071965570347876364) (lf 116561924391109) (lf 116561924391109)) (lf 2023635) (lf 131956025983066)) (node (node (lf 14765236372) (lf 138001058758704) (lf 14765236372) (lf 14765236372)) (node (lf 6375989323) (lf 1071978764487606298) (lf 6375989323) (lf 6375989323)) (lf 3293449) (lf 8633913990591875072044)) (node (node (lf 10994736881380318609451) (lf 8191020976244990836744) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 119311307448473) (lf 8781650074967428808752) (lf 119311307448473) (lf 119311307448473)) (lf 3244369) (lf 8634058113476532584506)) (node (node (lf 136901614297269) (lf 101164197167112) (lf 136901614297269) (lf 136901614297269)) (lf 61029808136231) (lf 16644407340) (lf 1117024664419172454))) (node (node (node (lf 10256632915856606773254) (lf 138003205521434) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 48933703852103) (lf 6125039689778361270292) (lf 48933703852103) (lf 48933703852103)) (lf 2023655) (lf 1080992560946429959)) (node (node (lf 87046200935750735069642768) (lf 138004682702958) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 132506252353741) (lf 101166075953188) (lf 132506252353741) (lf 132506252353741)) (lf 3244315) (lf 1144050656337707052)) (node (node (lf 3154468903) (lf 74769609474056) (lf 3154468903) (lf 3154468903)) (node (lf 14832853197) (lf 936856480001900612) (lf 14832853197) (lf 14832853197)) (lf 3252619) (lf 9371927879724791709760)) (node (node (lf 172627486793770) (lf 891787497976676360) (lf 172627486793770) (lf 172627486793770)) (lf 131407546245347) (lf 112162400469046) (lf 137997836304392))))) (node (node (node (node (node (lf 548869) (lf 137997836435464) (lf 548869) (lf 548869)) (node (lf 16778748082) (lf 8781541966586139164680) (lf 16778748082) (lf 16778748082)) (lf 16175177963) (lf 128655075131446)) (node (node (lf 13745439023113) (lf 137999447048224) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259986953) (lf 7305631310497920057364) (lf 57729259986953) (lf 57729259986953)) (lf 1153058410315055288) (lf 139654083887216)) (node (node (lf 105563922071704) (lf 118760007204926) (lf 105563922071704) (lf 105563922071704)) (node (lf 131956429430988) (lf 7674701308757696561188) (lf 131956429430988) (lf 131956429430988)) (lf 3178785) (lf 136354475704416)) (node (node (lf 7449600047) (lf 74771756957704) (lf 7449600047) (lf 7449600047)) (node (lf 14832804045) (lf 936857581124190278) (lf 14832804045) (lf 14832804045)) (lf 3359103) (lf 8634112159970596012096))) (node (node (node (lf 9740205138888510980100) (lf 137999715434508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105565935583414) (lf 91262015455244) (lf 105565935583414) (lf 105565935583414)) (lf 69826438324303) (lf 131953878499386)) (node (node (lf 88520954912905) (lf 1130507971080994852) (lf 88520954912905) (lf 88520954912905)) (node (lf 114912455598217) (lf 999900282413105174) (lf 114912455598217) (lf 114912455598217)) (lf 210015244632126) (lf 6862963500321660567580)) (node (node (lf 10847144907794593103878) (lf 138003608223818) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16577667271) (lf 8781541983078813581350) (lf 16577667271) (lf 16577667271)) (lf 3359031) (lf 8633941017687197483062)) (node (node (lf 12550856883) (lf 738665110645800968) (lf 12550856883) (lf 12550856883)) (lf 53332690018385) (lf 94568469331996) (lf 136354475966560))) (node (node (node (lf 9961593105864873607174) (lf 104463537258516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1153027620231119008) (lf 891803990382395404) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 62129454063665) (lf 119860458373196)) (node (node (lf 10404369013426501156891) (lf 12751192106) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 42336231399437) (lf 855780690384781338) (lf 42336231399437) (lf 42336231399437)) (lf 3187075) (lf 8486484144393913319452)) (node (node (lf 96768164659336) (lf 792708304429219848) (lf 96768164659336) (lf 96768164659336)) (node (lf 14564368537) (lf 936857579513495594) (lf 14564368537) (lf 14564368537)) (lf 3227975) (lf 8633941019886220738618)) (node (node (lf 105015642841239) (lf 891787497708011528) (lf 105015642841239) (lf 105015642841239)) (lf 15772475619) (lf 837764092583575559) (lf 136354744500320))) (node (node (node (lf 117110136316053) (lf 137999715434522) (lf 117110136316053) (lf 117110136316053)) (node (lf 12027628456416746422278) (lf 828744804740546580) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1859795) (lf 128657893703776)) (node (node (lf 4228112411) (lf 1130522265537675312) (lf 4228112411) (lf 4228112411)) (node (lf 1712209) (lf 855785095008075808) (lf 1712209) (lf 1712209)) (lf 3211535) (lf 136353670332460)) (node (node (lf 24741897609229) (lf 828744803935240200) (lf 24741897609229) (lf 24741897609229)) (node (lf 9150593986187708924056) (lf 882809987549134910) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3277151) (lf 8634112156672061128762)) (node (node (lf 12953526453) (lf 855758700957646856) (lf 12953526453) (lf 12953526453)) (lf 1108016365720846502) (lf 1736884) (lf 1144050660901109872)))) (node (node (node (node (lf 548899) (lf 108860778528776) (lf 548899) (lf 548899)) (node (lf 35738356244511) (lf 936823496263729160) (lf 35738356244511) (lf 35738356244511)) (lf 16175177957) (lf 105565599039546)) (node (node (lf 18143619751945) (lf 1130507970812559392) (lf 18143619751945) (lf 18143619751945)) (node (lf 57730333745221) (lf 855785094202769428) (lf 57730333745221) (lf 57730333745221)) (lf 2056427) (lf 7084369463003828371480)) (node (node (lf 1008911880453062808) (lf 130854635290686) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1794259) (lf 891803990382428198) (lf 1794259) (lf 1794259)) (lf 3162407) (lf 136355549446256)) (node (node (lf 62126769446957) (lf 6493974564656153624584) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825498701915) (lf 972891874627551306) (lf 69825498701915) (lf 69825498701915)) (lf 2031623) (lf 9372026958916594040896))) (node (node (node (lf 42333143965709) (lf 16845832204) (lf 42333143965709) (lf 42333143965709)) (node (lf 139650796044470) (lf 107756703137804) (lf 139650796044470) (lf 139650796044470)) (lf 140203907735783) (lf 119859653066816)) (node (node (lf 101715631349897) (lf 138001058676774) (lf 101715631349897) (lf 101715631349897)) (node (lf 972891882211819656) (lf 87963749056538) (lf 972891882211819656) (lf 972891882211819656)) (lf 9445881521099734106302) (lf 9371765730346996776988)) (node (node (lf 15436529831) (lf 138002668781648) (lf 15436529831) (lf 15436529831)) (node (lf 14966907031) (lf 101166881308714) (lf 14966907031) (lf 14966907031)) (lf 3440955) (lf 1144030865799495734)) (node (node (lf 101167217918116) (lf 828753600028393480) (lf 101167217918116) (lf 101167217918116)) (lf 123710025179345) (lf 105563585773596) (lf 136355147055210))) (node (node (node (lf 5435957261) (lf 137998775959574) (lf 5435957261) (lf 5435957261)) (node (lf 5033730115) (lf 108856349114380) (lf 5033730115) (lf 5033730115)) (lf 1153054011731837104) (lf 16644669516)) (node (node (lf 18143888236557) (lf 16844931114) (lf 18143888236557) (lf 18143888236557)) (node (lf 129757137731789) (lf 104458571202586) (lf 129757137731789) (lf 129757137731789)) (lf 3318163) (lf 8855473069064303984668)) (node (node (lf 32438747504683) (lf 936823494652559368) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711885001) (lf 130849266532394) (lf 16711885001) (lf 16711885001)) (lf 3162443) (lf 8043699252721969889338)) (node (node (lf 9076653869361651925142) (lf 1071931485487185928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 129757741858980) (lf 112161729380396) (lf 136355147186282))) (node (node (node (lf 116560313385109) (lf 138000520839194) (lf 116560313385109) (lf 116560313385109)) (node (lf 15503794375) (lf 81366679240724) (lf 15503794375) (lf 15503794375)) (lf 17114800375) (lf 15705342058)) (node (node (lf 6375858207) (lf 138001461477438) (lf 6375858207) (lf 6375858207)) (node (lf 62128917192781) (lf 8191210140623480274976) (lf 62128917192781) (lf 62128917192781)) (lf 3326223) (lf 8634112148975479734316)) (node (node (lf 129754184655012) (lf 675614715862499336) (lf 129754184655012) (lf 129754184655012)) (node (lf 122610379350227) (lf 1071961172301398078) (lf 122610379350227) (lf 122610379350227)) (lf 3228009) (lf 1117021362931449914)) (node (node (lf 12953526425) (lf 855758702970912776) (lf 12953526425) (lf 12953526425)) (lf 9076870067985174806694) (lf 15436513382) (lf 16845766704)))) (node (node (node (node (lf 2483134469) (lf 1130522262853320712) (lf 2483134469) (lf 2483134469)) (node (lf 69823216705591) (lf 720657306387382284) (lf 69823216705591) (lf 69823216705591)) (lf 15906676909) (lf 14228602938)) (node (node (lf 84122774184073) (lf 1130522264463933472) (lf 84122774184073) (lf 84122774184073)) (node (lf 48933703852041) (lf 999881586956779542) (lf 48933703852041) (lf 48933703852041)) (lf 2056429) (lf 1026926278357811224)) (node (node (lf 1351717) (lf 138001997447238) (lf 1351717) (lf 1351717)) (node (lf 990910679573217476) (lf 7305703377987562766374) (lf 990910679573217476) (lf 990910679573217476)) (lf 3309863) (lf 8043618185729653817398)) (node (node (lf 11216124835161333678096) (lf 7674566185375712411656) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 105785658228184424664121374) (lf 102264782405656) (lf 9371927884122838220872))) (node (node (node (lf 9887652997286160605188) (lf 16844931084) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 175926223028256) (lf 87963749056524) (lf 175926223028256) (lf 175926223028256)) (lf 131957436268774) (lf 128655746220096)) (node (node (lf 7969822186296669536392) (lf 1130517866820010022) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 58829979607107) (lf 891800691847462938) (lf 58829979607107) (lf 58829979607107)) (lf 17249067233) (lf 8633913981795782049820)) (node (node (lf 12416589991) (lf 138004682096744) (lf 12416589991) (lf 12416589991)) (node (lf 1108004269683425430) (lf 108863999754282) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3375425) (lf 136354744156214)) (node (node (lf 1499191) (lf 747672309900558344) (lf 1499191) (lf 1499191)) (lf 9445746397716005191888) (lf 15302098972) (lf 136354744451162))) (node (node (node (lf 3288604689) (lf 1130512368188047382) (lf 3288604689) (lf 3288604689)) (node (lf 125908377215173) (lf 104465953177612) (lf 125908377215173) (lf 125908377215173)) (lf 1153054011597390000) (lf 126458467762266)) (node (node (lf 10738704532) (lf 16845176874) (lf 10738704532) (lf 10738704532)) (node (lf 6376005711) (lf 1071965570347876378) (lf 6376005711) (lf 6376005711)) (lf 3383707) (lf 7527109346167288709164)) (node (node (lf 58827831861283) (lf 6124985639985762959368) (lf 58827831861283) (lf 58827831861283)) (node (lf 136904298930389) (lf 8191210149419573297200) (lf 136904298930389) (lf 136904298930389)) (lf 3293515) (lf 1144030866067931194)) (node (node (lf 106115288719541) (lf 7674638242969750470664) (lf 106115288719541) (lf 106115288719541)) (lf 61029942616135) (lf 126455380754476) (lf 139654621593726))) (node (node (node (lf 30238650343447) (lf 138001997414426) (lf 30238650343447) (lf 30238650343447)) (node (lf 48933166964805) (lf 891794094777647124) (lf 48933166964805) (lf 48933166964805)) (lf 17114783975) (lf 131956831289446)) (node (node (lf 53330676293661) (lf 138002669437008) (lf 53330676293661) (lf 53330676293661)) (node (lf 101553901350691461298454544) (lf 7674737335355692335136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293463) (lf 1117021361991925804)) (node (node (lf 3288719399) (lf 8781325793804024987656) (lf 3288719399) (lf 3288719399)) (node (lf 137453853434066) (lf 7674737355146901635140) (lf 137453853434066) (lf 137453853434066)) (lf 3244399) (lf 1117002671636152384)) (node (node (lf 9150449853405433594008) (lf 7674728314962298044424) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 61030076604459) (lf 17047126142) (lf 16846143582)))) (node (node (node (node (lf 581639) (lf 137998641561612) (lf 581639) (lf 581639)) (node (lf 106115691405495) (lf 81368826675212) (lf 106115691405495) (lf 106115691405495)) (lf 62129856929895) (lf 15302344762)) (node (node (lf 101715631349911) (lf 1130534359092019232) (lf 101715631349911) (lf 101715631349911)) (node (lf 119310502125765) (lf 828759098526138390) (lf 119310502125765) (lf 119310502125765)) (lf 1941725) (lf 1026943870544117784)) (node (node (lf 15369412773) (lf 138001997692998) (lf 15369412773) (lf 15369412773)) (node (lf 14967054547) (lf 855775193632063526) (lf 14967054547) (lf 14967054547)) (lf 3309867) (lf 9371783759039157452854)) (node (node (lf 16174817457) (lf 738665108498317320) (lf 16174817457) (lf 16174817457)) (lf 17114603743) (lf 123155503644696) (lf 1144050658216755272))) (node (node (node (lf 139271) (lf 16845176844) (lf 139271) (lf 139271)) (node (lf 106115691323553) (lf 87965896540172) (lf 106115691323553) (lf 106115691323553)) (lf 1974385) (lf 139650862661696)) (node (node (lf 50031738724379) (lf 1130534359494672422) (lf 50031738724379) (lf 50031738724379)) (node (lf 12175328519692063694914) (lf 891803990382395418) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 17249018049) (lf 8633941003393546321948)) (node (node (lf 11879620745) (lf 720650709317550088) (lf 11879620745) (lf 11879620745)) (node (lf 53332287234073) (lf 936853181466918954) (lf 53332287234073) (lf 53332287234073)) (lf 3522881) (lf 7527136375461634375738)) (node (node (lf 105015777091751) (lf 792708304429465608) (lf 105015777091751) (lf 105015777091751)) (lf 9445746397715736690848) (lf 16644276252) (lf 8855491117547673960538))) (node (node (node (lf 1812127763) (lf 1130525562327777302) (lf 1812127763) (lf 1812127763)) (node (lf 125358017413317) (lf 114354578604044) (lf 125358017413317) (lf 125358017413317)) (lf 2023603) (lf 16644784218)) (node (node (lf 2214846491) (lf 1130507971886301232) (lf 2214846491) (lf 2214846491)) (node (lf 7449731147) (lf 792721498568998944) (lf 7449731147) (lf 7449731147)) (lf 3178765) (lf 9371783753541599313964)) (node (node (lf 10994736881380318601250) (lf 675614712641273864) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 136903762026649) (lf 891817192172601406) (lf 136903762026649) (lf 136903762026649)) (lf 3342673) (lf 8855419042361449857082)) (node (node (lf 12953526455) (lf 972878683709308936) (lf 12953526455) (lf 12953526455)) (lf 131407143526599) (lf 139649520484396) (lf 9372026979807314968678))) (node (node (node (lf 12282175639) (lf 138003608223770) (lf 12282175639) (lf 12282175639)) (node (lf 57729796874311) (lf 720657307058569236) (lf 57729796874311) (lf 57729796874311)) (lf 16577781943) (lf 131957099724906)) (node (node (lf 87046201075363972919820304) (lf 1130511271360757822) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 132506252353737) (lf 855774093314965540) (lf 132506252353737) (lf 132506252353737)) (lf 3277083) (lf 1053947878001426496)) (node (node (lf 4228243499) (lf 792708304429334536) (lf 4228243499) (lf 4228243499)) (node (lf 14832853149) (lf 7969930296323065118788) (lf 14832853149) (lf 14832853149)) (lf 3449251) (lf 1026943873228472384)) (node (node (lf 172627486793754) (lf 7674737322161552801800) (lf 172627486793754) (lf 172627486793754)) (lf 1126030764565946594) (lf 14228570166) (lf 1130491476527284232))))) (node (node (node (node (node (lf 548871) (lf 1130500272620437512) (lf 548871) (lf 548871)) (node (lf 1564735) (lf 936823494653067272) (lf 1564735) (lf 1564735)) (lf 15906726117) (lf 16644489270)) (node (node (lf 18143619768329) (lf 1130500274231050272) (lf 18143619768329) (lf 18143619768329)) (node (lf 48933703852101) (lf 720657309206052884) (lf 48933703852101) (lf 48933703852101)) (lf 136905708208312) (lf 17047683198)) (node (node (lf 123156108116120) (lf 1130522266477199422) (lf 123156108116120) (lf 123156108116120)) (node (lf 131956429430984) (lf 855774096133701668) (lf 131956429430984) (lf 131956429430984)) (lf 3244321) (lf 16644866228)) (node (node (lf 1450033) (lf 936823494652674056) (lf 1450033) (lf 1450033)) (node (lf 14832803997) (lf 8781587036667273412678) (lf 14832803997) (lf 14832803997)) (lf 3383707) (lf 8855473088855513284672))) (node (node (node (lf 13490135177) (lf 137999849668620) (lf 13490135177) (lf 13490135177)) (node (lf 1144019871287689398) (lf 2818785292) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 110620845065368920025317422) (lf 16644522042)) (node (node (lf 101715631349909) (lf 137999715745828) (lf 101715631349909) (lf 101715631349909)) (node (lf 119310502109321) (lf 7305766419586253045782) (lf 119310502109321) (lf 119310502109321)) (lf 210015244501054) (lf 6863008536317934354460)) (node (node (lf 10847144912193109417990) (lf 16845176906) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564253847) (lf 1071947978161864742) (lf 14564253847) (lf 14564253847)) (lf 3424567) (lf 1116998272918487094)) (node (node (lf 102266796671155) (lf 8191093033839028895752) (lf 102266796671155) (lf 102266796671155)) (lf 53332690018337) (lf 12080873500) (lf 128658163007594))) (node (node (node (lf 1140957193) (lf 137998775828502) (lf 1140957193) (lf 1140957193)) (node (lf 1153027620231053472) (lf 1071947978161569804) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 132507192107217) (lf 123158993305676)) (node (node (lf 10404369013426501148690) (lf 138001460477994) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 44535388872717) (lf 1071953475719790618) (lf 44535388872717) (lf 44535388872717)) (lf 3195139) (lf 1026943870812553244)) (node (node (lf 101166211170440) (lf 855758700151930888) (lf 101166211170440) (lf 101166211170440)) (node (lf 15101272265) (lf 1071965570347876394) (lf 15101272265) (lf 15101272265)) (lf 3260743) (lf 1116998273186922554)) (node (node (lf 105015642742935) (lf 74771757088776) (lf 105015642742935) (lf 105015642742935)) (lf 128658297356515) (lf 102266124582956) (lf 1117021365481586784))) (node (node (node (lf 117110136348821) (lf 137999849668634) (lf 117110136348821) (lf 117110136348821)) (node (lf 98531217785703672605851654) (lf 7010438369321756573716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859763) (lf 131956428636256)) (node (node (lf 6375596059) (lf 1130525564072607792) (lf 6375596059) (lf 6375596059)) (node (lf 44535523156041) (lf 972878685319921696) (lf 44535523156041) (lf 44535523156041)) (lf 3244303) (lf 8486484153190006341676)) (node (node (lf 26941055082509) (lf 7010438362724686807048) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 8191246185913173721150) (lf 1794139) (lf 1794139)) (lf 3318163) (lf 8855473085556978401338)) (node (node (lf 12416622745) (lf 7674701293364533772296) (lf 12416622745) (lf 12416622745)) (lf 1071983720075411622) (lf 14631207002) (lf 2056218)))) (node (node (node (node (lf 9518817198302440767492) (lf 1130512367248523272) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 69823350956091) (lf 972852293282758664) (lf 69823350956091) (lf 69823350956091)) (lf 16175177933) (lf 109963645616186)) (node (node (lf 48929945329673) (lf 1130512368859136032) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166948361) (lf 936830091722833940) (lf 48933166948361) (lf 48933166948361)) (lf 2056411) (lf 9371765728147973521432)) (node (node (lf 2617548835) (lf 1130534361105285182) (lf 2617548835) (lf 2617548835)) (node (lf 117112149942421) (lf 91264431505446) (lf 117112149942421) (lf 117112149942421)) (lf 3211559) (lf 139654621200510)) (node (node (lf 62125695672337) (lf 828750301493461000) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825498701903) (lf 1071978764487606346) (lf 69825498701903) (lf 69825498701903)) (lf 85772107743256) (lf 1144050657679884352))) (node (node (node (lf 42334217707533) (lf 12751192076) (lf 42334217707533) (lf 42334217707533)) (node (lf 1581121) (lf 108856348983308) (lf 1581121) (lf 1581121)) (lf 140203773485287) (lf 123158187999296)) (node (node (lf 119307817394313) (lf 1130507971215212582) (lf 119307817394313) (lf 119307817394313)) (node (lf 972891882211803272) (lf 101165807435802) (lf 972891882211803272) (lf 972891882211803272)) (lf 9445881521099733975230) (lf 7084387479601361141788)) (node (node (lf 11879637157) (lf 1130534362313244752) (lf 11879637157) (lf 11879637157)) (node (lf 1108007568621060294) (lf 855780690384781354) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3473723) (lf 8634058111277509328950)) (node (node (lf 101167217918100) (lf 7010510420318724866056) (lf 101167217918100) (lf 101167217918100)) (lf 123710025179297) (lf 14228357148) (lf 136355549708400))) (node (node (node (lf 2214731785) (lf 1130500273559961622) (lf 2214731785) (lf 2214731785)) (node (lf 5033746499) (lf 4966400012) (lf 5033746499) (lf 5033746499)) (lf 1085498367919390896) (lf 2031828)) (node (node (lf 15944730714125) (lf 138002668585002) (lf 15944730714125) (lf 15944730714125)) (node (lf 129757137707204) (lf 972881979022753818) (lf 129757137707204) (lf 129757137707204)) (lf 3350935) (lf 8633895976193365557292)) (node (node (lf 32438613270563) (lf 999873890375270408) (lf 32438613270563) (lf 32438613270563)) (node (lf 14564270233) (lf 855785096081817648) (lf 14564270233) (lf 14564270233)) (lf 3195211) (lf 8486421110491804434490)) (node (node (lf 9076626847213796245654) (lf 7010555456314998652936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 125909249589412) (lf 119858310889516) (lf 1144042963514409066))) (node (node (node (lf 116560313417877) (lf 16845832218) (lf 116560313417877) (lf 116560313417877)) (node (lf 15436677319) (lf 101165002080276) (lf 15436677319) (lf 15436677319)) (lf 16712130791) (lf 2031844)) (node (node (lf 1318945) (lf 138001998348358) (lf 1318945) (lf 1318945)) (node (lf 62128917192777) (lf 8781505950983259668512) (lf 62128917192777) (lf 62128917192777)) (lf 3162391) (lf 8855473077860397006892)) (node (node (lf 15839133869) (lf 7674521149379438624776) (lf 15839133869) (lf 15839133869)) (node (lf 1126021967399051474) (lf 972881980096708670) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3359083) (lf 9371999934020294885434)) (node (node (lf 16711688377) (lf 8781505937789120135176) (lf 16711688377) (lf 16711688377)) (lf 62129454243913) (lf 15704948842) (lf 16845881406)))) (node (node (node (node (lf 73735) (lf 1130525561388253192) (lf 73735) (lf 73735)) (node (lf 69823216705583) (lf 81366679191564) (lf 69823216705583) (lf 69823216705583)) (lf 15906480301) (lf 981886979388424199)) (node (node (lf 101715094462613) (lf 1130525562998865952) (lf 101715094462613) (lf 101715094462613)) (node (lf 57729796874249) (lf 828750302432985110) (lf 57729796874249) (lf 57729796874249)) (lf 2056413) (lf 9371810764144247308312)) (node (node (lf 1315075282931302404) (lf 1130517868967493702) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 990910679573217428) (lf 8781442903887011250214) (lf 990910679573217428) (lf 990910679573217428)) (lf 3162411) (lf 1026922981836144694)) (node (node (lf 12953460909) (lf 7969714090555602108424) (lf 12953460909) (lf 12953460909)) (lf 12913288357382577569822) (lf 105563317338136) (lf 136354744303688))) (node (node (node (lf 9887797112474236461060) (lf 138002668584972) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1441187619047604256) (lf 855771894291628044) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 139654084813034) (lf 1080969471201902599)) (node (node (lf 7969822190145161576584) (lf 1130522264866586662) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12175256455500821782594) (lf 87965896540186) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 17249067201) (lf 9371783744745506291740)) (node (node (lf 11879637129) (lf 666607512983797768) (lf 11879637129) (lf 11879637129)) (node (lf 1108007568620961942) (lf 12348637226) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3408193) (lf 1144039661892517942)) (node (node (lf 34638307581975) (lf 7969741112153366380552) (lf 34638307581975) (lf 34638307581975)) (lf 8302034753247350751392) (lf 126454307012636) (lf 8634112174264247173210))) (node (node (node (lf 5436088337) (lf 137998776221718) (lf 5436088337) (lf 5436088337)) (node (lf 125908377247941) (lf 936853181466918924) (lf 125908377247941) (lf 125908377247941)) (lf 2056439) (lf 1053962166686400519)) (node (node (lf 120957017759892) (lf 15972810794) (lf 120957017759892) (lf 120957017759892)) (node (lf 7449747535) (lf 114354578604058) (lf 7449747535) (lf 7449747535)) (lf 3178761) (lf 8043618180232095678508)) (node (node (lf 10994520702001000833058) (lf 828743704423596040) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 123709622493337) (lf 8781505959779352690736) (lf 123709622493337) (lf 123709622493337)) (lf 3342667) (lf 8265123232001670463546)) (node (node (lf 12416639157) (lf 855785093397463048) (lf 12416639157) (lf 12416639157)) (lf 61029942616103) (lf 128654404042796) (lf 8855491124144743727206))) (node (node (node (lf 84022336846697872777953286) (lf 16844931098) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 57729259987013) (lf 81368826724372) (lf 57729259987013) (lf 57729259987013)) (lf 2089207) (lf 16644882534)) (node (node (lf 53330676293657) (lf 138003608961118) (lf 53330676293657) (lf 53330676293657)) (node (lf 123709085556937) (lf 936836688792600608) (lf 123709085556937) (lf 123709085556937)) (lf 3326231) (lf 9371999926323713490988)) (node (node (lf 4228259887) (lf 720650709317664776) (lf 4228259887) (lf 4228259887)) (node (lf 15101305051) (lf 7969885260326791331908) (lf 15101305051) (lf 15101305051)) (lf 3285391) (lf 8265060184905422045248)) (node (node (lf 1531963) (lf 7969876220142187741192) (lf 1531963) (lf 1531963)) (lf 199018987479114) (lf 102266795671606) (lf 137997836189704)))) (node (node (node (node (lf 1122313) (lf 137998775795724) (lf 1122313) (lf 1122313)) (node (lf 140200686117051) (lf 972858889278226444) (lf 140200686117051) (lf 140200686117051)) (lf 69826572574827) (lf 126456320278586)) (node (node (lf 119307817394327) (lf 137999715483684) (lf 119307817394327) (lf 119307817394327)) (node (lf 110514274869385) (lf 7010555464011580047382) (lf 110514274869385) (lf 110514274869385)) (lf 140754267504860) (lf 136354743910424)) (node (node (lf 125906229502117) (lf 1130534361642156102) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564352199) (lf 8191210143922015158310) (lf 14564352199) (lf 14564352199)) (lf 3375405) (lf 954868686333149238)) (node (node (lf 131954281685164) (lf 6493992579054663139336) (lf 131954281685164) (lf 131954281685164)) (lf 17114587355) (lf 126454038577176) (lf 9371927886321861476428))) (node (node (node (lf 647185) (lf 138004682096652) (lf 647185) (lf 647185)) (node (lf 106115288670369) (lf 972865486348091404) (lf 106115288670369) (lf 106115288670369)) (lf 62129856913489) (lf 112163608428616)) (node (node (lf 50031738740763) (lf 11811553322) (lf 50031738740763) (lf 50031738740763)) (node (lf 1679437) (lf 1071947978161569818) (lf 1679437) (lf 1679437)) (lf 17248952545) (lf 9371810766343270563868)) (node (node (lf 12416491657) (lf 738665108095467528) (lf 12416491657) (lf 12416491657)) (node (lf 15101272277) (lf 104460584468522) (lf 15101272277) (lf 15101272277)) (lf 3547567) (lf 954868686601584698)) (node (node (lf 105015777091735) (lf 101164196904968) (lf 105015777091735) (lf 105015777091735)) (lf 9445746396616225063072) (lf 139648446742556) (lf 1117021365078933594))) (node (node (node (lf 1220629) (lf 137998776467478) (lf 1220629) (lf 1220629)) (node (lf 125358554284229) (lf 675621309711040532) (lf 125358554284229) (lf 125358554284229)) (lf 2056419) (lf 139652607492186)) (node (node (lf 2214846487) (lf 1130512369932877872) (lf 2214846487) (lf 2214846487)) (node (lf 6375989319) (lf 1071944679626719264) (lf 6375989319) (lf 6375989319)) (lf 3195149) (lf 8633941012189639344172)) (node (node (lf 1417261) (lf 6124994647185017716744) (lf 1417261) (lf 1417261)) (node (lf 136904298930377) (lf 104465953521726) (lf 136904298930377) (lf 136904298930377)) (lf 3473755) (lf 9371927876426256826426)) (node (node (lf 136902151184567) (lf 999900281473581064) (lf 136902151184567) (lf 136902151184567)) (lf 131407143526567) (lf 12886376512) (lf 1144050660230021222))) (node (node (node (lf 12215058583) (lf 16845176858) (lf 12215058583) (lf 12215058583)) (node (lf 44535120453641) (lf 828750302298767380) (lf 44535120453641) (lf 44535120453641)) (lf 2023607) (lf 16644915306)) (node (node (lf 87046201075363972919787536) (lf 1130512370872401982) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1080987069898653896) (lf 891802890870800420) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3293467) (lf 918844287226576968)) (node (node (lf 7449468971) (lf 855758700152045576) (lf 7449468971) (lf 7449468971)) (node (lf 15101305045) (lf 936856481612562500) (lf 15101305045) (lf 15101305045)) (lf 3187075) (lf 1053967670016032832)) (node (node (lf 172627285327898) (lf 7969885227341442498568) (lf 172627285327898) (lf 172627285327898)) (lf 137454927315179) (lf 119858981978166) (lf 1130493675550572552))))))
set_option maxRecDepth 524288 in
private def p19892 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20d206bc32d02f2058c06b818f054a21dc459892501ce006c60682e317b9109e6028510854b123c24683f51076109c00d82a50cad109e16e86ca81af0cb40bc80d705ba0fd421385750996144426688b90cf7006c60644cd892a124c226848f091a19ec3de8c0d054b0da443340d782c620d201fc41f0f7500f6266882d181e115c22f83ed17c61bcc0bc8bf3007a2ffc01f816300961b1201fc8271042208c606805501ba2f7201ec03d0de62f8c247848b01ae00fc16b82e305c2245c1d8891a81af123c245846108ae0164028804b106e1fdc1d880d717460ecc197403f97e6133401e882d08ae117c1f686f317c6125424986d908a200fc37381631066208441b844304fe0a9406b87f68dcf123424586ed0de2107c37746d9981e05e4247848b07621b2c0b186c48d97209c410883b18363032362c1790922123c246848b0dce1b6437686f1083e2f6a266c82d181e115c22f83ed17c61bcc0bc848f09161da4454886b11962014170805110520044266827f119e233436283b111a60da432a46c5905221ac24b848f091a036444280cd0f561b2c15886c48f5703740668045006e138c2bf84dc8ed300f4416845708be0fb45f186f3092a124c43580d717fa113415246cd892212342458769083e1d92152c491091e1ee43b380bd0d99035e24b80290136025406b403d905a303c22b845f07da2f8c3798179092a124c248848f04e200f441488a91196012c17084cd100a0a9422888cf08861ee45ed8766854b125c24a849308c20a94154844d11aa0c543d544cd80223004012812509ae0034262854104cd00f6138882d08ae117c1f68be30de6307401e89130999307601f8059009620da266c179091e12345ff84cd00aa01443fe87fb10222e841fa87b697ff0b741708914899b303c248848f091a13344588875122a30341fa85110eca1edc26580bf1831133660e8c0d0a2a300426688110a922ffa60ec491091e123443388b307ea093c3b287b704ce02fc267c54b008a133c2764c018a1a145426284cd09ae15246004c1b8a22039c2658c1989ce011260bc04509c6139c26284cb09ae1514600cc0100493056022826709ce304e2bd854497b712442458229045a08bc0da81950a421314271850d008a049c5ed491384e2115c22f83ed02f2125c24a849308c200fc15282a9089a0c5448987ab88821eaa489cc0f123a244c45d82e1049630341338c118a2a159c2a4403f981e115c22f83ed092a124c228803e981f006c00e88b0807f05e4248848f091a00fc16b84430fae1ee43b381510326148426284e30a1a01146068bdb817e219a01fc8b5122e30341708515099a1524134403d80aa00f40bc803f181a220c5ed88ac981b044c092403f80aa00fc01e8515099a1524606888f17b623ba606c27104d12ffe127826697530f6c37c48e589261244245846308ae073c12482268df3093c13546f38922122c116882d17c6117c22b83e50de6238c45588c10226060c00d81b50246144426584e710562e5c37c8045009223944434b9785ba2382472c82b091e122c23084570762239c1718045008e201c5d48b97065d1be6247848b10da039c06e88e70762221a379c8ab1182044c0c1801b036a048c28884cb09ce20ac02682d7008a2ffc43680e701ba239c4438515099a152416b801b091e122c1d083af065a239446f827b07b609a2377c48d09161bbc37c86f2905b2f8c6078bf30922122c6068be9045a04ac46d882d02c6123424585dd0bae108c2ea46f988461be2606c4930922122c606824904513036248848b1819303e248848b118630360de822c981701744354c098042000403b452389be16042914c07980e01123c6c57b09e11e1e246848b0f1a1e242118786980f13c4602c57b09cd300e601887d01d6211a601c0e301ce2172600c00504cd2ffe43680e3109d2ff622088d489fb15dc27e4bfb8922122c11c81bd044d2fe60ba801b0922122c0228bd709ce08bc26582270a2206d40914bf797b208bc0da822697eb160427c4bf3892a05ba5f8c57f0a812fbe2a2826497db13e45f5c58109c908f6248848b047a08a25f4c491091608ec1144be7808a139c26584f100f12f9603b802109de15fc26b4be38922122c1148491091608b40ee88fa97c31244245822897bf133428a45718b12160c2b84bdd8a2a011426684ea97b7124424581bf0476089a5ecc11302452f5e0c88bd5808a2f4e290857f09c52f4616d8928979f124c22b8bcd83c6120a5e5c48d091610ea5e4c4b3085a12b25e3c251070a0c525e2c3430909034e05e80d2978706840d7456b8972120a29dc4b90901135626a853489a715ac269853b04692f0626a85350469149611a81bb0a6a161c292406386120d141c38063062d0ab601382ac977f122c23684ac89a3134429381ba977b0f2c5ddc49d06292ee62588482976f12ec2444bb58a1a15fc2904205892208125d9c48b096e127a5d8c547175f15dc2794bad834606b25d5c47109012ea605782a900512e9e25e8488974b11bc2434ba38136041a5d0c36709160ec45cd4b9f88da12125cec48b091a12443b743378a8215fc2ac4331866e116c1984b9b90220da440b4b99853609ba1d8c3b107412e5e150826e972b0a940144b938712127a2c2c5870b092d9e10481fa963f2dc45b383db163d1e8617582ef0f41) (ReplayFast.packedGroup 6 0x1da5eecbff123e0b644944bdb89c60112368c23103f21b425eac86b02ee231a452c0450dce138c2bf85210f9e231c0b088a497832f040224bd385b621da5e8c04504622f065e98194974709fc17a4b9d83f21d5a5cdc2db1201244e4898183030a22ba489c8bd0302243a472c3db1819229e1fa875a91372f74092489587ea231a3c6c41b007913d628a856709ea01ea3bdc48f091612443c6820904221d7a390c48f09161244390877b042a1d02435c17d02e6237242fc3e10875216e1fa89249087061446c48158926125421e844d07c2232c46f888f11fe05f402887cf8462065226dc3a905e9109e00b84270ace1454091800900062f92213c01709b613d460442e385c62f42093c427024d1e36247848b09221cc410787148a6315dc298478b85b6215a36fc6df0e891dfe007804517d6131a275c4eb02ae14762b3851c8edb22040fc88d88a9714cc2a5472589ca011237ec1f9008a2fb406046f7918207e446e46e98dea1ba203bc05d00ed160e0fc81568a571bdc0224233841e08ca283c58901f3160c29540df802e013c06f80f900ee1e3428346f78aee13a237ac6f5109202443fc46f5811602243fe46e990b6225404388148a53112421b44c5978214a2219c4eb008908ee11d843309891b7e117848d09221c9437e8b9c8d9f110c3b544c5892a12340b785d6886708ec21984570926123426281970472120c37a44c584762f84219c76d08c6117c22b848b092a123443986cf032e1c94219820f098a072c09783cd0f9d1316245848d03c61f8a219c76d10e61b3c0cb87250332118c22b843302561dfc0e544338916123421984c511011b3e439876d08c6117c22b848b092a123437b820f042a1b7c36781dd039604bc1e686e88e4b122c2468725041208543c547258916123439c820f0e491dfe246845f027612541e688430efd135626a85289087065c374476d891a124436d81970e8a2f845ce848d092221cc108871910de078c3b646fd84221c6211dc23b091a1244311423b90de08ec37e88729083240416e890e8dfb21ac4208843041e1bf4437813b10da058c41047338522004c01246fd90de117c24a848d079a1ccc0ee81d70df9210e245848d0d012106245848d042a1a02412c23b0491207643583f510ed1fc65cd87fa8fd3123c2458493092a12341d887d788aa10da3e0c05d03151eae22f8457091612341f4843a8f1305cc0ba88a88f0f00644698c0b01d601ea3c2c2db11651da63b48785103a032c410478581a2033442047699086218c06788228477122c248823a8e1706fc03f46f38fe2211c06e88488de301145f585188a2f15fc28b46a18d421da441446ef80362f6409383db11951bb62bd85108d43059c0b1889e899b0fd4459419185ba22ca0c5c019104900f6416818b116600f441681910dd9132e02c80448323062c01e8be30de620b424a849308be115c3e08191027e11341f288571022249c22083d70d42021c5f488908993161c294419183161bcc4168be3092a124c22f8457089a0f940c888a6847708a40ee822c8323249c0c8844117e61bba0c8c1611199063e1d9810a83171bcc4168be30de21eac26683f5032201540c5823b0e15062e0c886f1099a044c5f183f500361bcc0bc849509261244246848b044e06d45ec850f099214640ac818b031e11343c4419197c613341fa87e90f561bc416e86f302f220b426580df0322058c385823b092a124c246845f08ae11341f284c5031a1f5c1eb883c898b123424587850f0e10843c541918226006c248848b02b2145c28c84c5099214842878bf703211f06248848b03da0784113470b892a124c246845f08ae11341f287c11135132e00d817909221234245804509c6139c26284cb0a4214446068bd9036a089c11781e5032a108438544cd8fd21eac378801b17c60b743798179099a217c44280df008a139c265851111ca201409f88d5113e0f5c087812491cb006c06f804509ce132c28884e3098a135c0438021000623541eb812490bf2fa43d54825808a139c26584f100f51fc606f80e310c51fa63788be3007a1bcc416884d07ea1254249848d08be115c22683e510be1f0622083d70fad1eae416803d0ddb1bb4472476982c22092378c82d0fd11bb6248848b08c6115c5f481cf0459035e45983db122900f641680d7007a22ca26fc58109bd1b9e5ea81928db322c41ea88ba807b2f8c01e80d707ae249a365c3db07ae247206bc03d105a2f8c06b886707ae21fa06bc82d0fd22f8c01e83db01ae1fc419687f48d8b245c196892a8caf20cc196883a81af00f45f180d707ea1254249848f091a122c1b487c1084211343de40d7807a2f8c3798179105a1244247848d091622a4435801b07b6232c19684cd119a234c16e80e706d2011427184e509ce131426484cb0a42153c28880d7024606d4113822f032a108420e87c081af123c46682dd0916003415e84230cbd00f65f186f302f220b401e832d01ae22a4469886b05c60a9619688d301ce006c1528045099b012c41442a58036124424584e70996144409381b50459035e01e832d17c61bcc0bc882d01ae0a941fa865710ce133445c46578036044c60681590a1e15d62c08518899b2f8c41686f3007a035c15283f5091e123422f845706d20f943db42a5865a21dc459892501ce044c1718bf90096)) (q (ReplayFast.packedGroup 6 0x10ec21e833787a60cda05dc263084e1fd400b87ab121e0b844568c8518be15142bd84e7008a037405d88910d6b123c24583b1047a240a05dc42704c61eac48782e1115a321400b87f518be15142bd84e7008a02ec05f80dd0a8215fc26e8497091e122c246849118c6248c008803705621fcc35a83b101b1317e1708263091e122c1d0801718be093c06b8c7304d132160bf81831151317e170848f09160e8400b826504d60a0c1ed8c5e915b109c13187ab121e321464480170fea123c24583a10746109c13187ab121e09fc6428c8705c2115c22f83ed115a1b32644c26301ad1b3617086cd066f09a419b82f4990f0b8413184e70af6151406b8268990b09fc21382630f56243c170845708be0fb424787f509160e841d18017049e09942a085450afe15ec2ac84e705ea0bc41588c83115b02fc02281831159320e21e848b091a12443b784210ecd3206273857b0a8a09fc00b824f04c931fe1ed877111551d9e24886cd0ecd316e0bc818311551386008824f058600dc270857b0a8a316a213c7f5084e31e6027804700a631e263ec1b707ea1c6263cc48f091620dc1d8882298c7098c247845f08ae122c24684910f560fb463183b11122227444183f51891318e490892f07ea1fca629c48f0916221c1d888e29247123c2458837076222123f9c26308be115c246849118a622d2213cc6303f203943fa8017091e122c3f9891d18f22454196832110ae248c02e808b00f213c42bd84fb0182109c42f892905ae24841d88c7b9122033441a442790ae05f421388b298f3318c3f981f9091a1244159862298eb081c247848b09261234248891711be0ec4447824704621d12619c2fb08a924760fc826305b20b4c5ee8c3312411fce631817d01ca1fd400b804509ce15ec27887f3123a31bc48a832d10ae017419080790116248a48ec7f318c605f40728017008a139c2bd84f109c615fc2ac8521040e1fd44308c75102b123c24583a10746123421b843b123a1fa440a4861802e247c430832100ba01e40458930923b061c245848d184a217c21b843d05ea0a5c48e4c758fea318c0be80e5002e0114273857b09e207e4425811318e91b16362885898ef005c6134861923e0cb44304c5781ca315a63ac20708c6115c2488c29123e0cb40e98861036e17da614c0171747122c2468c288fe7318c5d18c6f0fe531ce141827f12460eb44904c71802e00140124c6f83f2123424883f50c452e8e631817d01ca005c02284e30afe15640fc87f5091e122c2468c6f125210dc61983a1087a24841d18ba298df318c0be80e5002e0114273857b0a8a13942c0851909f21fd415a8c5b18d531b6141893098d7005c247848b091a0e84132826b05060f4c21d892f075a24c262dc01718b5318e3fa8c5d180a318c0c280e50fea005c02284e70af6151427888cd116e31a6465832d109a017419080790116234245bc24f116d316e13f8264916f005c247848b07420994141827f18b5212e00b88b1065a212c02e832100f2022c45b4c5f916e0eb445a4ba9830a039400b804509ce15ec2a288cd11522ea4465832d18bd2ea600b8ba898c71fd446c8c5d81ca005c247848b091a0e841d18c6310be10dc4658c67087a317446a85410a8a0a142bf857b0ab2139c17a804502ee308a631c0e518b231946318c67065a0c8445488d1109a022c213c1b7084d319e46582d9119931960bb81811155318e0728017008a139c2bd854518ba232c630c0e5065a22a462fcc57109931762458017091a2334127826b07a610ea62dc8cf075a234262cc48b01ca117c22b848d030e10dc21d83e9065a23344548c23109a06041688c5780ba06dc0c54beb92662fac0bf82e1002e044c1ed889a8ee3122c2498495091a1244172844308a21dc4211876a98ab22e4499845f08ae1234248891b18a70fb4624c3db0ec91fd662487f512492fae45c8beb105930ee2458491187608a2628c90317f623d2627c4451269313611c88ee915b122c24888af115a08a2625c3d9126922b611c88ac921f2f8c4874c4986d21fca622cc451199311e11f88f0988b122c24881f9094618a2621c05105b22fa25dac195176a2f6261ec2d1002e093c61e4c418916123421d83d305a2014c00b817d008a139427385810af613e428c85450a220ad461f891b10be303445c4c3f802e30f613f8266987708e447b4c3980a2011c41542f38ab20bca61bc85f122930d644883a90c3530ce246848b086e11244708495092220d40b781630b8d30c641a816f185f058c3684c2d887a0652615c45f08ae122c2468491045a10ec0e383e8985310ec613c3d311353096245848d086e217c46f8449122d308e4608449119d3086430890f00ba307e0fc80c6983b214c42b82b517e5216e251885a983713b402247f586d21fd260bc85d06d2215a607c93306d224a2605c86105ba215a604c8cb10be3012421c84302fa05fc47f885f121d210e46388cb10be210a602c8cd05ba23625ffc84317fd3006484836912012ffe463817f121d2ff6251839697f30114271857f09ae00925fbc017010e01e247cc285026a23e240ec23b103a22025f9c3f50579210e0be884297db0e2c131845708c20ce25f5cbfb11ed217e245848d10bd0ad60be81f90016003406382b502b92fa61428017182d133e267826897cb1f044264be1810e) (ReplayFast.packedGroup 6 0x123c22f845709161234131827f05aa0f6c1f685410f761edc2bf84db883e156417a44278a860e962c0854e872b008c05b839505ae0b441608928872b039401180b7002e0b04489804509ca139c2c0857b09f214642a7854509e20b541ca886110960cb462b8c1d17510e56247848b016e0b040728017008a139c2bd854505aa138c2bf855907420e8c4588c5710aa0c8c48c829505e22454161883285ab005c13f80d68583123c2488c59037b07e430c4023816e005c213829d0046242445788ff01ce24041608913121e011427184e50afe160426b854f11f20034638827103790b06245848d08760f4c48588c7052e05ec48b429d85aa0b444924023884e02dc247848b09b6244c3a48023117222f411fc4a30cbd008e24780e5002e011427285810a9e02dc245849100460a5414e82c103f21d7c11f80e5016e13942c084f918420c9c49842c189d215dc2b284e50b02153c07280b70f1a236214ec27101ca005c00681bd984e09ba011c48f09ca16042a784f909c615fc26b80e5016e005c24584910d9a0a740fc875f018a031c0648001004602040de823f97e61fd20dec1bd047e23ea14ec48f09d215dc2b284e50b02153c07280b70916236446984a3072a1e541d288cd11a20adc14e82c111911d26247848b0922246c48f84a30ebe07e446544db816e123c245848d09221eac21b843b087a0f4c26d883d117622a414b81f904da1d2241ec0e5016e005c0c0804509ca16042a78917052e249c15b82c31079245e00b804509c615fc26b80250006226a26dc0e5002e00140058917117222ec14b88a909b605f402244db816e005c27184e50afe160426b855909f2008c17a84db018602041d188830192041a48bc00d01ca005c0c0889a91f32fcc46347f5894624923c6c8d309460e5417482b711991b36271857f09ae31c211fc23f0209109e00b826305a609fc3d589130d9a242407384268d9b098c3d5891304fe0b4c00b80e5084f0114273857b0a8a035a0dec2e50926125c1dd80b7091e1244499889d11b20ea45ce40d784c60994134824f01ae24a205dc0e5016e002c12780c703f2233205bc7f518f21fd4245849309221b3405b80bb105a08a411681bd0fd2092205dc0b70d9a02ec21388ff11ba217c5ea8841185502de36688f90176123c3fa848b0742109c00f849709221ad43c68bfb045a071c48b83ad0dd202dc2ca80d9017a163a48bc4970926245c19083be8f1b061c05d86cd11f23094213884118b51b363668c5118c61e3263fc50501fd318e62888f90176123c3fa848b0742109c24b846308ae124435a8c43075a08a41168239039e0cb403e888f123220cc06c8091019a163a628c6cd0836109c4208c508d9b23e424787f509160e84213890f18c61b34276882589161244114848f09260ec441246cd8fea109c247848b074223e463180bb0746007c45788ff12062374366855b065a0ec43c486f501ba240442988c718560acc02e811317ee13bc279857f0aee141428d80fb017a0572631c4970916124c24687ab0d6a0c8421b8449077d23e605d842711f2313448782d718c620b446e81791855318e21387f5091e122c1d080bb11f2313448782d705ca125c249849118c608b411e81b5038e1bcc3e0c3bf0642232c42a817f0f81318e21380bb11f2313448782d718b7210c6154c4d85ca122c2498495091a124442f843711fe08a4626845491f30b943fa842711f2243c16b8c51188600f2628c9131855310e247848b0742125c23184570926124411e8229045a0efc11c8323039d30ae05d87f5084e005c5f3c8ff065a0c84429890700ba038c0458be691f31fd421382e10faf0b94276c48b0926125424687d685c30b94247848b0742125c2498495091a1eac190843b077e09b411e8831059a242c48082c3052e18fa05dc7f5091e122c1d08427002e02ec27688f91856243c41682e111ba1b342ad817905060374048804509c6139c2bf857b09ae1514011800504c930ae131848f0fea122c1d0842708ae124c24a848d08c210dc21d8c8507a611543f483ad0de60cd461588dd10d6242c621890091f313b405d84270fea005c2ae890f05c2317c62d85450af6139c02280dd007a156e247848b0ab522b612789208d9b240c1d689068abb098c3d5455b92060ec444644ed8176123c3fa848b07420e8c213801705a609fc36687f3121e20b446388dd02fe110c17a855b0aba15ec299854509da09a402280bf0ee11b3613f82d30176123c3fa848b07420e8c2138017115a243c62d86cd017e01146408c868d9b115c131845f07da31fc36648ad84fe005c3f94125891612342a085490afe159c2ac851505ea049421e83d3086102ee131848f0fea122c1d08427002e115c2488461017622b435a8c51121e2f74642817f0de6011447c890118c62482379c48b09220374379888d038e08b247cc24f002e139c2bd854511f20992642c48f09160e8422b849108c2233c4638c63875a08b40e3833498a3122c246843708923142456c0bb091e1fd424583a10746109c00b849105a609fc3f9890f115a2404466823d045a05fc44881b5038e03743e08856915b109c00b87f5091e122c1d083a304fe1fcc48782d3091a124412782650a8215142bf857b0ab2139c17882c3056222b402280bf0c4522b60bf88288fe70b4c245848d086e))) (q (q (ReplayFast.packedGroup 6 0x39402284e50b02153c28c84f909c615fc26b848f092208e215ac20f032908f6247848d121e231c221823c847324a446c876d056a08e43ae82eb056d0cde247848b0886128c3e140d785ca002c249849505c2114405b80d68177002c276403f8916123421b402385ca002c05b848f08be115c2458493092a123413182e108a202ec4168be307da0e5401188ab07b600fc3db40bb85ca002c249849505c2114413f80b7002e123c24580d70176039407d890f0742110c1ca83a3066d0e56221802285c3002c3eb429d802e0114273857b0a2213942c084f909c615fc29084d7016e122c24688a9118e245c01283d30002000c21880c7024610f41048194847b24041fa87bc847302dc00b829c81af123c245848d09221bdc475875b0ebe107c3ae4077919a2134127878709ee152c1324023891e122c24687c30f7a108c3dc400b816e123c245848d030e008c005807701ae302461280df121e197c212865881bf02dc0e740d780ee098c16c892101fe2f7203bc2d305ae0b4461b89288017008c03b800b01ca1bcc11e86b501f5002e03b8023030e02dc24b848f09161234248800b01ae08f4114822d045e06d40e38c2517c6037c32c80d907ea31ec2d840df910a2134043805d01be033441440d7801601dc0118187016e005c6128843008a139c2bd84f105821e3406b81cf891e12440de40d7891e122c46c823f118d02e6247848b092207e4251875e801701dc011848b0922098c0058207045a2fec0da81c705c22f8c05c805d17da0e54642817f031502e600580230916124411681c7016e005c426817f10ae01142a083a509c9002e03b80b7002e123c24580b917fe011427284e70b0215ec2a785450d8a035c005872f074208e4639824f0a8231aa06bc01700ee02e45ff8045016e123c24881bd039d02e60c380170916123421b843b01fe308c1e98903115a24b40be8285182901de01180b7091e124403b80e501c61bcc11e80fb10a60cb430c88ff1062240405c84e080ef0b940118497091e122c24984910c8a081c11e822d036a071c2308077189a2f8c06b87c10741035e00b88d301ae05fc603407788c21914011848b092208b40e381b517f608f410382e5016e125c2478493071601dc1dd890f10be060c44744618c8a008c2458491045a071c05b8017091e115c246846104c609fc29486cd0dea2f8c5f5817f0742011419a83a309c60d1c2bf879309b61e5237acbfb0dea23da366c64504c6008c2458491045a071c22b846107160ce2322c023016e005c05d8843008a138c273857f0af614842ac84f10c8a1b34160878d816e123c2488731037a1d2600b8c688e63123c246849111a624cc0fc88a712491b3642f88151235191605d86cd0c8a1fba366c023016e123c248885f11fe06f446540bb816e005c13f80bb0d9a2ffc02284e50b02153c362800b89ce15ec2a284e50b02153c27c80b7002e1cbc13282390016307a397c0b71266234c2a089248d9b1bd436689088deb09fc00b848f09160e841d187f28d9b234c6208924817702dc00b80bb17fe011427285810a9e1914362c8c7121e15044804645816e123c24584910c32197c251876c81770b9405b8497091e125405d8831059a240410bc2c30c8902ee245848d08760f4c05b8017091e124430c865f0176085c02240d7802e035c44b4077802e230c0bf804509ce15ec278885100ee021c4444541849e2fca294c02317f6230a1cacbeb11a50a760638001004908e6273857b0a8a22dc46641cf89d215dc2b280b717fa236207dc0e501ce242206bcbe110b902ee273857b0a8a13942c084f9187a30fc05d89008047118c22b848b0922008c114822d0472073c06b829d072a1eac19680fa872b2f8c17182dd17ba0cb4492429d85ca310c14e40d7804602dc06b839517c6124424582290472123c24688f10cb20fd446143958922122c114823905c303fc47a40d7804608f405b8497091e124c1728c430776035c44188b903070ea432840d7847a035c248848b0452081c2468183121e067421b418385aa0b942458491045a06d411e849709260eec0c18c3a85ab122c2488229047208f44444183802e060c05b848f091612341d487b30f62108c093c1270089035e07380dd112d008e01180d7120602dc07f82c1921e24040c8c48f091a225432c40ff8916123429440d7804602dc247846308ae122c24680e501ae03fc1d082c107460b545ee832d0642074c605877b05c206440db8731084a1cba170c01f091e122c497886112620ec427786f5113a15fc63f42d584c62f7207fc0fb05c624cc16e892481f7122c2468437089224ac16d892081af039401180b7002e0b541608913008a139c2bd854509e2035c62f884b05aa008c0728017016e0b04489804509ce15ec2a284f101ae317c271857f0a0a123c24583a107460e2c00f846308ae315c36283b1075a03ec19681d310921ba43bd80fe81f7223c48c809101f6033441940d7891e122c1d08017125e21841d68c6d01ad0b56072801700460b54489804509d215dc2b280b7091e122c246849105c20e540fc875b10b61d7a1cac8d301ca02dc5fe42e1816e123c24881bd11b10b56245848d086e112445a88cf0302044c614402380460e5416a82d705a20b8449442d5872a22bc01180b7002e123c24583a105c20e8c489890f17ce) (ReplayFast.packedGroup 6 0x24c449a828107b21d643b2874b05620bdc3a7402383f2122c246849100460fd43b784a318a9008e22b845f07da247c4998369091e12440fc80b900461d620c0c00b091e117c22b848d0922200c4058811103607e41fa875b0fe20cb41f68c49101d049e05d800b0916123409387ab08760cb40c181810ff5060e04d826d00510606005848f09221fc40de880a824f03fc24b8493092a049c11d887710f2218c3d5832d009e0eec43e82cd05620ea4323412781fe02ec021848b091a1eac21d832d07a6049c45c8925112e24ac00d811305a2015c44d412781fe124c24b832d077612440938c0106d207e461a8920824f03fc2498497065a0eec247829d03f2240c0c1888c81bf248402b889081af002c3fe8057102502ee00588050282230a021c04302fa05ec45740438086231a05bc8e111820fd4475407785fa1152005c00b0fcd014e4358bd51181013e24b848f092a2084166821710ed010e0c088a880832fc426b401381da21f2005c00b1872004c005804f05a9004e0058047002620c201ec8af121e123c22f8457091a0fb447f83db0f6d004e2478491016e06f40094023989622f2009c00b008e20c40058047009e014c491801311b202dc247848b047e234a009c00b002603fc61c402197ea150a009c00b00a6011c41b400b8016004c01e801300ee008c005848b091a1244114822d087610dc11781b5087a008405d812b0086209402080d70f0a22e206bc0171769010647082db11cd008646788cd05b62094469401380ee002c05b848f0916124c246849101ae004c1718127031600840fc875b0ebe109449983b1048e22741188740804301dc420801381ae01dc009885f01be23fc16c8900802702ec06b80770082010c0118017003e123c245823d03822e6c457890911fe156c1d8832d0642214c374805d17ee13bc279857f0aee135c2898021181a004c1e982e0838308f405d81c101ae002c05b848f08c6115c2458493092207e412683b1048e08e43a081d304620cb4447424d849a124424780b701ae07e40e080770016124c45c82630e2a08e40db824310ba0a960f6807e84c707e424880b7091e22e40208043002e118c22b81b503962f640ee81e10a2a1d042b3823109fe225c06280c90209093611e80d703f2124405b848f09161d7c03b838f0eae0b6c3c2838b0016124c48a824d0e2a08e40db8247020601fc3c5424d816e01040218017092e118c22b8493036a074c0e58bd900fa0c9c0ee85150772159c08284ff0192031211ec0d700ee0b64480891d00ed073e0b186d6838301dc011800b039e070461241cf8016237401188e300ee02dc247846308ae122c24981cf11be238416d88e707620cb412381d304731dec39041cf80ee002c0e0c2d911c1035e03b80d7180906561188720831701dc011892f05ba2482093cb9711d5035e03b88c7119a0b6c62e88d280ef002c0e0803d0382122c2468491045a10ec095848d091607040058023092208b406b807702e6049c0c58437087a08a41178017104a22e40738bc0831706d445a81c710b20174071818a824f035c03b817309160704248822d036a08a41178017091a2f64286857f0a42065421e843680ef122c0e08491045a06d41038023002e2354093885f038e3214465828500ed049e06b800b00460704467848b091a10ec1e98491045a06d400b845f08ae22a441283e90f12049c1528c02838302dc12681c1039e0b020e0c24d004608f400b80d700162f5402284e90aee1594273857b09e2231c46181c111b202dc3a48bfd0e61070611c8023119e231c12688d9047a005c06b800b17aa011427485770aca13942c0854f016e123c245849303821dec39082470762098a0e0c1b503822f92131cbfd0e5d0936011823d01ae002c11c8bd50916123412680df0876217c1e988ff17d2242a126c48b091a10ec42f83d311962fa446a4239804608f406b80b7002e08e4489804509c61394273857f0b0215ec26b852109f2153c288826305ae0ad448188ff115e243c4808c0d17e60f4c12682e1973223f215ac0b71226123c246849103f21d6c15a84cd11790ad6011823d016e07e406380010922123c245875f002e2f646068021036a0ad4040807f18410b5e16b88c6856b123c24684910846108415a875a85af08e405b848f091623645d4823f0e61098e011823d002e08e4489804509ce15ec288826305ae07e445788e5121d0b5e05b829d891e124430c4263918e22a405b80230472115c22f826307da08f400b8913008a139c2bd851104c6123c245849111b21bbc1ed8759042a1eea11cc023047a002c00b855d047221ac02284e30afe135c14e80df11fe22bc0898c77173223f4399890a853b008c11e8017001608e4435804509ce15ec28884e30afe148406b80b70916123445a890302262f6463b81b508621dec6164239918e08e4011823d01ae02dc00b846308ae05dc02284e30afe148414e803f087a06543e788d5045e1dec442829903a6072c04e818f11a108f607280dd0ab603ea11cc023119d035e00587ec8047002c249849505ca008c22a82d705a200fc494402380160b8401e82e50016124c24a82e108a2008c05b8017091e124406b8bff047a039402284e70af613c411c8443066e1d7439881f90e9108e61708bff002e02dc172800b0926125422880d7047a)) (q (ReplayFast.packedGroup 6 0x21cc4338c6510da218c02a80e1003621f45e9804509c615fc29087cf087a00fc440844110fd0496127827b024a09920e0c01b1745000600087ee8317042c1d1818a8173123424881f90171062e014827105e9060e005848d0922201440981f907ea1b3a021c00b008506060b3804b17ad03f60b086d681f7123424880b70dee1b7a04ac49502de002c4028217100d00060118c6501ca000445988cd0036044c0fc8095119a23840058811092e123c2458495092205bc41a816300961b5c0ab86dd0a3216042728045072224941d88921059a0b4c36a891505ce0b1c369829f122102562498247007b224446688e1092a124461840018046123c245803d012a0ec400080fb03f2008c63280e5091e1254246849102de03f40c1816300961b5c2e286db06d20acc45c8045022613aa07ec00b091e12443f881cf0fed03ee0fc848f09160ec424888e706d21862000c48f09160ec463280e5118222a4469801b05b60da40c0800b100a02b4247848b0762234c414804b008a138c27284e90afe16042bb84dd09f21594000810707460e4a000c04b0192030c09f80010d4200d204ac02318ca0394247848b092612342488247012a22a4455888303f208c402a860b0e8a1d041598369008a22e427183a10afe0e8c28280fd019a209a04ac4930046091c01e8c65091e122c07d83a107460252091c32d03a5025600d80e5092e1254246849102de03640e081f90226062c09180951046058c02586db02ae0acc3784095842e07e4091849701b2125424684910462015436887450d5e058c15882b30ed21cf462b82cf103e02545ca4217801612443fe8c2f0fed062e0fc800b0922201c443882b019a1a940b2818b11410706072848f091a23044148885019a012c11880fd0d7a1ae428482b30a5506f6274804481f7124c011804f848e125c24a849102de036402781f901f6048c1b48897185e20ea091c48f09221d0436b823102c6208a07dc48f0922221c41588e7019a0da4359404f891e2304414888511a6033411883690d7100f6011803d115207e445588a9116a125c24a849102de0b3441382c302c61b5201ec02301f600f4091804e83230b44265418b827e236a091c48f09160e841d783a30716006c6328497092a1234248816f059a062c0fc812311c620dc0b186db0dae0ac436a4123803603941688191105620e402c804518ae139c40f857b0246195a0c8c2d103f2006c0728491009a0b0c0228c570daa138c0b1857f109e156404d82f104e200a20c5cc6501ca230441488cf11a2012c168804518c2139c465857b0247093c13d8bee809f125c2478495092205bc166804f03f2060c09188e31256058c1b486d6830712540b7848f092220ac41d83690dae1a8409f818188c6115c24981cb048608e2091c48f09220b0c36a874d02c60da4473404f892a05bc247846308ae122c24888c11052234c467836905861b843a6879f0d42085409f81cb0e5500f62498023048e125c247846308ae122c24a82cd01b2013c1d083bf0646074c01e404f892a05bc24b848f092612441dd812303f2013c1b486b30e9a1d5c3a086d7006603d441141238926125c1dd88c11052221446988cf058608c41d4877681f73194072800b1006204c40288070036016416881f90226011427285810a32055c0b187f6817724bc41f82c30f4502e61fa86de80871fc440b80b9100900f624b849509220b3406c80bb03f200f407d81b7116a220c021882681f7124442488590086207a05dc8cf110a22a4414884d058603340db86aa809f124441d88971256010e06682c30d6100f6247848d09221c6438a82b10e21008e22f8457091a12440118043103a039407180fb120222bc463890f10a60cb41fa83ed11fe00f41ed80bf0ec9010e027887301d2004c0218846809f039407180fb10a6010e19687aa8047002c011804f103a02ec0c0846308ae074c021848b091a12440fc81231166215c494801b022601740db871d0e32108c27a81288247118c22b81d303f2048c0c1818b18de22f20c5c1b7028221420c1c1f9092217da0c0c1811015049e35382110d5d048e005848d0922200c3fc8c7d103502ee027881d0046010c0058805118e22a4426801b00ba06dc03d84f30aee144c09e889f021e048a027c46308ae008c0e98497092a03fc093823b10e621dc433884710f206dc05d804e824f03fc23184570046074c24b848f0916124c24a848d024e1eac21d818307420c8413682cd077e03bc0c589010ab6242c418890705860a4c31f418b891e122c246849103f217dc31486190c46184c10882b1188e18320c1c0ff08c6115c0e98497091e125416681831202300448182171061060e247848d092207e42fb86190c46184c60b82b1036e22ca0c0c14111d9049e07f846308ae074c24b848f092a123446388cd115221340db86050bfe02ee16682b10bf5008e05d8127103a008c1968181120230040c8890e83030cb440e818118de3114492418183f20cb42478491181e1862011c18108c6115c011809b0282072c03f402388ae117c1f6848d0046240445788ff121e0f6c1fa86728047115c22f83ed092207e401188b3122a24a41ed861e804707e422b845f07da125c247848b09261234248802307420c8c1df818307ea1d9436586d88307115c22f83ed091e123424888bd123e) (q (ReplayFast.packedGroup 6 0x2fe071805d018100de1a48462801b00540c9400785ba0fd40bf804d058600dc26e851704020ae415d8007001a080c05f815c801f003c26c4495822205940ab446389761202057c0af0051064e16181670072148c0c944618abe073c20f83f688bf054420f8b40843b087422bc1a5016d11461b08bb6888707bc5d3444180c206ba212c1190359100e1bf831488030c5423283ca87ff12e424f43fd881a11521f6c48108b20f321f2c1a304090f6e260819d08990ef61848318877704740d943b7897e127a1d8c4bf05fa0efa1d7c309062d01f623f807d03990ea612a8bbc8747009c15742498982067412440ef861603ba1ccc11d03590e56264850287270d6429d4391832e090a1c7c067062d080e16e8202847b0dec07d40ed81da038c11e40ed81da2a4c0758ad081db03a407280ed152908f607380e5155101061278285047a01040124375803208fc5d8807a86e7112421a4371878a10da1b7c3bd09360eda19bc30d06ee0e6407742c1880e0b02196c449056b10e415a843686070e741da42f582fa1bf2179c30906290bc60d081ac85d711dc25a839d021d0b9e04b806885c70e1424f42e184560b5e0d2820485ab10440b842d3887210dc168c3c501fd0b1e1a08309178d0b061e180fe856b0f141f442a184060bca14ec2f908a909ee204849e84d712a4115426983a608d2133c4b1173d099625a8477073a048a0e8c06d070e03620e4c1c908ba0742131c05d00f5093600d889a847f0b6c37c4025802e009211ec01d04cd08ee00e8264847300741354231803a09a2094c01b025101ee00c807a80f3006403c42198afa149a10bc57b0ad9080e2bf8bda840315fc2a641d38a7e14f20e7c5790ae507062c3856e832b14cc2b441918aee1592007c581001d062e2c0850a801f131c00741838356029c034418188e22f120b6c48b1791049624584ac8247122c255410f891612ba07fc48d080103f6247837081f7123c1b940ef891e0dba06fc48d07fd035e2468402817712341fe40b98922080a05bc491040102b62478374812b11bc29d40938016203a029c4b5093d013e04e807e808b024c03f4043869a2eaa01ec03d019a032c50e403d947a033c543403587420c341b940238936090a009c5330aad0006005800100261fec09c886e802700040058023002603bc000848f08c6115c2458493092a00d401e81f9008604e4099824302da23c402283b108aa1fa40298095039a013a04ac493092a123c24583b108aa115c22f832d07c623ec47a87710ecd014e246849111d202dc4758c53087e1daa022c1f9091e124446d88f706d21b5c0b088a2808700f40fc8035002600040058043008a014c098880880a7002c403848f092a12443ff816d01f901160058ba109d9010e00588071022123c2458493092a206c02183b108a2060a01ec0010016201409c88c2806b000409b800b026a2022009c0130002002c011c80b027223b2009c4930026091c01e84930026091c0008495012a008c01a80bb008a0a84099844d0606125c24a80d7059e02e40958b98808b00040098493048e025401180bb00a62f740fc80e508be115c09c813307c6011405680d7892a05bc24888eb113a1a8436840bb81ca124c1238053092a230446c888505ba01541188133089a23542208637114900d6011803505a20b7449740358fd607e424b848f092a123424882cd006a185c31082b10c2100d600080130926091c04a81330272115c24180230fd607e40728053017600d409580fb0172313c47a40bb88be12541e68497059a02ec056c03507ea320a027c0b911f5008e00080130926091c04a80e500a6122c246885f00460b9421b843b087a013c05681f9025604e40998239008a035c01ac03501be221c025882281bf0154024882a81af0b641598c74808b00744774035808a138c2bf84dd01ae221c450882b019a00540b2803481af1a8437340ad9182221463388cb00aa00745e8404f8926013a011c4ed0027000400580230002002c00980ad000204dc005848d0922206c40283f503f2188a056c0010016008c000848b091a10ec1e9885f01fe039405688cd1242037c48a892702fa0074169827d099d02b607280010916123421d83d310be03fc09b800b100a035c409880f103205f4168801d049e00fe13e8c14804704dc4054013826e2042000c48f0916124c24a8023000221cc43b886d18ca00fc00983b110f20b4402c80ad11021144221886f1102219c00d800b0ff6117c22b848b027e21941f2887f021e0f5c3ee889b04321d9a056c86d091e122c1d8887900b2219c00d887318ca0e841d183af10f6048c056819101d2211c196887504f61fca056c48f09160ec443c805905a2002c3fd84e30afe15640564123891e122c1d083af10f60e8c43683b110f20164168800b0ff6006c4398493045e090c09f8865021e048c0748847065a049443a40138002008c439887d00262204251886f110221b400587fb08be122c2498495027e113443f83cd08821f4a009c87310de219c436887d17a6004c00587fb18ca04fc4328181009620820c0c10f0381048e0c08820815b21bc056887f088a062a01fc00110ee008c4398c6510da124c1238863039e207443988670476118c22b803f05b20acc43a8123032900fe0e9843d007d074e02a80e100362f420e7c0230002) (ReplayFast.packedGroup 6 0x122c029443382ae1474219431d863a11aa2bcc0d1019628c224fc4b3093d13de27b828b05222e122bbc13b079909ce4c8899504e6264a2b9c47b07d1153613e854c8adf09cc4fc456d867e01aa27bcb75052e2de20cac19509ed15a6140828d13e1153e2a78b7705322de22a7c28f0a9d0a0e13c828505062e022b3c17b092915960bd867a84eb280c13a89f88abf304c11c455d858a0ada2abc55713fd156e11289e28ab32bc413f8af28aaf27dc13b8a0e8a9f0a445c4454d84ee27d2291c3c10799109e260852287d7109c11c43e787d611641f34545870a0eba29fc53f156a033c51d453f81a2032c5174427884e0ada19cc469067102ce03780b28a7b14144a98937019a2542282c505127a033c4bb450581a2032c49d407580ea01cc3bf41df88e6077c282437187d20dc41f5408993ba02244b2453b81062592299c533010e0234532453394fe021454b452f810e2ba2296c1e900d914ae0e9858a8a5311b45dc452587820fa20bac175049913fe07180e50a49114e1e280d6889f11e409243b986d2031a131c0e304c504a60bd8128876b113c24c8452838b0ddc07e4045873a099417584b509160cfc26c83b909fe0ed402281c506120cbc18a8b9907ba11aa293c46d0901148e248849e824710b423a81228a430c2423f846a88c307645e1436b88c20daa28ac1ef0a090dae1c6836a816b079c01380b48a07084411a44f589560942261c415023e05c2255c197023205aa215c1190365094612885110c4d09ee54e8b13036e2d3a128c04f04a2130c1a4827a87371164237846d09e509ee12881010a06013c19485db0b7a10ac17d83810d0609ec32e824507360bdc1168687086e13e433f427b8bb604042de80bd04f612ac33f427b8702130c13d442b8c9a00cc2158a4884a3013c19485110bb61454122865d04a2193429084f50cfd148628882a484a30e14290867f08120b3c12882cc8a430e14122865d0bb6054443480bd0b7a17cc28cc06701b51456288864e82db11d40b6451382ce2922288c04f097a143623884828a17119419c450986fa03f2282c4bd0905140e0278607097a06042fe43498692122217dc38105f513fe184839d08ee0cca081c10300d50bde160840905ed13e610a845e89eb05441588b3689e703fc06b8405087113b61bb839a809f07bc02742fb881e0bea17bc2cf059a0bdc12f425184a2127c2608306813b128c26681f9013913a61a9831483ff046c0b5419b833607fa26cc37f067e0eba26bca5902ca2c1a04ec09d099913460b2816114a512be5208163160512ae0a8886885f70bec166439b873603f2251c4f3094603340678a7c894713cc50b80cb14690ca6245822d000104061c1810101b109161bc81e483db297c50880cd14c107460e880d483cb0c2c07d41cf82a22b0204ec245036e297c54880d11445013e0f285f2804701fc0e781ed095e008c027807f039e133c2de8607013a08b427584d10cb9027603f809d099e16f42558ac9008a128a04ec1f1013a16f20e7c023009e12bc03f8225039e02740f985bc839f073c19485bc874f02f45644329905e21c432785f3019e019442241cf86a2122424c849b097612c425c84db0742042416980df0652073c2d885b30b7e16ec2dc838d083e2dc20e7c0bd039d0ca65608acd159e2b445588ad3074e0fd433241cf8cbe18b4328865b0cb2107c07a8aee813b027404b84cc804712bc03f802309e2073c123c351096207cc2444245955629ac0688a24839f181c104863a8047081c257807f039e008c19183510652043c27a41cf897a12dc27a4023895e01fc27c8247009e136405e820709ae181c10a868708ee0bac0928023039e09142ed886908570544195c67f054b0b0433742458d0619a4122867f09d2105c326830505620bb456b424588162eca0e7c41b085619fc0ce81cf0bb607fe208816e839f05440ff83f9039e14ba011c07f040e008c0ce807f09ae12bc30382150d0e11dc1038125021e0cac1528245000219bc16083bb09d913662d485bd041208541a885ad09b2135a27cc07f061a136c27580ad093613c419184d709eb181c10a868689af07c424442478cba17fc26b8351041212240f8862c8047126c011809d048d13ce5138aad01a229b2278c4f10c12083c2fc44f1841213be10a863c80830b6402044ed886a069c1e0846a89d70c341cf80ac89d3065c0b742458936025c022824489cf04640b844cd89961332268c07109a1132e2658a81019e28da266c4cd156113965578a2901a229ba268c0bd03fa134429643b9873a0ee2271c3070599138620f8ad289af082426b44db861a03ea26cc5ad096e16fa26bc62d042a12dc32f44c7893a036402280da809f01fc263806309b2011402784d701b5136603f84c700c6035406c809709af126c244864e895f01fc25785ab00c61852263c099013e0352257c07f098e12bc31384cf88e20d4425e8484898f131c31344cd94e2034451544cb8196033450c44c9819e28fa263c1f300fd12be064860d0bee01fc11280010c4e11c41a88485093612ec25881090c3618a401a80f504222bb407e84ad871a1862255cac914aa033c54644a394aa0334572443382e610ca24bc2d9049e08e421382bc80ab012c02a893c88c70e0c19f838f86120e3a101c2b116f5064e085803788e200da0aec3e10259))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c01a8a05084e03f4381415f88de16ec0f481e30ba60f4c4c189c513660fa4089856508ce143c2ba8567134604840af82050702156a2b3c9c50226260c4a481650ace0e040fb855a8ba7271409a813113a205ac4d181610ba51c06335866f0e02260c0f781f303c601fc096860112d626cc0db83d713c6281411584eb04d6109c32947058c9a098415882450cb91c064c189c513f6024c29487010906126424d84bb09720b4c01a80fd140a037c213870387ea1962380c39b08e610ec09686ff940a0f5c4d946fd88e2121a37dc4cf086e025421d46d5858227144fd8a0507ea19fc2fd8672894b083c25286d48df30d1c181419b8336094237bcc110471046e08d84150799095e1c282570629000e5918b25162a000c52246f5802213fa00cc01700311a860bf817b02e62c5a00cc019003a25aa173c2e7075d07ee10a81fa8a5f105437a40bb878a02ea295c41307a10c6e1c3831a85e3075c178451796ba0f6458c405781c2015c60d45038a56140a1aac4bb06aa1202068c0d116420f5459340d187b20f5c5c140cb81a2033c0658a3881a328b40688ab289bb137450d44df943e29e40668a8889bb2a140668a748113022404880871545109e500836913f50f6e01985da8787297c043895086332e5401482a7077d0b762398426857710341ed420180ca06ca0eac4710d4105e60f4811d035a056e22e8467090612641e6415984da0f8a01dc06506b60c6201cc19d09820ffc22683c30799001e0ea8bc2800b093c16c801d01c6306c39280130aea137c15b8157017a00ea001c3f502f20b74161800702c6001400182b902b214742aa40078586058c1fa817900b20b74003803909ba145c100815b017a0aea27fc01717f103ae16c824f047501ee075807a876f04840a242cb954a14bc4ef402584f22dfa007c00f004906e610481b88177101405d4075803201d206ec0dd09fd0b26165849d059107961db81e48deb046c291404586fe0112253c38d094d155e141855687870f0c21d468b841e1a2a36ec47d07d1112e21d844a8a771b743c7416982a205a2248c533131e14ec4ab43f785620fda1dbc491076d1bce20683cc8a272cb42898afa8de312bc5978a4b02ce2bf2214c03501f902ee21480ba8107020c4b8808d1531020e0418085132d1ba637486fa8dbb1dcc104873a8dab083c11a43f98daa1b720e0c1c107f11bbe10481510e711ba63f181510ee51b861e6846703591b7e25f83b71796113236ec747042a1c9a19ec69b067a1e9236dc06703650ede1c183b68db301840d9469384121a4a36bc73f042a1c7a36ac211041e1c6a054c0d90152036a369c20f0a811b4608d81708d9f01fc19a46cd873a048a181c4b50605129629584a48c4311bc1afc4bb06be12020f2c1e50c411b2e22286e68d8b0e1c06d46218c4219ba219c173086519ee238867a8c43144431046bd84ba191a35ac343075d1abe238834309011a861a684868cf70d340f484868c4311c42fe86208cbf0d4423885ee8c430f9435345fd86a217be0f984868bd3107c0c68b5a8bcf07a429445e387420cca19ec33d0f2107960f283e50bc9164625c80428a330f942f9449f83d2120a213c1e3090d0ffe2068522861718841e742ef881a0f42176c22b017107961c3851903ca095c12a8491070e0bbc1ff82ff0616018c1a185e90be217bc2f185910bc2179c176833d05622e32177c3870a320c2c35781e504ae109c2fe42ed85da0bbc37f4427870e109a0f2c65f03ca068c03381f5823a06c20f2c491070e079424f81a50cf60c24031831506820bfc38286a103ea1c3438082ed11e507961c381e50d691ae621b83e28d6b197c1c383090636019c35a867b0bf91ad61c383090636019c213c063081a109c35345fd8e121c0c38082b10bf91ace1c6842305622e3a358c343099d1abe03186a10d4d1aae03186a782160742352c10b01b11a8610f80b881df0e7c077449f881a127a185c30b070e03ea1b5c2b106d51a76098848287ff10341ff4695878209ba33dc413070e0b3a32fc3870c8f0c24323465784ae0b3a111c351174906960d28223016d19461e083ce8c8f0d0c18a45ff86120d0c2ff457188f611aa1fbc42307ee15c42524645845602da31bc45d08ce0f8a170c2e10171085e10b8c188c43119c10245778aee120a309c3c108fa184a30bc4b90c2b11cc5e643f788460fda309c12b07d109a6134858a8c2303d4078869c8a4f149c35d44d1896213422fec70d0bfa1c12305c211094917fe238832e8bfb1c0c1b5870e8bf70f042c1c46f07c516063e3838d0f7d153e1c68b1e8a9b083c3b0454188421292293c0f30d291346236810e85eb039417a44af89a212ba1bac0eb06e90b96172858089d30a142a642838506153a1dcc0e7077101de25f8076853b103c14e438182fa160a1bcc2d90a8108fe00e823e85ef0dfc27440ef86f203ba02ac38105ed011623b804480a3014402a44b78422129a227c4b7089d133e2588526869312ec1a4446180c21182091c4b3024507c60f884ce8b8b12c45df432989220ca2179c34105e516ee2378514889f088422745b988ce0fa22d9c3c3080e0f322d8c1a3016d04a608981288af30e7c07e44c98af2132455c45ab86fe0c5a2c3c3ef0f95160613f84f6845b0814116457f88f60f8a2bec05d01c61dfa2bdc38100a7) (ReplayFast.packedGroup 6 0x15c017c12d135225e40178439087613cc233822d135e045c05b81f90c1a17dc1088628805f04b44da82d9128225e44d4801d004226ec1ea86770ce6037c06b84990816102423384810baa192c1168049006600bc17a89ae802704b4009805713760f5433540138026015e1ec866a809325e402d805d12aa257c04c807e802704b44bc804912be01fc009805b12aa025c4d64013825a01244af802303ee25e44da8057095226e41b480e70025015e09680490b06257a024c12d094201644dc84a9135225e44d781f902fa038c02e89b505b22504250801d00ae09c407585430a8e304c5fa8baf0a6230640608079043601240648081045e04144c54057935225e44d781f900ae0a0413b866f136e26c41a1825e80af183c2d885e0802726d412782d912f2031c27d85011826004c02b405992f2038c4da824f05b20da41cb85630ac2304c1d2805784760adc1388277057e09744d8403f88ee00ae22c845d025a08b405b800909e6181433986810c460f6410a89ae8013008c09683f30876002400a802107b2180c33c82150c3d00864d483f5137500564e083f513dd002609689e512da26d406881b70c05000602c80010012117423e822c801300ac010800900e2142c0158021001201c419c83e90002016400a402b8002016401f802b015900fe02c8001007e123c01a836d08f6015c233822d040a08a40ef866e80af0fa423581c3045616ec337403f86ee03ec015c45b08ca11a41f48015825608b2004c3d30126002400a8021048a0d9c4b6824f05b224e41868239047a150c13083a50aba25a2010c0590041005602c847b06460054010c02d0cdd005612284db09361204327400980020164004897b138e25844e58369005500260008059001200ac00a894b12760da44a7401580b20004015801514120084115822d00fe07c4234845d0d0e0cbc1c6834b0cd100860df89da802b01640008093004200ac23d8015078a0b441f4840b038e08ac26385bb07b616f2015c02b045608b403f81f108d202b432e402b88fa06fc0e383e70dba0ad423280ad0ad61972010c093049e0b64000805907a60fac12782d907a600842a882b907e6005612782d907a611ec11c854917be0054115822d00fe11a4233832f0afe028c04f8249086d008612782d90abd00560da81c7025225e41b489b880130f4c049895d12e625b41b482df049e00540bf817312ea258c1f5897312da25741b48939057e0b0c162896f12d21124004825d0556197200ac96d049e257407382df06d224e41e9803f12de005415e82b7057e0b14004870512d1005616f855f0aa10026237896d12720afc162896904ba098431083930609000602c83d30126007400a818b0b060dd400080ed0042257449c896112e625b41b4817d05be093c01f896f00120de415e82b712ea0fcc15f82c50df625a4151825c801305f41b481f90aaa154c009851d09fa306c1dc80c5005600241c0403f803a013401f40018316160c1ba8001005a091405f80571286271c074803509360dec021830104c201d44e440e9938e250c23784bb0c42120412f83ad01d2270a02bc02d048a11bc1e9817d03f224ec4c2805709761884240825f075a2604074c2c909d2125a02bc985049e0b64016801d006a126c1b6837b06fa0cd41a880430602041c11c898712ee152c02b40bf805a091400080bf006a126c1bd804301720c0413084e90c1d02fe122846f097618841bb848104be03ec1d6846909d202dc307402d806e0e82010c18b0ace160c1ba80e907a600740108a09129e26244e582d903f205f40168543182615d45fa8c19092a02fc02489a70192033c4cc818312b500b6504824f05b208e2010c0e908de0f4c16f8021130a271c0fc817d005a08e4118824b04e227cc2ff825e805b271c4a582df003a150c60985751832125402589a50276274a010c3d3047e150c5fa8021005a24ec0fc805d0771008611f854703222ebc16f80e912f601741b48263004208541cb402d87a608fc60982df01d200740be802d1832012c026897d130e04d419683e686eb0f4c4a389e512fe27041ba8967005a27aa2c1c0b900450dd64f2894708de0dd425d862106aa120412f83ad09d227841648497858a18fa1bac9e5128e000401a83a109360dec1228043060209844f3807589d20b0c31f402d81c6017412782d906d20dd411f84970a86151c5fa83a5175e0ee406182b700f2054c0aa802d006201d22b3c46f0002120c24c849b097612e416980350172160c011850a895f1bbc2ee419b829605c40cf418b88de078c0c7401580b20f4c04986870ace005422b86270256013c31d820f13ca27044d782d9049e1bdc2b240158ace016434383d3002a024a08bc0b903350056303804f0c7608444f2824f05b227044a382390a8615240c58bdf0aca26bc0988135134212bc00a8111022d159e02c86870ace11f40c745678c0e156c1c8863a8ab708444eb4391817209440cb8391093205ba0c7c12b07d2119c0e540598cde14a40f485ea804325ec4e5823f00420ee2028c55b128a014402c818f1299156e025804d009227540c7898c8a1f176433e81510c490aae15580fc884f250c4ce816713790aae1bb824506f60c1413082aa81271c04049866e82bf07e44f14093930627144fd809308de057c29484830932126c25d84b905a2)) (q (ReplayFast.packedGroup 6 0x26038805b014600040028019058210ec01580090da9016e0008071000a013c0cf840d003202b402d80b7097211742338576815b00040388005009e067c20682c103ca0f9400c812d045601d409d8519048e01a408280ad0c6616dc2cf850501e2254a056c0e9015e0f644e289a3015a2562057c9a913362554056c1650a0a169203ac001000a006409685290cee26b41ec89d8809f000400280710032013c12880ad00ea0812038c0510001006600c8051882a1b4200cc12d027a050400c817907ca181c313867701460944038863a803300640cf840d079a119c22c80510ad6089409686070c76189c33b80718412145a028c0b700e208aa00cc251040a056c2f940058002001405f83e50032014410f822d08ba14542f94051817e0f9411585f3099e14a4123813f00520a9c18540318a7e137200cc001000a02fc1f285f3000207fc0028031017e02bc10f80b103ee04b416084cf048e01fc02880c70baa035c00c89d113a626f44be89ab12c60b640bd811301c6093200cc01900020b040c48163031a03144bd89c712c20fc407182d9042d035e4a1894b129224ec4a289411272044c16c80e302e9031e06b80c701d325241ec894081af27441ec89aa818f006406283d507b226a44da897912be26ec0b1817305b2038c21a843d0dcd031600c89fb138a260c4d9896b02f6044c0b180e300ba175c0ab84330a360acc27e80c6817f07fc05140b1800a0f94057821f0bbd02be0188005045608b403ac02b08ba145433b4031800a0004018809703fe028c1f28075015e03042f940af8146087c31d85c90a5204c401740978a4a025c23a822c80eb0f04160813302720ffc102845d02b61ae410f863a80e314a42f9403180020014117822b078211d41f1826b044a0f942f98529048e1c2c19c8204805f109c017893f02c22512017c16302ca267a002c001058202fc038802f0b1a181c33f863b0172008c31380d7041225fc4e0894713ca273c4b3815302a2055402582d9049e038c02e8005037a1dfc15884fd0062030a02dc63b0c0e19dc09680af007f035c10483d9135d00be0008071017e00bc02d812d0c6602e430680d707b200fc4d7405b817e030425880b101721832017c00100e2016c017846d099e14a426885c5018a0f041f4813102f202e40d38074818b04b4062880d07b22002062c0b90c3d00be00080710582030421d802b018a12e4206844c80570004160843b025a1bfc015802e818b10ec33a86790c0619cc20f821113dd030616085fb086e103425c80c480b7000403882c103ee016c06080d7001217ec062840d086d002600082c1001200ac017867281af27140af8982805f0f6401740c5878211bc1f4869d0a4503060fb805b016317142688529099e11b40fb8329058205e40d380750262149421a840d08aa0eb418e83c90142010c18040a1859e0e142f240758652051409683df063901c603a8071018202e402d84710902120c05880d680b70ca41608499093612ec25884b902de00d421b80fd0bf604b402d86090d0a17743408209031a028202dc20f00b603142e885d50a9e173a02dc50f0cea016c33e40c5841e063422f8b550cca0e3432c40c180e202e419482c10c46030424c849b097612c425c816f006a186c31484370c4a171c07e84ad0bd103060ff80710172171c060840d0c4a063405c85f7004603140f980d7808600a2062c48304f611bc09640c1817217dc0608529090618a42378211025a145c30f4071817202fc30680bf058218d42fc81ff0b9205440628499081a01c446282150c7a11b42e28435078204e41f440c58b920b0431a80c5096212e431e863905a613e2062c2c10c6a17240a88071018307cc09f802907da0a9c1e840718c6a14a4241863d08de08540388632817f02e40ff825080eb0b0433f8607009e18ec0ff85db00ea04b409983ff0d0602e40c68627041202860a88b2e80eb013c30380a10cee0f042b9404f809e0e4200acb1707b22d62000c001002a01d433740a18c76028410480af8172189a050c517027e0282056c21f032e0942051c251044902860b586f10bb5025e22e85b880eb01d425c8097048e07cc0138483091202bc22e846f014202ac11680b7025a035430085b5013a187204bc0750b2200a203ac075099e025c294409988e20d7c240849b085101d62388074810310c40404075865201d404c84830932126c25d82d301be00d403c80fd010214541158099090602e401183290976126c01a849905a6037c04fc50b0d71026603a8097816207a4014809386b2179203ac51504560ca42408583093612ec01a8330802b000400a866f0c2e11cc30a81e30932124c24d84bb090e0b4c01a80df01fa01d403c808180f6192404086850cce19f4359865a810319c4330866d06d6194a03dc6750cc619cc33c865506d6192a03cc2cd0552138a03ac12b06e101c621d805b88462d0202cc2d70451015e099851280272d0c1ec8b0e800300040098015802a19ba024c4a1036a271c4e089cd05b2071c2548961139601740718369072e065403d403f935207e44bc401589621852000c013000200fc02486770cf2187c0ef82290c66083c4f286170872005433986150932037a024c03f0026000404983d50cde19c430e81df045218c410789ef0c2e10e201fc2d700270004049803f0026) (ReplayFast.packedGroup 6 0x14a4241812b0932126c25d84b900460b4401a809e8043008427785f88043012c1048608802f0f4c00783e50002007c31380210c0e005c1f38637005a09442ed80a30c760824229867f02a200465258011008e2cec0208b38805b0464212802b826a05aa00bc001003e003c01083e5002e130c33740178046181c313801704a2176c051863b041200ac341819f031a2b145978b5114a62d4c54f814f029a0b641278047002215f2015c41b017610b433f868702a207ec283860a80430f9431381d7034204ac21283e70dba05240a385db08360f140c381150cfe05a40a881c10a3d00760cb81ff0cdd003e000800f0be5004e57280871541003e2888013005600840f9802f001e00740e8400f80fe01a4082800f0456133c016858f00620a140498598805b007c026802c801f01a403f800f0bca1ac401f8049009b02140468a908093168c1088592807f2a4c26680850b1d003e0078a1314ee29c453a8a69008e00440be80e1050a0b6427f402f8a22177a016c3c314d1008601580130a2214a4016822b0042183431e85f9042a2b22010c02b0a2214a401680230026007c010846f090600bc24d84bb0d4a042c03484e50922163a010c511005614a4115802d0026007c0968149028e17b401f819902420b0421d80210092012c25786288097083c10885f680932b2c1ec8aba807f00ac29485110bda08ac0098439009217c2015c0130a22002c239861503c6185c006802b031e126424d84bb09620b4c01a80df01fa00fc02580490c3e19e4339820f09c1012e32d86250d0a199c1c6820f15a101261f785f508422b0c5698ad514662b640be821305b2011c37a403f8c7a18e4319862f0c5a10841c68ada8027004c123851103e600b400f803f048e14440f9802d045211cc30b82dd031e17c41b185ed07de178201fc02308e200be243848306c20d7424d80a9021202ca016c2ed0057003422b40138026007406a806d048a1ac401685fe803b14440c94019850a13da009c511020a01a400985e5003201fc00dc34305b900661a1801f003a023c041401380d2006c267801d003200ac2df85ad05ba01fc2d4822b0422004a015c4df011602440f68a7f03c601fa00ec4cf0b1e168c16e84430b2608ac2cb82110999006e03485a7006200f4142801b069a166200dc019050a006c1a6862a803703c450a8a7f008e00440f1804107a60f640968a7a8033077c0f7807f0a65003e2518a7d001e298a009c4cb1502299c007c0870b1d0036294805880130f5c1ec84a5010e2a9a002c01716162aec5218b1d15362c6c57c8111008e004402e8285049e003a001c52908de15ac1b84001802600240028001058200640ef84730c2a2f3c0f186170932126c25d84b1090e00d407e82d7005e01ec16081ff01fa00bc00a83050452000c21a81790036012400e83d5030a27145a28b31149a2d0c099843f009a003457f401d96662b0c5288b4716922d2c0bb80e50096007416c827d088a0b0c150401b81fa0b0428783ef005600e4210801a807318a40a88680805f138c12982ce80570b042e5801504a6028200dc02b003628cc0b18ac6805718640a88658803708a400d860d0c4618a430d838d0bd1006e0fc890c802b175c2ec85dd0ba2173c1b585cc800703f421a814900f20c1403d80d100421a840018015003600741ec82d9157e291c5958b290096058c07386ca80372c9456a8a5b17162e1c00d804b02c6039c16d86ca8007008406883d707aa000c55e402180420f5c1ea8b0c8033000400981ff00120014160867f0cee176c01c802f009e189c0a880ad0056103401f843b0966115400c81e1027e2e541e8404f85ae0012017c001002607fc2ed82c10cfe001416b862702a2013c0178131137d013e09c80568093270409986f0807f189c31d844d09661a1c1148423041e2d0201cc001002607fc2ed82c10cfe001410e81dd0c4e05444df8001002607fc2ed82c10cfe001410e862702a2002433b803f026600e421a8683083a2ccc5288167160100e60ee840d098200e41e683d108aa11e41108467172a090404d81cc807f000400981ff0bb60b0433f8005043a189c0a881dd001200ac26082bb08760884121402b801219dc00082c10cfe10d4341841d004300845a340138012001400082c10026077c10e819d032e19fc33b8627086a1a0c2ed8151083a27345a3813700430f6458840138012001400082c10056163433f86770c7600fc21e840d0332176c01083cd08ce081431381510026012409b814100310126056897b128627141ea82d9139a0dcc21d89c9009209f402682c3041a082c1504021800200140158009007e06642ed8677058219fc097813d015a054431381a508761a1c068842300420f645024013938e04dc009403f80a2067a015c6150c2e1264368819e80332c241ec8b34801300143098000800b000416080050012006409e813707fe00fa00cc3c1023600ac027819f00320ffc0978096809f0f0416080b9043e08b422e819d0d7100ae1e0802b0236094201fc52507ce11d421b402b8782089408d8019833e0ffc0b6813b0182181c31d855b0d0d00260028001058204b400c8071009e016c051800900ea04ec01580e9015a02bc0b285c30b8e00fc2e440af93460f644cd40ad938a0f644d4402b8146187c30186330ce617540a882091381))) (q (q (ReplayFast.packedGroup 6 0xc24201409b841207f202dc20f04121ab202cc05900b5012613e804881330104355409783e6088a04ac22502d901c60328070812711bc240409181221f6c21187e08123107c21087d8811f1f7c3f2841d0fc5004e00989d6811b0d44243408b817a03c410480d3072a07f2044c2530a55021e2c480f903f90216112810e810708245b384d5046d02063cb85870fa101f60f386d880f7119c0d840798342076403e407782320bc2028c08900a101d6184825680e30d141d7405381e206345708ae307ea2b72026c04d00a6084410a869080df0004510406d80d62f0a02ec54d0f01016e39b878304121d8a02cc0590e4608543a140598422083c38b4057864a0c7c2354053809a1a4c34b404d809a1a3a028cae7131e022c54b404f87f214ea026c68b0d19003600683a080971cb43aa82090ef1012613f856e808f0c242b84043881a0474370404180ce1b1201fc1d3046500f603080da802b104c00a403b83ae2f0a01cc41109cd00ce0a88033149e289c15880bd0c4500d626484de803b0d4c1d84015870a195a005c38300a5001e28184b68003002c000865d048a193a002c24500d60df406c4001801600542de8001000a146400e80210956094400380670c9d008635283870c9d007600585f2802b002c00a800b00021684002866901e60324083801d056219340108aad0be60f9431381510bb600b620b84e6804302f428c8626803b032455b80bd007a189c1f2806880030004010800b005a0a6c00e8309007617ca016c01d00420d6c005802d077a0954337402d803a00841ad802d06260e8a010c00b003a00b41c385bd093a008432682450cba001433480010c8609bc18082e905a20d1433f82b115ae2e3452e828d019e080c1898a8e805b002c010864d003a091432e80050cd2000401680350c860ba4184834500c60ebc18a85bd04ba0b0433f82b115ae2e3452e8299019a281c0528af6806b002c01a801c802b005433f40358cde0954179402d86020a6c1794021803a002c18483450a8a095c0328706803b002c327401580160a92006c48f0851002e0028001001609bc0ea8591069a010c26784990926126c21c8099006a037c00a81f3001900561638309062a0954040400d8002002c137834d099e010c25e8005001a12642c8843901be075400a81e305c200740b7813b02e100760358109003a170200ac001001619ec137400d897a11c4006800e8017001423785bb001600340078483000a002c2dd846f001a042c06a800f17560d0c296400f89361a92006c35100c61204243849b03d6003c06d400b88de17f42dd800108de0014005824506860c242678481090e178c24d82e7004201fa005c5bb0002002c0f182dd0256003419381c88017002c01485bb000211bc0028329005a005425c809509060c7c19081e9024608ac01c8301081e11341ee846b0172069a01cc3fd08aa0ed420883e1076d00560358029021211bc18385e507ca05e40f4825f0a52120c0a582c90932126c08c82d109b6005400ec01d0b5d00b62dd846f001600a401685e4805f12640b8402d83d2120c24c84b9033604640cf402188de06840ed800d039a0c9c5d2401d8452128c26680390042012c306401186c617ba007c06f014e0362005c26d0001001601b8005001600bc2ed800f00221b34170401185f6193405d867f0c4e054419b865d05621b34313863b0d0e08a41078b3a801f176c17d864d017619fc08085bd006614643138151144e02f4007400b8016176c00e80108017002c008821d0c4e00b410382eb06561a1c08085bd0d060fcc0a8841f086e2b0c52880bd019e033432e8a8b15be0914081402d802204042de800b043a189c002802d089e13b4110842f0cba19fc05e81ce805b0044005821d0c4e0cac341868707e6054420f843711ad00460058011005a0162017c66f098617ca016c00b034a189c0008005054a19fc01682650cde0f7408d402d8c761a0c2ed819f031a054445f401180160a9431d84570c4e0bac33f86830d0e10dc20f820f1219003e19b865c80170a943418005000209b433786950236176c016863b033e0634007863b0cfe181c3418687086e08ac20f821116ad001633b800b000a1a0c33782c10cfe10d420e8265002200b600485f280231a1c303863b0456084448640058016000413782a505f6193417e8607066e197433b867f000a0ac40ce863b002200b4343822b087608442118b6c805b0d1c37c839d008a0e0c1b7826107460412008c2fd097e1034225800f808a193a005c0030be5001617e834700ee0ed424e83030875000e00f866e8003003c00280030002002c008866f001e001400fc1d703420e62008c1d702f2185430b85290932126c25d8439006a037c07e808103aa138a002c003001e0f940968009044a0014313860d0c3e07a429486290096145a002c00f0012000c000801f000a00b431d400987ca13d2002c003025a003c1f280230002007c1178225002200b43038209007e079c2d0802f000a00241ec8687154e021c57582eb021500be017800e807f003c001812d0002007c0a3802f823a19ba016c12d03d2051c0a48119033e005e25c850c8023003c1f2822f044a000c0968001003e19dc30181e90412051c0a48011023217540cf8151097219cc1cd84828007003c1f280010016005c0f4846f0006) (ReplayFast.packedGroup 6 0xfc2c540178346002432240138026005c08c826d000a00ac0654017801200140f48017002600140f3805708f60d0413680eb008d004e00281e700520264009838301b6004c00281e900ce190c12f801300ce024400483e5044e012c137808c80270024048800503d2004c1f28050802700140f38029015a004c04c84d904bd004e048800503ce07a40048013015a024404c800900320f94113826f00de02341d9803100b502b600281e7005202440968005035605140048043033d004e34c80130f361dd43ce87990d8203c405640ab87ca033a048c091015600b412e4091812200140f48009002f0f9400b40918132015c002809109b102ae04c80e300af00140f487a8804b015c012401984de006204cc00503ce00a404c8041014b002400281e903ce0f94113804f005d026600281e90012079c1f2833d06ca1e5c113804b04be0302048c1a9008d0236083808d13c20a145b0408d852209dc4f1408789ae2cfa028c431044e014202cc76102a21baa028c04f010d009e01380de809b118c3d4400587ca00141a4804c809312ec0874017886e005a002c3e50009005e113867f0bb6189c3438683009e117a002c0050012005c011849d01be139c04c864f02f2016411380aa807b0e24011c03d0d49005e00280170712001401e800500121a9200bc023002e0014024844100c2119c06d8091086d012601180050012003c286402788620fec08f4023800a009c03e806100a2012401180b4809304840244051800a009c1a7807d00a2012602487a880a3018c12c402780120084002c3e5000a009c212845d011a009c08c82d50012089c02880b0810f020405c4051804e010e20584e6804f0014013805108a2010c066405588ce03fa028c005004e002411380a500a2021c0bc80af011e013c218890c80a3014402a40cf844e02c602780010cfe10dc05840a5800a009c0288009044e021c0678179023a06b423380a5009e03ec218808f121903ee12d8650819b001401380510f5102ee3b087d10f021f5436987ca810f009c00284510cdd01461ab80508097012c36b820f04221c4a028c065010d009e01380510df902ae46281150f4d014601383510009009e013811d00a21ea2013c00900a2089c00280ab020a009c0848147025a02ec02780fb05f20ab43d6815d019903ee0d68027028e052c09684670de6117407d844902b10426002810500a2002406787a8820b06b42338051020a06b423380510012089c02787a9014a1ebc3c88109015e1eb404784311682176c0a8862682130bfc3d08b0514ae2cf40b286e4815706b423380510156041637987a8819b000405840ab800a06cc0558009033e052a052c40701fd01460048227000a01940d7846908ba02940278050814b0d7418b849b0909014608480a4803b0d140d7846708d2024418b4005800a075400e402f821a00ba026c009044e013c028401d809a047400e87a880a300045af404d803a0442017c10b111500761f2801d00120474000822700b22d7a00ec005001206b4234845d009a0074028837f05ee00bc08283bf05361b3a00ec1ad08ce11742348005001201441bf82f7020a00740cf814b02860a7c18c812d09320b4435c4051975a06b4026845d08d2008c12285e2809b0d04002c02907ca0012009c7750e5208443ce40058012041411380cd000a008c0098051009a16542c783a70b35004e0098009044e04142b680cc81832d8c4f4829116dd021e06081ae8027002408683e5014200a40668005004604341d0808700260b2c278861b095a18a2043c5930b3a168c2ca858f010e166a066c02309220134266858e819711ec1b840098012077c001800880af015c00c40258246009414c828d052627d2037c557050615a408b4031806214f413c80cb00de04940668a72824b2a0c13c8a84808f12340234123804a048c14782871419048e4fc829516fd0486090838f04b10096012812305120a2c507412394160a445c84121870e0e2412c411f8872037a012cb8116fa0a5c4fb40198032009208bc28304e904563a881510dc503ce361869b0f4a03cc449411380d606ba088c06b0365043e237849e80e30e1403840cf823a079c013814b019e067a06cc4b309160362044c11d0111042e08586110a4e1df2085c6bb0d1203dc363410796d227b413c8b64820711ac187825a820310d413240fd84aa0bba07dc261055d03b618486ce81d711a4367407d823a01f200cc01909d227c414489fc815f047405740e5897e0392074c3cf07a211945dd40e78332104436f409f867e097404f4047878a011a043c215094e02f404340e5881e30ca071c33f013d03861c3838e81b3103c5c9403f831a00fa06bc4350249034e06984cf0c8503560328bc281a719041a1879681070634041403b80ce00ea053c4b5014d034626983aa819f047c20a86e0818f103c17140c584f22bd2060c4690b5502fe08e85b28093019c18d8469035d00761bf801c804b01245068025170902e60478b7280930b940248a02816f09541ac84810932126c20040b388b2116c1ac83a881632dcc5b583f5167d02be209852281430f94114405b8142016c35b4091893a03fa047c091011d02b61348540815302f404d4075868601d204dc209098a026a053c477073a0212052c4cd0b790286093805b80b61afc10a86a8813f)) (q (ReplayFast.packedGroup 6 0x6c2f9401386ba17ba007c26f01d9002e3538068801300042f940078d6a001624d86ae800702cc05b400187ca0004004800303d2043c0248097174a12c41a180070342003c08940038006002c002806300fa1ea2002c00b000a019432740058016079c1dd87a90016079c21583bb001200040038087012a0074002400b800e13ac0098001001614bc3d440138012000400380950016002400b87a880170104000800b0a5e0024043806e8017021c004800b008201ba005c001017e02bc0208032800b1b243e886eb00861f143c087610e6a03d404140018012001400081e9069200f40058007008e002c009800103d20062009c00103d211c42b58349000a0e140c082c70932138a005c5e700030f940058001009a001a000c005000203640098009071204040114013800a00041c480090026008a005c0410003000400380150016075c0028047005e0bc200ac005002a19ba005c001000e075c00f800b007e01aa005c0010015007e00f8001000e01dc0478431000a0b1c00a808100862d3200fc001000e075c0028409008e006424681a1004e1482005c00703ae0142000c00b0072002c01087a9003e00943d48009023a000405186070bb6189c03c863a804b002c010c04f0009002e002802d000a002c038804d0016001403887a900e2002400bc11d0ea6028c30385db0c76067c10486f08017005c005806d0042007c005c02500161ea2012c00b0043002400282c7008a014a005c009000a047404480150015005e0f381d70916001400480170356047409d80210966031c053829d021a00d2010c02900421ea200bc017004a1ea2014c0130201009600b800903ce075c022802181de01ba00bc005002a02240f381d7001211dc00586f305f6119413783650d9d002e00580a7021a0cf4079400b86ca16cc080400587ca0024018800b000a005c23080210692003c30a40218062002c0028017003e00ec3d4400b8bce005c018800b02321b6c327400b806214a4005811d00b21ea2005c00b002e00c436c80090041002e245802b002e0e0c00580850342007c230803b04c21064132804b088e034c01483c7004900ae00b8031001200ac02a8005008e11fc0078483004101560188529002e01540308017001200ac01040558062005c0d780db093a015202cc041002d013600f87a88057005c018834908c6193a00bc3e5006200ac002804d048a005a01fc03f000900660368004802f005c00c803100560014023806a803300c40158050802f00c40158005002e0d0416e866f023a095407440178062005c0bc818109361af200bc017006200ac0028009003e006200bc0310056001406a8009017e027c12e826f07420c0401485ff002d006600c805d0fa901465e180048057002402d80770056179c018805b0c9e10ac02f811900ee002402c820100a1016e018852909d600cc02d85e70c9d016e01882c10cde01661a1826680a70204039404380b21f32019c67f0b7a189c2ed864d00661972018c3e50086075c018404383d2010c02981d7000e079c004805b0042039c080405b83d2014c08c81d703ce002402d808b0361016e02181e900a600e40eb800708ee079c00484670236019c03740438086014e1f2805b00a500d619e8365006a1b0a029c1e900a61ea40eb800903d2001c0f380ef00f6022e02f805080f707a40eb800903ce022c086807f025a0232029c1e700a602440358053023a01ec3794091823a1bcc233846505de075c003847703ce03f413781f506221b3a029c11d0b66002404581e7021a07a40cf8052811b028c2de8627013a181a045c1d7010f001c042c009014d019e25a806680f30824043406f8f02042c0374073821a042c44c406f8f6a1b243b080a90e69019e11280d680a716f42d0863b0bb619fc341843500a5016e0eb800703ce07a400480a305d6008202bc1a9020501462de85a10c4e181c31d808b0cb9013e24584b3018d0136023806c80970bf437c402f809604bc072802f00d9012e0d0800908fe02840e540478012028403c403f801208a403c4031800e0024015402f801200f2015c39f08ee15e424d8084803b019400e4013881215ea003c02b001200140f483e5000e013c113811d0002021c2ed4007800a07a43ea80050026001c0f4804c800f00140f48735006200bc00283e5002607a43b086c901e2026c00380bd071607143da4031800a079c0f4869e805f002400281e90c75004e004800503d20f94018804f0026079c023802f0f9200fc01c86e8805f00140f487c50096011c004800503d20f94018804f044e079c01780510e6a03dc11a85350b0a14e410c853701f2032404d800703f606e4253860b037603741c58073018613ec3768565084614242c04051800a07a40f385a0809700140f483e50ec1011e004800503d21e0201fc7730d461cec07b84c516cd00c600281e900120f9402780a5000a07a4018833b01c21ea2018c031000a07a400483e503ce1f143c082270f461a7c07b80d10f52241417483410f2d00c60528013080a1234002800903ce003c5c9402b8072004a00cc7cd0f461f2c3ea83f70f69005e086810b0f2e09cc2ac828b0189004e0048013000a07a40554013817e002400281e900260064218808f002e089c027890c8033004c004800503d20f9402187d10faa02ec3b086eb0f02) (q (ReplayFast.packedGroup 2 0xc1a1800b000a0974267800c800b0014323400d86120d0c00a8471001e003403f8332801b00441c2800c802311c41aa400f88e2004a005c471002200041a18443006e002a001c0170cbe000c2388343002a003a00bc65f00ea000c238834308862e9404983c10932124c25d80070796015c00540158002) (ReplayFast.packedGroup 0 0x300021792001c009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19892 : (runProg 6 (evenMask 217) (s19892,get4 s19892 0) p19892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h94 h107 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s19892 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u58 Z5977 58),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6866,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R (R Z2770 u85 85) u101 101),(R u69 (R Z4348 u50 50) 69)⟩,⟨⟨Z546,(R Z6292 u77 77),Z546,Z546⟩,⟨Z1826,Z7073,Z1826,Z1826⟩,(R (R Z3118 u116 116) u122 122),(R u69 Z4720 69)⟩,⟨⟨Z800,(R Z6580 u101 101),Z800,Z800⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7511 u85 85),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3449,(R (R Z5371 u26 26) u60 60)⟩,⟨⟨(R u7 Z1146 7),(R Z6771 u77 77),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2388 126),(R Z7813 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3868,(R (R Z5641 u50 50) u60 60)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z6040 u70 70) u77 77),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1586,(R (R Z6899 u70 70) u116 116),Z1586,Z1586⟩,Z2830,Z4405⟩,⟨⟨Z581,Z6360,Z581,Z581⟩,⟨Z1851,(R Z7248 u28 28),Z1851,Z1851⟩,Z3211,Z4895⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z6656 u101 101),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R u107 Z2220 107),(R Z7612 u101 101),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3545,Z5435⟩,⟨⟨(R u121 Z1265 121),Z6797,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2451 u79 79) u103 103),(R u69 (R Z4044 u60 60) 69),(R Z5736 u60 60)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6108 u77 77),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1653 u94 94),(R Z6950 u70 70),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2885,(R u69 (R Z4476 u42 42) 69)⟩,⟨⟨(R Z620 u5 5),(R Z6452 u85 85),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1925,(R (R Z7334 u77 77) u85 85),Z1925,Z1925⟩,(R u126 Z3305 126),(R Z5000 u60 60)⟩,⟨⟨(R u84 Z1013 84),(R Z6718 u70 70),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u107 Z2270 107),(R Z7659 u85 85),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3642,Z5513⟩,⟨⟨Z1375,(R Z6820 u85 85),Z1375,Z1375⟩,(R u121 Z2535 121),(R u69 (R Z4192 u26 26) 69),Z5834⟩⟩,⟨⟨⟨Z478,Z6232,Z478,Z478⟩,⟨(R (R Z1763 u66 66) u97 97),Z7038,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u121 Z2959 121),(R u69 (R Z4652 u50 50) 69)⟩,⟨⟨(R u7 Z713 7),(R Z6512 u101 101),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1996 7),(R Z7438 u101 101),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375,Z5260⟩,⟨⟨Z1077,(R Z6752 u85 85),Z1077,Z1077⟩,⟨Z2287,Z7769,Z2287,Z2287⟩,Z3752,(R (R Z5575 u50 50) u60 60)⟩,⟨⟨(R u84 Z1428 84),Z6848,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2658,(R u69 (R Z4268 u26 26) 69),(R Z5869 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5992 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1554,(R Z6871 u101 101),Z1554,Z1554⟩,(R u126 Z2806 126),(R u69 Z4368 69)⟩,⟨⟨Z553,(R Z6312 u28 28),Z553,Z553⟩,⟨Z1830,Z7078,Z1830,Z1830⟩,(R (R Z3123 u116 116) u122 122),(R Z4745 u50 50)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z6592,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7568 u28 28) u85 85),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3472,(R (R Z5413 u26 26) u60 60)⟩,⟨⟨Z1184,(R Z6776 u77 77),Z1184,Z1184⟩,⟨(R u126 Z2394 126),(R Z7828 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3882,Z5647⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z6056 u70 70) u85 85),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R (R Z6922 u28 28) u70 70) u77 77),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,Z2852,(R u69 Z4420 69)⟩,⟨⟨Z585,(R Z6404 u85 85),Z585,Z585⟩,⟨Z1862,Z7262,Z1862,Z1862⟩,Z3257,Z4953⟩,⟨⟨Z943,(R Z6672 u101 101),Z943,Z943⟩,⟨(R u107 Z2225 107),Z7626,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3589,(R Z5452 u60 60)⟩,⟨⟨Z1317,(R Z6806 u85 85),Z1317,Z1317⟩,Z2463,(R u69 Z4064 69),(R (R (R Z5777 u42 42) u50 50) u60 60)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6176,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1658 u94 94),(R (R (R Z6972 u28 28) u70 70) u85 85),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2914,(R u69 (R Z4532 u50 50) 69)⟩,⟨⟨Z652,(R Z6464 u85 85),Z652,Z652⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z7353 u28 28) u77 77),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,Z3320,(R (R Z5045 u50 50) u60 60)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6724 u70 70),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u107 Z2274 107),(R (R Z7677 u85 85) u101 101),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3649,Z5524⟩,⟨⟨Z1388,(R Z6824 u85 85),Z1388,Z1388⟩,Z2596,(R u69 Z4204 69),(R Z5852 u60 60)⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),(R (R (R u58 Z6245 58) u77 77) u85 85),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R Z1790 u43 43),(R Z7053 u77 77),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2963 121),(R u69 (R Z4668 u60 60) 69)⟩,⟨⟨(R u7 Z722 7),(R Z6528 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2041,(R Z7450 u28 28),Z2041,Z2041⟩,Z3386,(R Z5299 u50 50)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6756,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2310,(R Z7780 u116 116),Z2310,Z2310⟩,Z3757,Z5580⟩,⟨⟨(R u84 Z1435 84),Z6852,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2663 u116 116),(R u69 (R Z4288 u26 26) 69),(R u58 Z5902 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6008 u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1560,(R Z6884 u70 70),Z1560,Z1560⟩,(R u126 Z2813 126),Z4377⟩,⟨⟨Z564,(R Z6328 u101 101),Z564,Z564⟩,⟨Z1834,(R Z7173 u77 77),Z1834,Z1834⟩,(R u126 (R u121 Z3157 121) 126),Z4813⟩,⟨⟨(R u1 Z817 1),(R Z6608 u101 101),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2177,(R Z7577 u85 85),Z2177,Z2177⟩,Z3501,Z5420⟩,⟨⟨(R Z1203 u20 20),Z6785,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2415,(R Z7844 u116 116),Z2415,Z2415⟩,(R u69 (R Z3988 u26 26) 69),(R (R Z5670 u42 42) u60 60)⟩⟩,⟨⟨⟨Z265,(R Z6068 u70 70),Z265,Z265⟩,⟨Z1614,(R (R Z6928 u70 70) u77 77),Z1614,Z1614⟩,(R Z2872 u103 103),(R u69 (R Z4448 u50 50) 69)⟩,⟨⟨Z592,Z6424,Z592,Z592⟩,⟨Z1879,(R Z7298 u77 77),Z1879,Z1879⟩,(R u126 Z3291 126),Z4968⟩,⟨⟨(R u84 Z998 84),Z6700,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u107 Z2237 107),(R Z7636 u85 85),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3610,Z5487⟩,⟨⟨(R (R Z1339 u94 94) u122 122),Z6810,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2489,(R u69 Z4092 69),Z5819⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6196 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1749,(R (R Z6981 u70 70) u85 85),Z1749,Z1749⟩,Z2928,(R u69 Z4624 69)⟩,⟨⟨Z663,(R Z6480 u85 85),Z663,Z663⟩,⟨(R u7 Z1981 7),(R Z7367 u77 77),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3333,Z5222⟩,⟨⟨Z1032,(R Z6732 u77 77),Z1032,Z1032⟩,⟨(R u107 Z2278 107),Z7698,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3665,(R (R Z5545 u42 42) u50 50)⟩,⟨⟨Z1392,Z6832,Z1392,Z1392⟩,(R (R Z2612 u116 116) u122 122),(R u69 Z4228 69),(R (R Z5860 u50 50) u60 60)⟩⟩,⟨⟨⟨Z493,(R (R u58 Z6257 58) u77 77),Z493,Z493⟩,⟨Z1818,(R Z7059 u77 77),Z1818,Z1818⟩,(R u121 (R u107 Z3047 107) 121),(R u69 (R Z4692 u50 50) 69)⟩,⟨⟨Z770,(R (R Z6548 u28 28) u101 101),Z770,Z770⟩,⟨Z2052,Z7461,Z2052,Z2052⟩,Z3425,Z5306⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),Z6760,(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨(R (R Z2345 u77 77) u101 101),Z7795,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3803,Z5585⟩,⟨⟨Z1439,Z6856,Z1439,Z1439⟩,(R (R (R Z2688 u20 20) u50 50) u60 60),(R u69 (R Z4304 u26 26) 69),(R u58 Z5926 58)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6024 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1569,(R Z6892 u70 70),Z1569,Z1569⟩,Z2821,(R u69 Z4392 69)⟩,⟨⟨Z576,(R (R u58 Z6341 58) u116 116),Z576,Z576⟩,⟨Z1838,Z7198,Z1838,Z1838⟩,(R u126 Z3201 126),(R Z4847 u60 60)⟩,⟨⟨(R u84 Z901 84),Z6640,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z2186 u122 122),(R Z7588 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3519,Z5427⟩,⟨⟨(R u84 Z1221 84),Z6790,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u107 Z2428 107),(R u69 Z4004 69),(R Z5700 u60 60)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6088 u70 70),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1637,(R Z6938 u70 70),Z1637,Z1637⟩,(R (R Z2876 u87 87) u103 103),(R u69 Z4460 69)⟩,⟨⟨Z602,Z6440,Z602,Z602⟩,⟨(R Z1894 u5 5),(R Z7303 u77 77),(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u126 Z3301 126),Z4983⟩,⟨⟨(R u84 Z1004 84),(R Z6714 u70 70),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u107 Z2241 107),(R Z7653 u85 85),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3616,Z5505⟩,⟨⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6815,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,Z2503,(R u69 Z4108 69),Z5829⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6216,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1759 u97 97),(R (R Z7007 u70 70) u116 116),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u121 Z2955 121),(R u69 Z4636 69)⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),(R Z6492 u85 85),(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨(R u7 Z1990 7),(R (R Z7387 u77 77) u101 101),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3352,Z5230⟩,⟨⟨(R Z1046 u5 5),Z6741,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2282,Z7717,Z2282,Z2282⟩,Z3689,Z5561⟩,⟨⟨Z1423,(R Z6841 u28 28),Z1423,Z1423⟩,Z2623,(R u69 Z4244 69),(R Z5864 u60 60)⟩⟩,⟨⟨⟨(R Z515 u43 43),(R Z6276 u77 77),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1822,(R Z7064 u77 77),Z1822,Z1822⟩,(R u121 Z3057 121),(R u69 Z4708 69)⟩,⟨⟨Z779,(R (R Z6564 u28 28) u116 116),Z779,Z779⟩,⟨Z2068,Z7492,Z2068,Z2068⟩,Z3443,Z5311⟩,⟨⟨(R u7 Z1139 7),(R Z6766 u77 77),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2380 126),(R Z7801 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3830,(R Z5616 u42 42)⟩,⟨⟨Z1461,(R Z6861 u116 116),Z1461,Z1461⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),(R u69 Z4320 69),Z5964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5980,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R Z6867 u116 116),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,(R (R Z2771 u85 85) u101 101),(R u69 Z4352 69)⟩,⟨⟨Z547,Z6300,Z547,Z547⟩,⟨Z1827,Z7074,Z1827,Z1827⟩,(R (R Z3119 u116 116) u122 122),(R u69 (R Z4724 u60 60) 69)⟩,⟨⟨Z803,Z6584,Z803,Z803⟩,⟨(R (R Z2079 u72 72) u103 103),Z7513,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z3451,(R (R Z5395 u26 26) u60 60)⟩,⟨⟨(R u7 Z1148 7),(R Z6772 u77 77),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2390 126),(R Z7822 u101 101),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3875,(R Z5642 u50 50)⟩⟩,⟨⟨⟨Z163,(R Z6044 u70 70),Z163,Z163⟩,⟨Z1592,(R (R Z6901 u70 70) u77 77),Z1592,Z1592⟩,Z2836,(R u69 Z4408 69)⟩,⟨⟨Z582,(R Z6364 u28 28),Z582,Z582⟩,⟨Z1855,(R Z7253 u28 28),Z1855,Z1855⟩,Z3231,(R Z4903 u60 60)⟩,⟨⟨(R Z938 u20 20),(R Z6660 u101 101),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z2222 107),Z7613,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3546,(R Z5437 u50 50)⟩,⟨⟨(R u121 Z1268 121),Z6799,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2454,(R u69 Z4048 69),(R (R Z5741 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6112,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1654 u94 94),(R Z6962 u70 70),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2888,(R u69 (R Z4508 u60 60) 69)⟩,⟨⟨(R Z621 u5 5),(R (R Z6456 u28 28) u85 85),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1928,(R (R Z7342 u77 77) u85 85),Z1928,Z1928⟩,(R u126 Z3306 126),(R (R Z5019 u42 42) u60 60)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R Z6719 u70 70) u85 85),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u107 Z2271 107),(R (R Z7667 u85 85) u101 101),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3644,(R Z5515 u50 50)⟩,⟨⟨Z1378,(R Z6821 u85 85),Z1378,Z1378⟩,(R u121 Z2538 121),(R u69 Z4196 69),Z5836⟩⟩,⟨⟨⟨Z479,(R Z6236 u77 77),Z479,Z479⟩,⟨Z1765,(R Z7041 u85 85),Z1765,Z1765⟩,(R u121 Z2960 121),(R u69 Z4656 69)⟩,⟨⟨(R u7 Z716 7),Z6516,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1997 7),Z7443,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3382,(R (R Z5271 u42 42) u50 50)⟩,⟨⟨Z1079,Z6753,Z1079,Z1079⟩,⟨Z2288,Z7772,Z2288,Z2288⟩,Z3753,(R Z5576 u50 50)⟩,⟨⟨(R u84 Z1429 84),Z6849,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2660 u116 116),(R u69 (R Z4272 u26 26) 69),(R Z5871 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5996,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1555,Z6874,Z1555,Z1555⟩,(R u126 Z2807 126),Z4369⟩,⟨⟨Z555,(R u58 Z6313 58),Z555,Z555⟩,⟨Z1831,(R Z7117 u85 85),Z1831,Z1831⟩,(R u126 (R u121 Z3151 121) 126),Z4799⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R Z6596 u116 116),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R u121 Z2115 121),(R Z7569 u85 85),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3489,(R Z5414 u26 26)⟩,⟨⟨Z1196,Z6780,Z1196,Z1196⟩,⟨Z2401,Z7831,Z2401,Z2401⟩,Z3886,Z5649⟩⟩,⟨⟨⟨Z261,(R Z6060 u70 70),Z261,Z261⟩,⟨(R (R Z1604 u79 79) u87 87),(R (R Z6923 u70 70) u77 77),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,Z2853,(R u69 Z4424 69)⟩,⟨⟨Z587,Z6408,Z587,Z587⟩,⟨(R Z1867 u116 116),(R Z7294 u77 77),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3258,Z4955⟩,⟨⟨(R u84 Z952 84),Z6680,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u107 Z2228 107),Z7631,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3591,Z5456⟩,⟨⟨Z1328,Z6807,Z1328,Z1328⟩,(R (R Z2480 u46 46) u64 64),(R u69 Z4068 69),(R Z5780 u42 42)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6184,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1663 1),(R (R Z6973 u70 70) u85 85),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2925 u116 116),(R u69 Z4536 69)⟩,⟨⟨Z653,(R Z6468 u85 85),Z653,Z653⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z7363 u77 77),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,Z3322,Z5047⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R Z6725 u70 70) u101 101),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u107 Z2275 107),(R Z7681 u85 85),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3651,Z5527⟩,⟨⟨Z1389,(R Z6826 u85 85),Z1389,Z1389⟩,(R (R Z2607 u116 116) u122 122),(R u69 Z4208 69),(R (R Z5855 u50 50) u60 60)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z6248 u77 77) u85 85),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R Z1791 u43 43),(R Z7055 u77 77),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R u121 Z2964 121) u122 122),(R u69 (R Z4676 u50 50) 69)⟩,⟨⟨(R u7 Z723 7),Z6532,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2042,Z7454,Z2042,Z2042⟩,Z3388,(R (R Z5301 u50 50) u60 60)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z6757,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R Z7785 u101 101) u116 116),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3762,Z5581⟩,⟨⟨Z1436,Z6853,Z1436,Z1436⟩,(R Z2664 u116 116),(R u69 (R (R Z4292 u26 26) u50 50) 69),(R (R u58 Z5906 58) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6012,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1563,(R (R Z6885 u70 70) u77 77),Z1563,Z1563⟩,(R u126 Z2815 126),(R u69 Z4380 69)⟩,⟨⟨Z573,(R u58 Z6333 58),Z573,Z573⟩,⟨Z1835,(R Z7179 u77 77),Z1835,Z1835⟩,(R u126 Z3195 126),Z4825⟩,⟨⟨(R u1 Z823 1),(R Z6624 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2180,(R Z7578 u28 28),Z2180,Z2180⟩,Z3503,(R Z5421 u42 42)⟩,⟨⟨(R Z1205 u20 20),Z6786,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2423 u43 43),(R u69 Z3992 69),Z5683⟩⟩,⟨⟨⟨Z267,(R Z6076 u70 70),Z267,Z267⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6931 u70 70) u77 77),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2873 u87 87),(R u69 Z4452 69)⟩,⟨⟨Z593,(R Z6428 u101 101),Z593,Z593⟩,⟨Z1885,(R Z7299 u77 77),Z1885,Z1885⟩,(R u126 Z3292 126),Z4971⟩,⟨⟨(R u84 Z999 84),Z6708,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 Z2238 107),(R Z7642 u85 85),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3613,(R Z5495 u50 50)⟩,⟨⟨(R (R Z1340 u94 94) u122 122),Z6811,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2498,(R u69 Z4096 69),Z5822⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6200,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1750,(R Z6983 u70 70),Z1750,Z1750⟩,(R Z2929 u116 116),(R u69 (R Z4628 u50 50) 69)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6484 u85 85),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u7 Z1984 7),(R Z7369 u77 77),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3337,Z5223⟩,⟨⟨Z1038,Z6733,Z1038,Z1038⟩,⟨Z2279,(R Z7699 u101 101),Z2279,Z2279⟩,Z3666,(R (R Z5549 u42 42) u60 60)⟩,⟨⟨Z1393,(R Z6833 u101 101),Z1393,Z1393⟩,Z2613,(R u69 (R Z4232 u50 50) 69),(R Z5861 u50 50)⟩⟩,⟨⟨⟨Z496,(R Z6260 u77 77),Z496,Z496⟩,⟨Z1819,(R Z7060 u77 77),Z1819,Z1819⟩,(R u121 Z3048 121),(R u69 Z4696 69)⟩,⟨⟨Z771,(R u58 (R Z6549 u28 28) 58),Z771,Z771⟩,⟨Z2053,Z7463,Z2053,Z2053⟩,Z3427,Z5307⟩,⟨⟨(R u7 Z1132 7),Z6761,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7796 u116 116),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3806,(R Z5586 u60 60)⟩,⟨⟨(R u84 Z1440 84),(R Z6857 u101 101),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2719,(R u69 (R (R Z4308 u26 26) u60 60) 69),(R (R u58 Z5930 58) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6028,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1577,(R Z6894 u70 70),Z1577,Z1577⟩,Z2825,(R u69 Z4396 69)⟩,⟨⟨Z577,(R Z6344 u116 116),Z577,Z577⟩,⟨Z1845,Z7218,Z1845,Z1845⟩,(R u126 Z3202 126),(R (R Z4866 u42 42) u60 60)⟩,⟨⟨(R u84 Z903 84),Z6644,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z2187 u122 122),Z7598,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3522,(R Z5429 u60 60)⟩,⟨⟨Z1223,Z6793,Z1223,Z1223⟩,Z2430,(R u69 Z4020 69),(R Z5705 u60 60)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z6092 u70 70),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1638,(R Z6939 u70 70),Z1638,Z1638⟩,(R (R Z2877 u87 87) u103 103),(R u69 (R Z4464 u60 60) 69)⟩,⟨⟨Z603,(R Z6444 u116 116),Z603,Z603⟩,⟨(R Z1895 u5 5),(R Z7323 u77 77),(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R u126 Z3302 126),(R Z4985 u50 50)⟩,⟨⟨(R u84 Z1007 84),(R (R Z6715 u70 70) u77 77),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2242,(R (R Z7654 u85 85) u101 101),Z2242,Z2242⟩,Z3618,(R Z5508 u60 60)⟩,⟨⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6817,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,Z2504,(R u69 Z4112 69),Z5831⟩⟩,⟨⟨⟨(R u1 Z392 1),Z6220,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7021 u70 70),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u121 Z2956 121),(R u69 Z4640 69)⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),(R Z6496 u28 28),(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨(R u7 Z1992 7),(R Z7396 u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3357,Z5231⟩,⟨⟨(R Z1047 u5 5),Z6745,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2283,Z7731,Z2283,Z2283⟩,Z3691,Z5562⟩,⟨⟨Z1424,(R (R Z6842 u28 28) u101 101),Z1424,Z1424⟩,Z2632,(R u69 (R Z4248 u60 60) 69),(R Z5866 u60 60)⟩⟩,⟨⟨⟨(R Z519 u43 43),(R Z6280 u77 77),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1823,Z7069,Z1823,Z1823⟩,(R u121 (R u107 Z3058 107) 121),Z4709⟩,⟨⟨Z780,(R Z6568 u28 28),Z780,Z780⟩,⟨Z2070,(R (R Z7502 u28 28) u85 85),Z2070,Z2070⟩,Z3445,(R Z5312 u60 60)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6767 u77 77) u85 85),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2382 126),(R Z7803 u101 101),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3854,Z5631⟩,⟨⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z6863 u101 101),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,Z2746,(R u69 Z4328 69),(R Z5968 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5984 u85 85),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z6868,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,(R u126 Z2800 126),(R u69 Z4356 69)⟩,⟨⟨Z548,(R Z6304 u85 85),Z548,Z548⟩,⟨Z1828,Z7075,Z1828,Z1828⟩,(R Z3120 u122 122),(R u69 Z4728 69)⟩,⟨⟨(R (R Z805 u72 72) u79 79),(R u58 Z6585 58),(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨(R (R Z2080 u72 72) u103 103),Z7534,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3469,(R (R Z5401 u26 26) u60 60)⟩,⟨⟨(R u7 Z1149 7),(R (R Z6773 u77 77) u101 101),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2391 126),(R Z7825 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3880,Z5643⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6048 u70 70),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1600 u79 79) u87 87),(R (R Z6919 u70 70) u77 77),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,Z2839,(R u69 Z4412 69)⟩,⟨⟨Z583,Z6368,Z583,Z583⟩,⟨Z1857,(R Z7254 u28 28),Z1857,Z1857⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4923⟩,⟨⟨(R Z940 u20 20),(R Z6664 u101 101),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z2223 107),Z7617,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3572,Z5439⟩,⟨⟨(R u121 Z1274 121),(R Z6800 u101 101),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2459,(R u69 Z4056 69),(R (R Z5772 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R u58 Z6133 58),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1655 u94 94),(R Z6964 u70 70),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2897,(R u69 Z4524 69)⟩,⟨⟨(R Z623 u5 5),(R (R u58 Z6457 58) u85 85),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1931,(R Z7344 u77 77),Z1931,Z1931⟩,Z3318,Z5031⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6720 u70 70),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u107 Z2272 107),(R Z7668 u85 85),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3645,Z5517⟩,⟨⟨Z1379,(R Z6822 u85 85),Z1379,Z1379⟩,(R u121 Z2544 121),Z4197,(R (R Z5841 u50 50) u60 60)⟩⟩,⟨⟨⟨Z482,(R Z6240 u77 77),Z482,Z482⟩,⟨(R Z1787 u43 43),(R Z7043 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2961 121),(R u69 Z4660 69)⟩,⟨⟨(R u7 Z719 7),Z6520,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2030,(R Z7444 u28 28),Z2030,Z2030⟩,Z3384,(R (R Z5275 u42 42) u60 60)⟩,⟨⟨Z1082,(R Z6754 u28 28),Z1082,Z1082⟩,⟨Z2294,(R Z7774 u116 116),Z2294,Z2294⟩,Z3754,Z5577⟩,⟨⟨(R u84 Z1431 84),(R Z6850 u101 101),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2661 u116 116),(R u69 (R (R Z4276 u26 26) u42 42) 69),(R Z5872 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u58 Z6001 58),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1556,(R Z6876 u116 116),Z1556,Z1556⟩,(R u126 Z2809 126),(R u69 Z4372 69)⟩,⟨⟨Z557,Z6316,Z557,Z557⟩,⟨Z1832,(R Z7128 u28 28),Z1832,Z1832⟩,(R u126 (R u121 Z3155 121) 126),Z4800⟩,⟨⟨(R Z810 u72 72),(R u58 Z6597 58),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7571 u85 85),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3498,(R (R Z5415 u26 26) u60 60)⟩,⟨⟨Z1197,Z6782,Z1197,Z1197⟩,⟨Z2404,(R Z7833 u101 101),Z2404,Z2404⟩,(R u69 (R Z3966 u60 60) 69),Z5651⟩⟩,⟨⟨⟨Z262,(R (R Z6064 u28 28) u70 70),Z262,Z262⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z6924 u70 70) u77 77),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,Z2856,(R u69 Z4440 69)⟩,⟨⟨Z589,(R Z6412 u28 28),Z589,Z589⟩,⟨(R Z1869 u116 116),(R (R Z7295 u77 77) u85 85),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3259,Z4965⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z6684 u116 116),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u107 Z2233 107),(R (R Z7633 u28 28) u85 85),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3593,(R Z5472 u42 42)⟩,⟨⟨(R (R Z1336 u94 94) u122 122),(R Z6808 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2485,(R u69 Z4072 69),(R (R Z5784 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6188 u85 85),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1666 1),(R (R Z6975 u70 70) u85 85),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2926 u116 116),(R u69 (R Z4548 u60 60) 69)⟩,⟨⟨Z654,(R (R Z6472 u85 85) u101 101),Z654,Z654⟩,⟨(R (R Z1974 u70 70) u101 101),(R (R Z7364 u77 77) u101 101),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,Z3326,Z5048⟩,⟨⟨Z1025,(R Z6726 u70 70),Z1025,Z1025⟩,⟨(R u107 Z2276 107),(R (R Z7687 u85 85) u116 116),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3661,Z5534⟩,⟨⟨Z1390,(R Z6828 u85 85),Z1390,Z1390⟩,(R (R Z2608 u116 116) u122 122),(R u69 Z4212 69),(R (R Z5858 u50 50) u60 60)⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),(R Z6252 u77 77),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u107 Z1799 107),(R (R Z7056 u77 77) u85 85),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 Z3045 121),(R u69 (R Z4680 u50 50) 69)⟩,⟨⟨(R u7 Z725 7),(R Z6536 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2044,Z7458,Z2044,Z2044⟩,Z3390,Z5303⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R Z6758 u101 101),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z2322,(R Z7786 u101 101),Z2322,Z2322⟩,Z3795,(R Z5582 u60 60)⟩,⟨⟨(R u84 Z1437 84),(R Z6854 u116 116),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2665,(R u69 (R Z4296 u26 26) 69),(R u58 Z5910 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6016,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1566,(R Z6886 u70 70),Z1566,Z1566⟩,(R u126 Z2816 126),(R u69 (R Z4384 u42 42) 69)⟩,⟨⟨Z574,Z6336,Z574,Z574⟩,⟨Z1836,(R Z7185 u77 77),Z1836,Z1836⟩,(R u126 Z3197 126),(R Z4832 u50 50)⟩,⟨⟨Z864,(R Z6632 u101 101),Z864,Z864⟩,⟨(R Z2183 u122 122),Z7581,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3505,Z5423⟩,⟨⟨(R Z1207 u20 20),Z6788,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2425,(R u69 Z3996 69),Z5686⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z6080 u70 70) u101 101),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6934 u70 70) u85 85),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2874 u87 87) u103 103),(R u69 Z4456 69)⟩,⟨⟨Z596,Z6432,Z596,Z596⟩,⟨Z1888,(R Z7300 u77 77),Z1888,Z1888⟩,(R u126 Z3293 126),Z4975⟩,⟨⟨(R u84 Z1001 84),(R Z6712 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u107 Z2239 107),(R (R Z7645 u28 28) u85 85),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3614,(R (R Z5497 u50 50) u60 60)⟩,⟨⟨Z1341,(R Z6812 u101 101),Z1341,Z1341⟩,Z2501,(R u69 (R Z4100 u50 50) 69),(R (R Z5826 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6208,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1752,(R (R Z6992 u28 28) u70 70),Z1752,Z1752⟩,(R Z2930 u116 116),(R u69 Z4632 69)⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R (R Z6488 u85 85) u116 116),(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R u7 Z1986 7),(R Z7382 u77 77),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3341,Z5224⟩,⟨⟨Z1041,Z6735,Z1041,Z1041⟩,⟨Z2280,Z7702,Z2280,Z2280⟩,Z3668,(R Z5550 u42 42)⟩,⟨⟨Z1421,Z6834,Z1421,Z1421⟩,Z2619,(R u69 Z4236 69),(R (R Z5862 u50 50) u60 60)⟩⟩,⟨⟨⟨Z499,(R Z6268 u77 77),Z499,Z499⟩,⟨Z1820,(R Z7061 u77 77),Z1820,Z1820⟩,(R u121 Z3055 121),(R u69 Z4700 69)⟩,⟨⟨Z774,(R Z6552 u28 28),Z774,Z774⟩,⟨Z2055,Z7469,Z2055,Z2055⟩,Z3428,(R Z5308 u60 60)⟩,⟨⟨(R u7 Z1135 7),Z6763,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2347 u77 77) u101 101),Z7798,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3821,(R Z5596 u60 60)⟩,⟨⟨Z1443,Z6858,Z1443,Z1443⟩,Z2735,(R u69 (R Z4312 u26 26) 69),(R u58 Z5942 58)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6032 u70 70),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1580,(R (R Z6895 u70 70) u101 101),Z1580,Z1580⟩,Z2826,(R u69 (R Z4400 u50 50) 69)⟩,⟨⟨Z578,Z6348,Z578,Z578⟩,⟨Z1846,(R Z7238 u28 28),Z1846,Z1846⟩,(R u126 Z3207 126),(R Z4883 u50 50)⟩,⟨⟨(R u84 Z905 84),(R Z6648 u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u107 Z2216 107),(R Z7599 u101 101),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3524,Z5430⟩,⟨⟨(R u84 Z1226 84),(R Z6794 u85 85),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u107 Z2433 107),(R u69 Z4024 69),(R Z5707 u60 60)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R (R Z6096 u70 70) u116 116),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1640,(R (R Z6940 u70 70) u101 101),Z1640,Z1640⟩,Z2878,(R u69 Z4468 69)⟩,⟨⟨Z609,Z6448,Z609,Z609⟩,⟨(R Z1897 u5 5),(R Z7325 u77 77),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u126 Z3303 126),Z4987⟩,⟨⟨(R u84 Z1008 84),(R Z6716 u70 70),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2260,(R Z7655 u85 85),Z2260,Z2260⟩,Z3619,Z5510⟩,⟨⟨Z1372,(R Z6818 u85 85),Z1372,Z1372⟩,Z2505,(R u69 (R Z4116 u60 60) 69),Z5832⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6224,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7022 u70 70) u101 101),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u121 Z2957 121),(R u69 (R Z4644 u60 60) 69)⟩,⟨⟨(R u7 Z707 7),Z6500,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1993 7),(R Z7423 u85 85),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3372,Z5234⟩,⟨⟨(R Z1049 u5 5),(R Z6748 u77 77),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2284,(R Z7734 u28 28),Z2284,Z2284⟩,Z3696,Z5563⟩,⟨⟨(R u84 Z1425 84),(R Z6844 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2651,(R u69 Z4252 69),Z5867⟩⟩,⟨⟨⟨(R u107 Z529 107),(R Z6284 u77 77),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1824,(R Z7070 u85 85),Z1824,Z1824⟩,(R u121 Z3059 121),(R u69 Z4712 69)⟩,⟨⟨Z782,Z6572,Z782,Z782⟩,⟨Z2073,(R Z7503 u85 85),Z2073,Z2073⟩,Z3446,(R Z5348 u26 26)⟩,⟨⟨(R u7 Z1143 7),(R Z6768 u77 77),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2384 126),Z7808,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3861,(R Z5632 u50 50)⟩,⟨⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6864,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R Z2766 u101 101),(R u69 (R Z4332 u42 42) 69),Z5972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5988,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1553,(R Z6869 u101 101),Z1553,Z1553⟩,(R u126 Z2803 126),(R u69 (R Z4364 u60 60) 69)⟩,⟨⟨Z551,Z6308,Z551,Z551⟩,⟨Z1829,(R Z7076 u101 101),Z1829,Z1829⟩,(R (R Z3121 u116 116) u122 122),(R u69 (R Z4732 u60 60) 69)⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z6588,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z7537 u116 116),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3471,(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨⟨Z1182,(R Z6774 u77 77),Z1182,Z1182⟩,⟨(R u126 Z2393 126),Z7826,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3881,Z5644⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z6052 u70 70),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1602 u79 79),(R (R (R Z6920 u70 70) u77 77) u85 85),(R Z1602 u79 79),(R Z1602 u79 79)⟩,Z2848,(R u69 (R Z4416 u60 60) 69)⟩,⟨⟨Z584,(R Z6380 u101 101),Z584,Z584⟩,⟨Z1859,Z7258,Z1859,Z1859⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4952⟩,⟨⟨(R Z942 u20 20),(R (R Z6668 u101 101) u116 116),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z2224 107),(R Z7622 u101 101),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3575,(R Z5441 u60 60)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),Z6803,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,Z2461,(R u69 (R Z4060 u26 26) 69),(R (R Z5775 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6172 u77 77),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1656 u94 94),(R Z6970 u70 70),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2907,(R u69 Z4528 69)⟩,⟨⟨(R Z625 u5 5),(R Z6460 u85 85),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1937,(R Z7352 u77 77),Z1937,Z1937⟩,Z3319,(R Z5036 u50 50)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6722 u70 70),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u107 Z2273 107),(R Z7672 u85 85),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3647,(R Z5519 u60 60)⟩,⟨⟨Z1384,(R (R Z6823 u85 85) u101 101),Z1384,Z1384⟩,(R (R Z2556 u81 81) u97 97),(R u69 Z4200 69),(R Z5848 u60 60)⟩⟩,⟨⟨⟨Z485,(R Z6244 u77 77),Z485,Z485⟩,⟨Z1788,Z7044,Z1788,Z1788⟩,(R u121 Z2962 121),(R u69 Z4664 69)⟩,⟨⟨(R u7 Z720 7),Z6524,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2031,(R Z7449 u28 28),Z2031,Z2031⟩,Z3385,Z5287⟩,⟨⟨Z1088,Z6755,Z1088,Z1088⟩,⟨Z2295,Z7779,Z2295,Z2295⟩,Z3756,Z5578⟩,⟨⟨(R u84 Z1434 84),Z6851,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2662 u116 116),(R u69 (R Z4284 u26 26) 69),(R (R u58 Z5890 58) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z6004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1557,(R Z6879 u116 116),Z1557,Z1557⟩,(R u126 Z2812 126),(R u69 Z4376 69)⟩,⟨⟨Z561,Z6324,Z561,Z561⟩,⟨Z1833,(R Z7158 u101 101),Z1833,Z1833⟩,(R u126 (R u121 Z3156 121) 126),Z4812⟩,⟨⟨(R u1 Z814 1),Z6600,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2171,(R (R Z7572 u85 85) u101 101),Z2171,Z2171⟩,Z3500,(R (R Z5417 u26 26) u60 60)⟩,⟨⟨Z1198,(R Z6783 u28 28),Z1198,Z1198⟩,⟨Z2409,(R Z7841 u101 101),Z2409,Z2409⟩,(R u69 Z3976 69),(R Z5652 u60 60)⟩⟩,⟨⟨⟨Z263,(R (R u58 Z6065 58) u70 70),Z263,Z263⟩,⟨Z1606,(R (R Z6925 u70 70) u77 77),Z1606,Z1606⟩,Z2862,(R u69 Z4444 69)⟩,⟨⟨Z590,Z6416,Z590,Z590⟩,⟨(R Z1870 u116 116),(R (R Z7297 u28 28) u77 77),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3260,Z4966⟩,⟨⟨(R u84 Z997 84),Z6688,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u107 Z2236 107),(R Z7634 u85 85),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3594,Z5484⟩,⟨⟨(R (R Z1337 u94 94) u122 122),Z6809,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2487,(R u69 (R Z4084 u42 42) 69),(R (R Z5786 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6192,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2927 u116 116),(R u69 (R (R Z4584 u42 42) u60 60) 69)⟩,⟨⟨Z657,(R Z6476 u85 85),Z657,Z657⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z7366 u77 77),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,Z3328,Z5218⟩,⟨⟨Z1028,(R Z6728 u70 70),Z1028,Z1028⟩,⟨(R u107 Z2277 107),(R Z7688 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3663,Z5537⟩,⟨⟨Z1391,Z6830,Z1391,Z1391⟩,(R (R Z2610 u116 116) u122 122),(R u69 Z4224 69),(R Z5859 u50 50)⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),(R (R Z6256 u28 28) u77 77),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z7058 u28 28) u77 77),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,(R u121 Z3046 121),(R u69 (R (R Z4688 u50 50) u60 60) 69)⟩,⟨⟨Z758,(R Z6544 u28 28),Z758,Z758⟩,⟨Z2047,Z7460,Z2047,Z2047⟩,Z3422,Z5304⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z6759,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨(R Z2342 u101 101),(R Z7792 u116 116),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3801,Z5583⟩,⟨⟨(R u84 Z1438 84),Z6855,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2672,(R u69 (R Z4300 u26 26) 69),(R u58 Z5918 58)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6020,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1568,(R (R Z6889 u70 70) u85 85),Z1568,Z1568⟩,(R u126 Z2818 126),Z4389⟩,⟨⟨Z575,Z6340,Z575,Z575⟩,⟨Z1837,(R Z7192 u28 28),Z1837,Z1837⟩,(R u126 Z3198 126),Z4837⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z6636,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z2185 u122 122),Z7587,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3517,(R Z5425 u50 50)⟩,⟨⟨(R u84 Z1219 84),Z6789,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2427 u43 43),(R u69 Z4000 69),(R (R Z5696 u50 50) u60 60)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6084 u70 70),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6937 u70 70),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R Z2875 u87 87) u103 103),Z4457⟩,⟨⟨Z597,Z6436,Z597,Z597⟩,⟨(R Z1893 u5 5),(R (R Z7301 u77 77) u101 101),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u126 Z3294 126),Z4978⟩,⟨⟨(R u84 Z1002 84),(R Z6713 u70 70),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u107 Z2240 107),(R (R (R Z7646 u28 28) u85 85) u101 101),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3615,(R Z5498 u50 50)⟩,⟨⟨Z1358,Z6814,Z1358,Z1358⟩,Z2502,(R u69 Z4104 69),Z5828⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z6212 u101 101),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1755,(R Z7004 u70 70),Z1755,Z1755⟩,(R u121 Z2954 121),Z4633⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R (R u58 Z6489 58) u85 85),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨(R u7 Z1987 7),(R (R Z7383 u77 77) u101 101),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3351,Z5227⟩,⟨⟨(R Z1044 u5 5),(R Z6738 u28 28),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2281,Z7704,Z2281,Z2281⟩,Z3670,Z5559⟩,⟨⟨(R u84 Z1422 84),(R Z6839 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2620,(R u69 Z4240 69),Z5863⟩⟩,⟨⟨⟨Z514,(R (R Z6272 u77 77) u101 101),Z514,Z514⟩,⟨Z1821,(R (R Z7062 u77 77) u101 101),Z1821,Z1821⟩,(R u121 (R u107 Z3056 107) 121),(R u69 (R Z4704 u60 60) 69)⟩,⟨⟨Z777,(R Z6560 u28 28),Z777,Z777⟩,⟨Z2067,(R Z7474 u101 101),Z2067,Z2067⟩,Z3430,Z5309⟩,⟨⟨(R u7 Z1137 7),(R Z6764 u77 77),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2377 126),Z7799,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3823,Z5601⟩,⟨⟨Z1447,Z6859,Z1447,Z1447⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),(R u69 Z4316 69),(R Z5956 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6036 u70 70),Z141,Z141⟩,⟨Z1583,(R Z6897 u70 70),Z1583,Z1583⟩,Z2827,(R u69 Z4404 69)⟩,⟨⟨Z579,(R Z6356 u85 85),Z579,Z579⟩,⟨Z1848,Z7239,Z1848,Z1848⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z4892 u50 50) u60 60)⟩,⟨⟨Z908,Z6652,Z908,Z908⟩,⟨(R u107 Z2217 107),Z7602,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3527,(R Z5433 u42 42)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z6795,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R u107 Z2439 107),(R u69 Z4032 69),Z5731⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6100 u70 70),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1649,(R Z6942 u70 70),Z1649,Z1649⟩,Z2884,(R u69 Z4472 69)⟩,⟨⟨Z615,(R (R u58 Z6449 58) u85 85),Z615,Z615⟩,⟨Z1924,(R Z7331 u77 77),Z1924,Z1924⟩,(R u126 Z3304 126),Z4990⟩,⟨⟨(R u84 Z1010 84),(R Z6717 u70 70),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u107 Z2269 107),(R (R Z7658 u85 85) u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3620,(R Z5511 u42 42)⟩,⟨⟨Z1373,(R (R Z6819 u28 28) u85 85),Z1373,Z1373⟩,Z2506,(R u69 Z4120 69),(R Z5833 u60 60)⟩⟩,⟨⟨⟨Z440,(R Z6228 u116 116),Z440,Z440⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7037 u77 77),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u121 Z2958 121),(R u69 Z4648 69)⟩,⟨⟨(R u7 Z710 7),Z6508,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1995 7),(R Z7433 u85 85),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3373,Z5243⟩,⟨⟨Z1076,Z6751,Z1076,Z1076⟩,⟨Z2285,(R (R Z7739 u28 28) u116 116),Z2285,Z2285⟩,Z3738,Z5565⟩,⟨⟨Z1427,(R Z6845 u28 28),Z1427,Z1427⟩,Z2652,(R u69 (R Z4264 u26 26) 69),(R Z5868 u60 60)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R (R Z6288 u77 77) u116 116),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨Z1825,(R Z7072 u28 28),Z1825,Z1825⟩,(R u121 (R u107 Z3060 107) 121),(R u69 (R Z4716 u60 60) 69)⟩,⟨⟨Z783,Z6576,Z783,Z783⟩,⟨(R Z2077 u103 103),(R Z7505 u85 85),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z3447,(R Z5352 u26 26)⟩,⟨⟨(R u7 Z1145 7),(R Z6770 u77 77),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2386 126),(R Z7810 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3866,(R Z5639 u50 50)⟩,⟨⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z6865,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,(R (R Z2769 u85 85) u101 101),(R u69 Z4340 69),Z5976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19892 ok19892)
