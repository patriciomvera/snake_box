import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s28593 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981879286095626284) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 16644784218) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564253833) (lf 666609713483513868) (lf 14564253833) (lf 14564253833)) (lf 16175177933)) (node (node (lf 106507) (lf 136354743804004) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 137999044263958) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 7231979442191768993812) (lf 5704933395) (lf 5704933395)) (lf 2056411)) (node (node (lf 1220629) (lf 14227767336) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 138001863180330) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950553) (lf 7010591495007622332442) (lf 16711950553) (lf 16711950553)) (lf 3211559)) (node (node (lf 1279039888305635348) (lf 125356540198966) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015844192414) (lf 891787497707847688) (lf 105015844192414) (lf 105015844192414)) (node (lf 15772442819) (lf 7969885243834116915238) (lf 15772442819) (lf 15772442819)) (lf 3277145))) (node (node (node (lf 1597573) (lf 837769595577647158) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 136355549855846) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 7010456379322219577356) (lf 58829979639883) (lf 58829979639883)) (lf 16108085482)) (node (node (lf 6346382602072256233604) (lf 2031627) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846773498580074636) (lf 1130493676758532122) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531272257522515988) (lf 972865486348091414) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260675)) (node (node (lf 47832446984211) (lf 1966120) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104703966975552176150) (lf 1130512370469748792) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224371956933029675162) (lf 7969876233336327274528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506477)) (node (node (lf 121506572181645) (lf 1053965470590124090) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 6125057697579801018376) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1044953867785797674) (lf 1892455) (lf 1892455)) (lf 3457381))) (node (node (node (lf 4630585349) (lf 131953878056971) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 1130512367248523272) (lf 26940786663461) (lf 26940786663461)) (node (lf 182524098199564) (lf 7969741114352389636108) (lf 182524098199564) (lf 182524098199564)) (lf 2023635)) (node (node (lf 1187975) (lf 117658213859356) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1130504672277626912) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 891817184522125334) (lf 52232641372183) (lf 52232641372183)) (lf 3162383)) (node (node (lf 101165808386184) (lf 16644407340) (lf 101165808386184) (lf 101165808386184)) (node (lf 3825639465) (lf 1130522267014070342) (lf 3825639465) (lf 3825639465)) (node (lf 12913148743045081579550) (lf 8560181053094384680996) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440955)) (node (node (lf 6375858207) (lf 16107798604) (lf 6375858207) (lf 6375858207)) (node (lf 14295802051) (lf 891787497708011528) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394278) (lf 7453340390867895566392) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3482023))) (node (node (node (lf 73735) (lf 1026938369496236043) (lf 73735) (lf 73735)) (node (lf 31339370061833) (lf 1130514566540247052) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449731143) (lf 6125012668180596998164) (lf 7449731143) (lf 7449731143)) (lf 7986667575)) (node (node (lf 10805715081) (lf 963869282075574312) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 1130531060825522212) (lf 12148170915) (lf 12148170915)) (node (lf 14564384981) (lf 7305631313796454940698) (lf 14564384981) (lf 14564384981)) (lf 3244315)) (node (node (lf 102814874558611) (lf 16644472884) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126004372998078618) (lf 5903588682303826657288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025179297) (lf 7010591501604692099110) (lf 123710025179297) (lf 123710025179297)) (lf 3342663)) (node (node (lf 123705863938193) (lf 1035951073959657558) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027664488512300269574) (lf 8560145008904202862600) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016101) (lf 8191327250706466537534) (lf 16712016101) (lf 16712016101)) (lf 94560953106443)))) (node (node (node (node (lf 548871) (lf 131952938418187) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 15705309290) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613961) (lf 7231790286609372577804) (lf 1613961) (lf 1613961)) (lf 15906480301)) (node (node (lf 1155211) (lf 136354878021734) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 16844668950) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 8191237155624174780436) (lf 14295916739) (lf 14295916739)) (lf 2056381)) (node (node (lf 10537312403) (lf 14362001448) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759956) (lf 138003608223786) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154224275530) (lf 8191210137324945391642) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408169)) (node (node (lf 88521223397517) (lf 16107618358) (lf 88521223397517) (lf 88521223397517)) (node (lf 516145) (lf 1071931485487022088) (lf 516145) (lf 516145)) (node (lf 57731139018789) (lf 8560199068592405823526) (lf 57731139018789) (lf 57731139018789)) (lf 3473755))) (node (node (node (lf 1597575) (lf 1026920779927552054) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 16644915306) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918090) (lf 6125039685380314759180) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 132507192074417)) (node (node (lf 7527046286980775231620) (lf 10469310492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 1130504671874973722) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 117112149942421) (lf 792724797103849494) (lf 117112149942421) (lf 117112149942421)) (lf 3350935)) (node (node (lf 10256777044239291965446) (lf 100067101294636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841255) (lf 1130534360702631992) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 7305658340891777351716) (lf 15101305051) (lf 15101305051)) (lf 3309873)) (node (node (lf 8117414157133615939724) (lf 8634112156672061128762) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161600707) (lf 7969732104954111623176) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 7305766433879904206896) (lf 61029808136231) (lf 61029808136231)) (lf 3408231))) (node (node (node (lf 2483200005) (lf 12482723851) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061863) (lf 1130534357481406472) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906480331) (lf 7969786150348663422988) (lf 15906480331) (lf 15906480331)) (lf 2056371)) (node (node (lf 86871083401350) (lf 131956428996636) (lf 86871083401350) (lf 86871083401350)) (node (lf 11215841098488869093392) (lf 1130514567882424352) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571270) (lf 1071961172301299734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293455)) (node (node (lf 118759605141640) (lf 1116992775226048564) (lf 118759605141640) (lf 118759605141640)) (node (lf 16711622837) (lf 1130522267282505802) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 8560262117887677497380) (lf 123710025195735) (lf 123710025195735)) (lf 3350935)) (node (node (lf 12819095707) (lf 1008926177526235220) (lf 12819095707) (lf 12819095707)) (node (lf 14295867589) (lf 6789194527430081380360) (lf 14295867589) (lf 14295867589)) (node (lf 9076870067985174806694) (lf 8560181064089500958776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3449251))) (node (node (node (lf 1122439) (lf 1053962166686400523) (lf 1122439) (lf 1122439)) (node (lf 89462576903014139050622984) (lf 137998641578004) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1679505) (lf 7969687075554907602964) (lf 1679505) (lf 1679505)) (lf 16577781975)) (node (node (lf 1319057) (lf 837769590141796392) (lf 1319057) (lf 1319057)) (node (lf 12282388627) (lf 1103483074916057126) (lf 12282388627) (lf 12282388627)) (node (lf 15101272279) (lf 6789149501329412243482) (lf 15101272279) (lf 15101272279)) (lf 3440925)) (node (node (lf 120409073901723) (lf 8633913996089433210934) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 7969624018563054534664) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714764448) (lf 7969822193439333613606) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293515)) (node (node (lf 2885984291) (lf 125358687682646) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8560181037701221892104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545428901930) (lf 8560181070686570725444) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 15032713227)))) (node (node (node (node (lf 286739) (lf 918833285130780683) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 8634112179761805312100) (lf 125905692565637) (lf 125905692565637)) (node (lf 1908873) (lf 8191020978444014092300) (lf 1908873) (lf 1908873)) (lf 1648378493627318318)) (node (node (lf 24740152582149) (lf 131957099946090) (lf 24740152582149) (lf 24740152582149)) (node (lf 1351106279510409228) (lf 138001863180310) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134419) (lf 8560262109091584475156) (lf 14430134419) (lf 14430134419)) (lf 1810621)) (node (node (lf 117108525670547) (lf 14630469672) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 1130507971886301232) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 8560262112390119358490) (lf 122610379350219) (lf 122610379350219)) (lf 3195179)) (node (node (lf 103914386186381) (lf 1117004870256787514) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441185969377509408) (lf 6493947543058389352456) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1603336999258325028) (lf 8560289140584953397286) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211615))) (node (node (node (lf 1335443) (lf 12214255627) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 137997836271624) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981896882577490058) (lf 7969714092754625363980) (lf 981896882577490058) (lf 981896882577490058)) (lf 16175145137)) (node (node (lf 385041) (lf 98966515908636) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 1130522264061280282) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 972868784883023894) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260681)) (node (node (lf 14563942549) (lf 116559775957036) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974287311026) (lf 1130522266477199422) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101305045) (lf 6789194542823244169252) (lf 15101305045) (lf 15101305045)) (lf 3473717)) (node (node (lf 2214846487) (lf 16107651130) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 6789149491433807593480) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 7969885249331675054128) (lf 131407277777063) (lf 131407277777063)) (lf 3506539))) (node (node (node (lf 10000343173) (lf 1035940073810214988) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 1130488178260787212) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758931085) (lf 8560181039900245147660) (lf 13758931085) (lf 13758931085)) (lf 9224480056518695862450)) (node (node (lf 3288473613) (lf 8634112140179386712092) (lf 3288473613) (lf 3288473613)) (node (lf 131953275011216) (lf 1130534359092019232) (lf 131953275011216) (lf 131953275011216)) (node (lf 1108007568621101254) (lf 972888576092618774) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3162391)) (node (node (lf 50031738724379) (lf 1117012566435643444) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 1130525566756962392) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269373654) (lf 909818389160345638) (lf 123160269373654) (lf 123160269373654)) (lf 3195205)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 8191147077034557440008) (lf 15369543813) (lf 15369543813)) (node (lf 132506789404901) (lf 8781695115361749106744) (lf 132506789404901) (lf 132506789404901)) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 14630469643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827026571307) (lf 1130494775867523092) (lf 58827026571307) (lf 58827026571307)) (node (lf 1974497) (lf 7305631310497920057364) (lf 1974497) (lf 1974497)) (lf 136905775456441)) (node (node (lf 1812111379) (lf 12214255656) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1130512369261789222) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 7969741122048971030554) (lf 15101272277) (lf 15101272277)) (lf 3178785)) (node (node (lf 8043618172539944263818) (lf 116560447045686) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341815) (lf 8191020976244990836744) (lf 4228341815) (lf 4228341815)) (node (lf 7181492323) (lf 7305766428382346068006) (lf 7181492323) (lf 7181492323)) (lf 3457357)) (node (node (lf 12013838499) (lf 16107880534) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575395639430) (lf 8191327221019652587528) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1126030764565946570) (lf 8781623065464292442182) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 126453166161960)))) (node (node (node (node (lf 1106053) (lf 136351522578484) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 136355549839460) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829174317131) (lf 972854491231731724) (lf 58829174317131) (lf 58829174317131)) (lf 132507192090855)) (node (node (lf 80999653353768227677749252) (lf 16644964363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 138003608223766) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972369477) (lf 855768595756695574) (lf 48933972369477) (lf 48933972369477)) (lf 3195139)) (node (node (lf 14295408773) (lf 131957099675688) (lf 14295408773) (lf 14295408773)) (node (lf 30239992635415) (lf 1130525564072607792) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 972865486348173344) (lf 122610245066907) (lf 122610245066907)) (lf 3326251)) (node (node (lf 121506840682645) (lf 1008926175781404730) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033746499) (lf 7969687068957837836296) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229092) (lf 891813885987192874) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342687))) (node (node (node (lf 1089541) (lf 1026922978950807610) (lf 1089541) (lf 1089541)) (node (lf 126455045701766) (lf 137997836435464) (lf 126455045701766) (lf 126455045701766)) (node (lf 1053962173196812426) (lf 8191093036038052151308) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2056437)) (node (node (lf 647199) (lf 102265050841116) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1130493677161185312) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 891809487940616214) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 12416458889) (lf 15033794604) (lf 12416458889) (lf 12416458889)) (node (lf 1515577) (lf 1130514570298343492) (lf 1515577) (lf 1515577)) (node (lf 14832803997) (lf 7010591500505180471332) (lf 14832803997) (lf 14832803997)) (lf 3408183)) (node (node (lf 4228112411) (lf 15034056780) (lf 4228112411) (lf 4228112411)) (node (lf 11953868503918561476612) (lf 7969741112153366380552) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941351) (lf 8191327243009885143088) (lf 135805726941351) (lf 135805726941351)) (lf 3260783))) (node (node (node (lf 13221601413) (lf 131955623100427) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 137998104870924) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 8781695091172493295628) (lf 5302214727) (lf 5302214727)) (lf 2007221)) (node (node (lf 9731940489) (lf 16107405340) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 1130507971080994852) (lf 3959857203) (lf 3959857203)) (node (lf 189121973370964) (lf 1044957166320730134) (lf 189121973370964) (lf 189121973370964)) (lf 3293463)) (node (node (lf 85232590957989897477251082) (lf 125356405981236) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004373065261234) (lf 1130534363923857512) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610177982622) (lf 7305703377987562766374) (lf 122610177982622) (lf 122610177982622)) (lf 3211591)) (node (node (lf 10805829789) (lf 16644735060) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172895966150788) (lf 7305766411889671651336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145191) (lf 8560181067388035842110) (lf 16175145191) (lf 16175145191)) (lf 131951864545291))) (node (node (node (lf 1188972292932182022) (lf 1835143) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 90068884478223274941366282) (lf 1130512368053829652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 8191093040436098662420) (lf 1728595) (lf 1728595)) (lf 1121531563521802424)) (node (node (lf 14161191059) (lf 12482723880) (lf 14161191059) (lf 14161191059)) (node (lf 11363446580124630417428) (lf 1130534359494672422) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777877) (lf 909811792090578970) (lf 1777877) (lf 1777877)) (lf 3359011)) (node (node (lf 18143888236565) (lf 1008926175512969270) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844192414) (lf 74769609441288) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789603) (lf 8560145025396877279270) (lf 15369789603) (lf 15369789603)) (lf 3424597)) (node (node (lf 1351717) (lf 8634112174264247173210) (lf 1351717) (lf 1351717)) (node (lf 13356277897) (lf 5682263784414951669772) (lf 13356277897) (lf 13356277897)) (node (lf 15906726117) (lf 8781623067663315697738) (lf 15906726117) (lf 15906726117)) (lf 1138728))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708683) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 136354744500324) (lf 55528894308389) (lf 55528894308389)) (node (lf 15637995657) (lf 6493920523659648335884) (lf 15637995657) (lf 15637995657)) (lf 16175177901)) (node (node (lf 221195) (lf 15301640203) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 137999446966294) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 8560145015501272629268) (lf 6107619411) (lf 6107619411)) (lf 2056379)) (node (node (lf 46732801187861) (lf 123159664312360) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 138001997414442) (lf 101716973625493) (lf 101716973625493)) (node (lf 2040025) (lf 7969822186842263846938) (lf 2040025) (lf 2040025)) (lf 3227943)) (node (node (lf 1279039888305635340) (lf 8634112154473037873206) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228325425) (lf 909801896485765128) (lf 4228325425) (lf 4228325425)) (node (lf 15772442787) (lf 8191246172719034187814) (lf 15772442787) (lf 15772442787)) (lf 3342681))) (node (node (node (lf 1138823) (lf 954863182198259723) (lf 1138823) (lf 1138823)) (node (lf 30239321546787) (lf 16108011622) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979607107) (lf 7305604284502109274124) (lf 58829979607107) (lf 58829979607107)) (lf 16108085478)) (node (node (lf 7526974222789667537028) (lf 2031755) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877965025444) (lf 1130494776270176282) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1531270608053633044) (lf 747687700647411734) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3285391)) (node (node (lf 10256632915856606773254) (lf 2031656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 1130514569493037112) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 7969903254934091546656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522861)) (node (node (lf 6936696433977169445004) (lf 15033909306) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161584323) (lf 6493992579054663139336) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 1044957166320730154) (lf 61029942616135) (lf 61029942616135)) (lf 3506533))) (node (node (node (lf 1409392645) (lf 131953878720570) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 1130514566271811592) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495237412451287052) (lf 8560036924712169029644) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023603)) (node (node (lf 1302673) (lf 1008926173768138780) (lf 1302673) (lf 1302673)) (node (lf 3288719401) (lf 1130507970812559392) (lf 3288719401) (lf 3288719401)) (node (lf 122610110881991) (lf 972881979022753814) (lf 122610110881991) (lf 122610110881991)) (lf 3211535)) (node (node (lf 118757994430600) (lf 6863008549512073887796) (lf 118757994430600) (lf 118757994430600)) (node (lf 12416639157) (lf 1130525565549002822) (lf 12416639157) (lf 12416639157)) (node (lf 1576312102422429726) (lf 7969903257133114802212) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3473723)) (node (node (lf 10805829787) (lf 16644669516) (lf 10805829787) (lf 10805829787)) (node (lf 15369543875) (lf 909801896485928968) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 8191210153817619808312) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359091))) (node (node (node (lf 188423) (lf 1053959967663112203) (lf 188423) (lf 188423)) (node (lf 57728186064937) (lf 1130525561656688652) (lf 57728186064937) (lf 57728186064937)) (node (lf 7449862223) (lf 693635709294297108) (lf 7449862223) (lf 7449862223)) (lf 16712130791)) (node (node (lf 11879456905) (lf 123157382332456) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 1130534359360454692) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043093) (lf 7969714100451206758426) (lf 136903762043093) (lf 136903762043093)) (lf 3277083)) (node (node (lf 120407060603027) (lf 8043618185729653817398) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107381) (lf 6124949611188743929864) (lf 12685107381) (lf 12685107381)) (node (lf 15101321377) (lf 7231952430489609371686) (lf 15101321377) (lf 15101321377)) (lf 3162443)) (node (node (lf 1008894837821505680) (lf 1053965472469172310) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736546106338197510) (lf 7969876220142187741192) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 8560262132181328658494) (lf 16712081641) (lf 16712081641)) (lf 98959536488459)))) (node (node (node (node (lf 155659) (lf 131952939196460) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 16644964576) (lf 125905692565667) (lf 125905692565667)) (node (lf 15637979273) (lf 7305577262904345001996) (lf 15637979273) (lf 15637979273)) (lf 8855504637150434525356)) (node (node (lf 1269899) (lf 15435874315) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 138000520839190) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 8560181044298291658772) (lf 14295916691) (lf 14295916691)) (lf 2007229)) (node (node (lf 12147925139) (lf 123159932780584) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 138004279394346) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154224275482) (lf 8560145018799807512602) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457321)) (node (node (lf 86322065875085) (lf 16644489270) (lf 86322065875085) (lf 86322065875085)) (node (lf 516129) (lf 5903651732698609958920) (lf 516129) (lf 516129)) (node (lf 1603338648727339076) (lf 8781559997477323096102) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490139))) (node (node (node (lf 1204363) (lf 1035927979182309430) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 2031856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 720652909012058124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175194289)) (node (node (lf 139275) (lf 8043555121041219354652) (lf 139275) (lf 139275)) (node (lf 8707709976289488437388) (lf 1130507970409906202) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307415701) (lf 828753594659684374) (lf 119311307415701) (lf 119311307415701)) (lf 3178761)) (node (node (lf 84023517546408279781031942) (lf 8043618180232095678508) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 1130511271360757822) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853205) (lf 7969741127546529169444) (lf 14832853205) (lf 14832853205)) (lf 3375413)) (node (node (lf 8117414157133615890572) (lf 126456320278586) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235342531) (lf 8560027915313891016712) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 7969849220534656024624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 12483387450) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 1103463281961631756) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980237) (lf 8560081960708442816524) (lf 13758980237) (lf 13758980237)) (lf 1859795)) (node (node (lf 1187857) (lf 15033663516) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 1130522264463933472) (lf 132503030833297) (lf 132503030833297)) (node (lf 999917878962176198) (lf 1044942872669356054) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326223)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (node (lf 136351858475188) (lf 1130525565817438282) (lf 136351858475188) (lf 136351858475188)) (node (lf 123710025195679) (lf 8560289139485441769508) (lf 123710025195679) (lf 123710025195679)) (lf 3408193)) (node (node (lf 14966579355) (lf 119860995244116) (lf 14966579355) (lf 14966579355)) (node (lf 15369609413) (lf 7010555456314998652936) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 8781541992974418231352) (lf 1908841) (lf 1908841)) (lf 3187075))) (node (node (node (lf 1368199) (lf 1053962168901124186) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582308) (lf 1130488178797658132) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16175079629) (lf 6125039689778361270292) (lf 16175079629) (lf 16175079629)) (lf 16577781943)) (node (node (lf 1450129) (lf 963870381587218472) (lf 1450129) (lf 1450129)) (node (lf 12550824099) (lf 1130504672680280102) (lf 12550824099) (lf 12550824099)) (node (lf 16711885015) (lf 7010510430214329516058) (lf 16711885015) (lf 16711885015)) (lf 3473693)) (node (node (lf 120409073868947) (lf 102266795671606) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058205) (lf 8190984947447971807240) (lf 12685058205) (lf 12685058205)) (node (lf 1859683) (lf 8191183122324250886182) (lf 1859683) (lf 1859683)) (lf 3342667)) (node (node (lf 2886000675) (lf 126458199326806) (lf 2886000675) (lf 2886000675)) (node (lf 14430036163) (lf 8781541966586139164680) (lf 14430036163) (lf 14430036163)) (node (lf 1630361895557480490) (lf 8560199086184591867974) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 125351036780555)))) (node (node (node (node (lf 548883) (lf 1026919677798285323) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 126459138850916) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044953874094915720) (lf 8559955859918876213260) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 13503516619794991923246)) (node (node (lf 24740957921293) (lf 136355146457194) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511141) (lf 138001997414422) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 720660604922314774) (lf 14698569923) (lf 14698569923)) (lf 1126034063100707004)) (node (node (lf 12147990677) (lf 16644833320) (lf 12147990677) (lf 12147990677)) (node (lf 34638441930791) (lf 1130512369932877872) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350171) (lf 7969732118148251156512) (lf 122610379350171) (lf 122610379350171)) (lf 3244331)) (node (node (lf 121506572230797) (lf 8043744288718243676218) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 7010456377123196321800) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 8781650069469870669862) (lf 128108474179749) (lf 128108474179749)) (lf 3244383))) (node (node (node (lf 1597587) (lf 12214951990) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1130488177992351752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053954476615417994) (lf 738667307521572876) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1085498367919587504)) (node (node (lf 647185) (lf 1008906382558543900) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1130525562596212762) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 999890383049900054) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293449)) (node (node (lf 12416360585) (lf 8043744281021662281772) (lf 12416360585) (lf 12416360585)) (node (lf 1107986675685277862) (lf 1130525565012131902) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305037) (lf 7305703376888051138596) (lf 15101305037) (lf 15101305037)) (lf 3506485)) (node (node (lf 4228128799) (lf 16644522042) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 7010510420318724866056) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 8191246178216592326704) (lf 128108608413863) (lf 128108608413863)) (lf 3539307))) (node (node (node (lf 11074084997) (lf 1053954470104891403) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 1130491476795719692) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738445) (lf 7969903243938975268876) (lf 14832738445) (lf 14832738445)) (lf 2040053)) (node (node (lf 2214731785) (lf 126454307012636) (lf 2214731785) (lf 2214731785)) (node (lf 16107577488) (lf 1130494776941264932) (lf 16107577488) (lf 16107577488)) (node (lf 1108007568553951430) (lf 999917870841004054) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211543)) (node (node (lf 50031738707987) (lf 119858847760436) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814629402) (lf 1130534362850115672) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708973726) (lf 999890383049932838) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227973)) (node (node (lf 2214846493) (lf 126458065109076) (lf 2214846493) (lf 2214846493)) (node (lf 125908377247941) (lf 8560081958509419560968) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835916005) (lf 8560172060188781084734) (lf 136904835916005) (lf 136904835916005)) (lf 85771235426332))) (node (node (node (lf 1188959098322862084) (lf 14630871130) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32438613270563) (lf 137998641741844) (lf 32438613270563) (lf 32438613270563)) (node (lf 1843345) (lf 7969714097152671875092) (lf 1843345) (lf 1843345)) (lf 136904835801273)) (node (node (lf 1812127763) (lf 963872580610506792) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1130514568285077542) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930389) (lf 8191102050933888303130) (lf 136904298930389) (lf 136904298930389)) (lf 3211553)) (node (node (lf 8043618171440365453450) (lf 8412679167994082541622) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341807) (lf 693629111150755848) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 7453340380972290916390) (lf 15504023779) (lf 15504023779)) (lf 3490125)) (node (node (lf 15235063971) (lf 1035951074228093018) (lf 15235063971) (lf 15235063971)) (node (lf 1630405) (lf 8560289124092278980616) (lf 1630405) (lf 1630405)) (node (lf 1126029664987136202) (lf 8560289158177139441734) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 16106455051)))) (node (node (node (node (lf 1138821) (lf 12080021515) (lf 1138821) (lf 1138821)) (node (lf 1026919682161262724) (lf 16107995236) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 50032947060803) (lf 1044912086343401484) (lf 50032947060803) (lf 50032947060803)) (lf 131957436268774)) (node (node (lf 81000833945388945089052676) (lf 16644964491) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 138004279394326) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734814781461) (lf 972862187813158934) (lf 46734814781461) (lf 46734814781461)) (lf 3219847)) (node (node (lf 14295670933) (lf 136355146186792) (lf 14295670933) (lf 14295670933)) (node (lf 34638307581975) (lf 1130531061630828592) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 7969786161343779700768) (lf 122610245001371) (lf 122610245001371)) (lf 3375405)) (node (node (lf 103914654638221) (lf 8634058113476532584506) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570650179) (lf 8191047997842755108872) (lf 5570650179) (lf 5570650179)) (node (lf 9003056068993060733092) (lf 972888576092618794) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3514795))) (node (node (node (lf 872488965) (lf 1053944574500093959) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 1130500272620437512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 8560027917512914272268) (lf 1679437) (lf 1679437)) (lf 2007251)) (node (node (lf 647215) (lf 112160655638556) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 1130494776672829472) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 972874282441244694) (lf 52232775721031) (lf 52232775721031)) (lf 3244301)) (node (node (lf 14563942537) (lf 125355869110316) (lf 14563942537) (lf 14563942537)) (node (lf 3825655861) (lf 1130525565414785092) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 8560118002699601379364) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 6375596059) (lf 1117018065604477004) (lf 6375596059) (lf 6375596059)) (node (lf 11953940561512599404548) (lf 8191102041038283653128) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143297191) (lf 8560262124484747264048) (lf 131407143297191) (lf 131407143297191)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 14227767307) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 1130500272888872972) (lf 31338833158153) (lf 31338833158153)) (node (lf 6375989323) (lf 693635708220522516) (lf 6375989323) (lf 6375989323)) (lf 2023543)) (node (node (lf 10805715085) (lf 16644276252) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1130512369127571492) (lf 3959873587) (lf 3959873587)) (node (lf 189121973370964) (lf 6125039693076896153626) (lf 189121973370964) (lf 189121973370964)) (lf 3326231)) (node (node (lf 85232590957989897410068490) (lf 126455917625396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227824150620029082) (lf 5460866824533992112136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321437) (lf 7969786164642314584102) (lf 15101321437) (lf 15101321437)) (lf 3227975)) (node (node (lf 123705863954589) (lf 8634058128869695373398) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 7453340364479616499720) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 8781541996272953114686) (lf 16712016103) (lf 16712016103)) (lf 136349911965724))) (node (node (node (lf 1122437) (lf 1835019) (lf 1122437) (lf 1122437)) (node (lf 90068884532267570048622602) (lf 1130514567077117972) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 6789149498030877360148) (lf 5839167571) (lf 5839167571)) (lf 9187586568371679461560)) (node (node (lf 12013756563) (lf 136353132675112) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 138000520839210) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885013) (lf 972862187813290010) (lf 16711885013) (lf 16711885013)) (lf 3195173)) (node (node (lf 18143888236557) (lf 1117012566569861174) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819316918) (lf 792708304429301768) (lf 12819316918) (lf 12819316918)) (node (lf 15772475619) (lf 8781505954281794551846) (lf 15772475619) (lf 15772475619)) (lf 3490133)) (node (node (lf 29139809902627) (lf 126458467762266) (lf 29139809902627) (lf 29139809902627)) (node (lf 1777863) (lf 5903624713299868942348) (lf 1777863) (lf 1777863)) (node (lf 15906726093) (lf 8781695125257353756746) (lf 15906726093) (lf 15906726093)) (lf 810742494416699403))))) (node (node (node (node (node (lf 286725) (lf 1035922481624170540) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 15302656100) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777861) (lf 6789068428839538032652) (lf 1777861) (lf 1777861)) (lf 15906676941)) (node (node (lf 352267) (lf 15301959780) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 137999715434518) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 7305793440084505690132) (lf 14430150867) (lf 14430150867)) (lf 2056429)) (node (node (lf 10182836931262867980292) (lf 1026938369496236072) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996881045) (lf 138002265882666) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 7231979445490303877146) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 1279038238836817932) (lf 126456051843126) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228325409) (lf 972852292208476168) (lf 4228325409) (lf 4228325409)) (node (lf 8634112179769926238370) (lf 8560181054193896308774) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359067))) (node (node (node (lf 1204359) (lf 981884783653765174) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 16644882534) (lf 56627600613411) (lf 56627600613411)) (node (lf 99739700883462732043010058) (lf 7453178237092054122508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040935654)) (node (node (lf 7527046280383705464964) (lf 963856087935942684) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 137999044395034) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522401300) (lf 792723697592205334) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293443)) (node (node (lf 10256777031044682629126) (lf 98967589650476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 1130525564609478712) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 6494001601647080685604) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178801)) (node (node (lf 8117288054694580748428) (lf 8486529196882861523002) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235326147) (lf 6789140484234552836104) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 7010591507102250238000) (lf 61029942616103) (lf 61029942616103)) (lf 3539301))) (node (node (node (lf 2483134469) (lf 136351925231674) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 1130525561388253192) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980293) (lf 909804095509184524) (lf 13758980293) (lf 13758980293)) (lf 2056419)) (node (node (lf 1302667) (lf 1026943870812586012) (lf 1302667) (lf 1302667)) (node (lf 3288703017) (lf 1130511269347491872) (lf 3288703017) (lf 3288703017)) (node (lf 122609976631495) (lf 999903577189629974) (lf 122609976631495) (lf 122609976631495)) (lf 3244303)) (node (node (lf 118759605141652) (lf 8043600170231632674868) (lf 118759605141652) (lf 118759605141652)) (node (lf 136901614297269) (lf 1130531063107223622) (lf 136901614297269) (lf 136901614297269)) (node (lf 1576312102153994270) (lf 8560199067492894195748) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3506491)) (node (node (lf 12819112095) (lf 8486466160781729382484) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 972852292208640008) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 8560145035292481929272) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391859))) (node (node (node (lf 319495) (lf 14362001419) (lf 319495) (lf 319495)) (node (lf 57727649128457) (lf 1130531059214909452) (lf 57727649128457) (lf 57727649128457)) (node (lf 1843405) (lf 7010456383720266088468) (lf 1843405) (lf 1843405)) (lf 16712130775)) (node (node (lf 1187977) (lf 136351521865768) (lf 1187977) (lf 1187977)) (node (lf 12550856883) (lf 137999849701414) (lf 12550856883) (lf 12550856883)) (node (lf 14564384981) (lf 7969732114849716273178) (lf 14564384981) (lf 14564384981)) (lf 3293467)) (node (node (lf 120409073885339) (lf 8412553067204515938358) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 6493884492663606050824) (lf 12685107373) (lf 12685107373)) (node (lf 15101304993) (lf 7305739406784581795878) (lf 15101304993) (lf 15101304993)) (lf 3195211)) (node (node (lf 1335331) (lf 15034138710) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 7453376393276635529224) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 8560289153779092930622) (lf 1925227) (lf 1925227)) (lf 100064886702120)))) (node (node (node (node (lf 286731) (lf 11543085067) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 1966304) (lf 125906229436579) (lf 125906229436579)) (node (lf 1908953) (lf 7453151215494289850380) (lf 1908953) (lf 1908953)) (lf 1957999)) (node (node (lf 1663115) (lf 15436177510) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 138001057775638) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698602707) (lf 7969903248337021779988) (lf 14698602707) (lf 14698602707)) (lf 1941725)) (node (node (lf 14295408787) (lf 1053962166686400552) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 138004682096682) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224209946) (lf 7969903251635556663322) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522857)) (node (node (lf 103914386186389) (lf 8043699252721969889338) (lf 103914386186389) (lf 103914386186389)) (node (lf 3825606689) (lf 6125012661583527231496) (lf 3825606689) (lf 3825606689)) (node (lf 1603338648727339044) (lf 8191327237512327004198) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539291))) (node (node (node (lf 1335435) (lf 131953609588747) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1130480481410842632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 7010483400919983849484) (lf 129207314784459) (lf 129207314784459)) (lf 132507057856689)) (node (node (lf 139271) (lf 1080958479038251036) (lf 139271) (lf 139271)) (node (lf 3288719403) (lf 1130512368456482842) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 855775192826560534) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 10805747849) (lf 102266124582956) (lf 10805747849) (lf 10805747849)) (node (lf 855785096552530086) (lf 1130512370872401982) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832853197) (lf 8560036937906308562980) (lf 14832853197) (lf 14832853197)) (lf 3391797)) (node (node (lf 1302559) (lf 1117021362931449914) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 747672307753074696) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 8560145030894435418160) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359083))) (node (node (node (lf 4630814725) (lf 963882476215304203) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 1130484879725854732) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793849541) (lf 7969822179145682452492) (lf 121509793849541) (lf 121509793849541)) (lf 1859763)) (node (node (lf 1140957193) (lf 1117018062383251484) (lf 1140957193) (lf 1140957193)) (node (lf 11879678096) (lf 1130525562998865952) (lf 11879678096) (lf 11879678096)) (node (lf 1108007568621101266) (lf 1044943972181000214) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3178773)) (node (node (lf 32437539397651) (lf 102266661453876) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 1130531063375659082) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 828753594659717158) (lf 123710025162911) (lf 123710025162911)) (lf 3547567)) (node (node (lf 14966841503) (lf 1035951073825439828) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 7305703361494888349704) (lf 15369674949) (lf 15369674949)) (node (lf 57731273498665) (lf 7969903268128231079992) (lf 57731273498665) (lf 57731273498665)) (lf 3219847))) (node (node (node (lf 1630343) (lf 131956025802763) (lf 1630343) (lf 1630343)) (node (lf 89464347826474012186542088) (lf 1130491477332590612) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15101173905) (lf 720657307058569236) (lf 15101173905) (lf 15101173905)) (lf 16577650871)) (node (node (lf 1204243) (lf 123157516566568) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1130507971215212582) (lf 12550824083) (lf 12550824083)) (node (lf 1777879) (lf 7305658335394219212826) (lf 1777879) (lf 1777879)) (lf 3490077)) (node (node (lf 6862900449933387776138) (lf 112162400469046) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 8559919828922833928200) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 8560118003799113007142) (lf 6913040483) (lf 6913040483)) (lf 3375437)) (node (node (lf 87650737709102135901454371) (lf 128657222615126) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15503777987) (lf 7969903241739952013320) (lf 15503777987) (lf 15503777987)) (node (lf 9224444023324234498250) (lf 8781560015069509140550) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 125353654517800)))) (node (node (node (node (lf 548899) (lf 1053941275965161483) (lf 548899) (lf 548899)) (node (lf 810742502000967812) (lf 1117021365750022244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 8781316788803793485836) (lf 1663051) (lf 1663051)) (lf 1648378493627121710)) (node (node (lf 42334217707533) (lf 15704580202) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 138002265882646) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 747682203089190934) (lf 14698569875) (lf 14698569875)) (lf 3162371)) (node (node (lf 14295474325) (lf 1835048) (lf 14295474325) (lf 14295474325)) (node (lf 34638441930775) (lf 1130514568956166192) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733373595) (lf 6789149504627947126816) (lf 121510733373595) (lf 121510733373595)) (lf 3260715)) (node (node (lf 88521223348365) (lf 8412679170193105797178) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 7305604282303086018568) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 855780690384781354) (lf 130307497435301) (lf 130307497435301)) (lf 3277151))) (node (node (node (lf 1597603) (lf 981886982408585274) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 1130491476527284232) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053962173263995018) (lf 7305649320498383061004) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 679987)) (node (node (lf 253963) (lf 100066027552796) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 1130531060154433562) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 118753161723926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 14563844233) (lf 117659287601196) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974287311014) (lf 1130531062570352702) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101304989) (lf 7969786163542802956324) (lf 15101304989) (lf 15101304989)) (lf 3522869)) (node (node (lf 6375612447) (lf 116561923440716) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 7305658325498614562824) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 8560181059691454447664) (lf 131407143526567) (lf 131407143526567)) (lf 3162479))) (node (node (node (lf 10000375941) (lf 131955086163979) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061861) (lf 1130493675819008012) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906480269) (lf 8191327223218675843084) (lf 15906480269) (lf 15906480269)) (lf 2007269)) (node (node (lf 3288473609) (lf 1117021360918183964) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 137999715483684) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1044953867785797654) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 136354475704372) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 1130531064717836382) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269373598) (lf 6789194543922755797030) (lf 123160269373598) (lf 123160269373598)) (lf 3342661)) (node (node (lf 2214830097) (lf 128657088397396) (lf 2214830097) (lf 2214830097)) (node (lf 117111747289221) (lf 7010591485112017682440) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257893) (lf 7969885257028256448574) (lf 15638257893) (lf 15638257893)) (lf 1026906486276390940))) (node (node (node (lf 9740061023700435124228) (lf 16107962379) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 1130500273425743892) (lf 58827831877675) (lf 58827831877675)) (node (lf 1974417) (lf 7305649324896429572116) (lf 1974417) (lf 1974417)) (lf 1121531563521933528)) (node (node (lf 10403094675) (lf 123157785034792) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112869924) (lf 1130525563401519142) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15101272277) (lf 882790193923702810) (lf 15101272277) (lf 15101272277)) (lf 3244321)) (node (node (lf 8043618172539877081226) (lf 8486466144289054965814) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732412989545260630046) (lf 738665108095549448) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772459235) (lf 7969849215037097885734) (lf 15772459235) (lf 15772459235)) (lf 3539277)) (node (node (lf 12013854883) (lf 15034171482) (lf 12013854883) (lf 12013854883)) (node (lf 14564253893) (lf 8781695088973470040072) (lf 14564253893) (lf 14564253893)) (node (lf 1126030764498763978) (lf 8781650087062056714310) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 16644137000)))) (node (node (node (node (lf 1204357) (lf 12080734260) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 16644866148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829040083011) (lf 6125012663782550487052) (lf 58829040083011) (lf 58829040083011)) (lf 131957436268774)) (node (node (lf 81000834017446539126980612) (lf 1966215) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 138004682096662) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 999883785980035094) (lf 48933972254741) (lf 48933972254741)) (lf 3227907)) (node (node (lf 99516339626117) (lf 15704342568) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 1130534360165761072) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 7969849211738563002400) (lf 120410684874907) (lf 120410684874907)) (lf 3440941)) (node (node (lf 121506840682637) (lf 1117012566838296634) (lf 121506840682637) (lf 121506840682637)) (node (lf 6644392003) (lf 7969714090555602108424) (lf 6644392003) (lf 6644392003)) (node (lf 9003074083391570215076) (lf 1044946171204288554) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375461))) (node (node (node (lf 1409359877) (lf 1053944576446644282) (lf 1409359877) (lf 1409359877)) (node (lf 126456052375686) (lf 1130504670667014152) (lf 126456052375686) (lf 126456052375686)) (node (lf 42336231399437) (lf 6494001588452941152268) (lf 42336231399437) (lf 42336231399437)) (lf 2056439)) (node (node (lf 81605370723245044590002182) (lf 1008922875233206300) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 137999447048224) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 999895880608120854) (lf 52232775720983) (lf 52232775720983)) (lf 3260685)) (node (node (lf 14564139169) (lf 128654404042796) (lf 14564139169) (lf 14564139169)) (node (lf 31339772813353) (lf 1130534361507938372) (lf 31339772813353) (lf 31339772813353)) (node (lf 8265136760400524181660) (lf 7305793448880598712356) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3359035)) (node (node (lf 4228112407) (lf 125358016593996) (lf 4228112407) (lf 4228112407)) (node (lf 11953940565910645915652) (lf 8560036922513145774088) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135805189808295) (lf 8560289146082511536176) (lf 135805189808295) (lf 135805189808295)) (lf 3309935))) (node (node (node (lf 13221666949) (lf 981902375571374166) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 1130507969470382092) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449731147) (lf 972858889278242836) (lf 7449731147) (lf 7449731147)) (lf 7986798679)) (node (node (lf 11879456909) (lf 963864884028997672) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 1130514568150859812) (lf 12282405043) (lf 12282405043)) (node (lf 23086178390) (lf 720660605593452570) (lf 23086178390) (lf 23086178390)) (lf 3162395)) (node (node (lf 102815008792731) (lf 128654940913716) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004373065261210) (lf 630578716099051528) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123710025212065) (lf 8191147093527231856678) (lf 123710025212065) (lf 123710025212065)) (lf 3260743)) (node (node (lf 15100813471) (lf 119861129461846) (lf 15100813471) (lf 15100813471)) (node (lf 56630687883331) (lf 7969849198544423469064) (lf 56630687883331) (lf 56630687883331)) (node (lf 136905372803301) (lf 7969903271426765963326) (lf 136905372803301) (lf 136905372803301)) (lf 10469212171))) (node (node (node (lf 1187977) (lf 1053967664244621323) (lf 1187977) (lf 1187977)) (node (lf 90068884532267569981440010) (lf 1130525562193559572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 972858889278406676) (lf 6107603027) (lf 6107603027)) (lf 1121530463204868280)) (node (node (lf 14161240211) (lf 123159530078248) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112755220) (lf 138001057775658) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16711950553) (lf 1071941381091835930) (lf 16711950553) (lf 16711950553)) (lf 3227941)) (node (node (lf 15944730714125) (lf 119858981978166) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819316894) (lf 855758700152012808) (lf 12819316894) (lf 12819316894)) (node (lf 15504007363) (lf 7305793449980110340134) (lf 15504007363) (lf 15504007363)) (lf 3178841)) (node (node (lf 55528088969251) (lf 128657491050586) (lf 55528088969251) (lf 55528088969251)) (node (lf 1908935) (lf 6051198665889813790732) (lf 1908935) (lf 1908935)) (node (lf 15906726061) (lf 8560289168072744091736) (lf 15906726061) (lf 15906726061)) (lf 837764098019508268))))) (node (node (node (node (node (lf 548869) (lf 1053936877918584843) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 15436873830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1908933) (lf 7010429357724455305228) (lf 1908933) (lf 1908933)) (lf 15906676909)) (node (node (lf 614411) (lf 1053968765970890854) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 137999849668630) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 7969876226739257507860) (lf 14698586323) (lf 14698586323)) (lf 2056413)) (node (node (lf 10182981046450943836164) (lf 136353803845672) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424759972) (lf 138003205521450) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909840411) (lf 7969849208440028119066) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 88521223397525) (lf 128655075131446) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228259873) (lf 999873890375352328) (lf 4228259873) (lf 4228259873)) (node (lf 1876069) (lf 7969903258232626429990) (lf 1876069) (lf 1876069)) (lf 3440987))) (node (node (node (lf 1335431) (lf 123157516566539) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 16108044394) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 7969687071156861091852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194345)) (node (node (lf 7527046286980976582794) (lf 123155771621404) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062952877965025420) (lf 1130500273828397082) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 119311307530437) (lf 972867685371379734) (lf 119311307530437) (lf 119311307530437)) (lf 3318163)) (node (node (lf 10256777044238822162438) (lf 8486322023603420708908) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 1130531062167699512) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 6789149506826970382372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244337)) (node (node (lf 8117414157133615939732) (lf 125356808634426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 7305649318299359805448) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 8560118009296671146032) (lf 57731273252903) (lf 57731273252903)) (lf 3359079))) (node (node (node (lf 4630618117) (lf 12483354682) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 1130531058946473992) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738507) (lf 972854491231895564) (lf 14832738507) (lf 14832738507)) (lf 2056403)) (node (node (lf 1302663) (lf 1035951070067343388) (lf 1302663) (lf 1302663)) (node (lf 3288670225) (lf 1130512368859136032) (lf 3288670225) (lf 3288670225)) (node (lf 135804653068487) (lf 1044939574134423574) (lf 135804653068487) (lf 135804653068487)) (lf 3260687)) (node (node (lf 118759605043336) (lf 1008906384169156660) (lf 118759605043336) (lf 118759605043336)) (node (lf 16711622839) (lf 1130534361642156102) (lf 16711622839) (lf 16711622839)) (node (lf 12913148743045081579550) (lf 8191327236412815376420) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3277119)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 999873890375516168) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266164902) (lf 7453376419664914595896) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619))) (node (node (node (lf 581639) (lf 1053962166686400519) (lf 581639) (lf 581639)) (node (lf 57728185999369) (lf 1130534357749841932) (lf 57728185999369) (lf 57728185999369)) (node (lf 1974477) (lf 7305604288900155785236) (lf 1974477) (lf 1974477)) (lf 16712130743)) (node (node (lf 11879587985) (lf 12080021544) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 1130500274633703462) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930391) (lf 747682203357724698) (lf 136904298930391) (lf 136904298930391)) (lf 3375389)) (node (node (lf 120407194820755) (lf 8486340043499488362550) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107357) (lf 7305541231908302716936) (lf 12685107357) (lf 12685107357)) (node (lf 15101272225) (lf 7453313359374526644262) (lf 15101272225) (lf 15101272225)) (lf 3260747)) (node (node (lf 2617548835) (lf 8486529212276024311894) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511622) (lf 7969885227341442498568) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030076604459) (lf 8781695118660283990078) (lf 61030076604459) (lf 61030076604459)) (lf 102263641554984)))) (node (node (node (node (lf 548875) (lf 11543863340) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 2031840) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777801) (lf 7969660049559096819724) (lf 1777801) (lf 1777801)) (lf 61030076833871)) (node (node (lf 1155085) (lf 131957099675659) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 138001460477974) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134467) (lf 8191327227616722354196) (lf 14430134467) (lf 14430134467)) (lf 1941693)) (node (node (lf 99516339626131) (lf 136354072313896) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 1130504673351368752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558295504352788506) (lf 8191327230915257237530) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162411)) (node (node (lf 121506572230805) (lf 8633995063081749282874) (lf 121506572230805) (lf 121506572230805)) (node (lf 401441) (lf 693629112224530440) (lf 401441) (lf 401441)) (node (lf 13134550210374361710628) (lf 8560262118987189125158) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3162463))) (node (node (node (lf 1597579) (lf 136351656796214) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1130484879457419272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314768067) (lf 7305631306099873546252) (lf 129207314768067) (lf 129207314768067)) (lf 16175177905)) (node (node (lf 253969) (lf 94568469331996) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 1130514567479771162) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 891803990382395414) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227913)) (node (node (lf 12416458901) (lf 112161729380396) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925158) (lf 1130514569895690302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 909817289648717860) (lf 14832853149) (lf 14832853149)) (lf 3424565)) (node (node (lf 2214846491) (lf 128655343566906) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 6494001586253917896712) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 7305793455477668479024) (lf 131407277777095) (lf 131407277777095)) (lf 3441003))) (node (node (node (lf 9463472261) (lf 1026932871938015243) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 137998104707084) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 7969849200743446724620) (lf 112713566560397) (lf 112713566560397)) (lf 1728691)) (node (node (lf 2214731789) (lf 125354795368476) (lf 2214731789) (lf 2214731789)) (node (lf 16107577516) (lf 1130531060557086752) (lf 16107577516) (lf 16107577516)) (node (lf 1108004270019068102) (lf 1071965570347876374) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195157)) (node (node (lf 50029725442067) (lf 116560312827956) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 1130534361910591562) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099679) (lf 855775192826593318) (lf 122610245099679) (lf 122610245099679)) (lf 3178821)) (node (node (lf 999903581619609754) (lf 15034122324) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14295801989) (lf 7969786148149640167432) (lf 14295801989) (lf 14295801989)) (node (lf 197919140249640) (lf 8191327247407931654200) (lf 197919140249640) (lf 197919140249640)) (lf 3416479))) (node (node (node (lf 1122313) (lf 14630838362) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 1130493676355878932) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174915729) (lf 7010483405318030360596) (lf 16174915729) (lf 16174915729)) (lf 1117028512710705334)) (node (node (lf 1543675923) (lf 136351656099880) (lf 1543675923) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 1130511269750145062) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711885015) (lf 7453232287984164061210) (lf 16711885015) (lf 16711885015)) (lf 3522845)) (node (node (lf 8043492070650799079562) (lf 1008922876978036790) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 6124985639985762959368) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 8781478932684030279718) (lf 7181475939) (lf 7181475939)) (lf 3440973)) (node (node (lf 11208532131) (lf 136355549724758) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 8191264170624869285896) (lf 15503909063) (lf 15503909063)) (node (lf 1126030764565946594) (lf 8560262136579375169606) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 126452897726504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131953475354635) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 128658162139236) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 50033081294923) (lf 693631310174011404) (lf 50033081294923) (lf 50033081294923)) (lf 1648378493358686254)) (node (node (lf 42334217805837) (lf 15704612970) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 138003205521430) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 84665214124054) (lf 1744981) (lf 1744981)) (lf 3187075)) (node (node (lf 12147925125) (lf 15301640232) (lf 12147925125) (lf 12147925125)) (node (lf 31339772698647) (lf 1130522265537675312) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066955) (lf 909815090625462304) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 103914654638229) (lf 117660227125306) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730115) (lf 7453178234893030866952) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229124) (lf 909823886718533674) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 981886982677020730) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100066766635142) (lf 1130494775062216712) (lf 100066766635142) (lf 100066766635142)) (node (lf 8634058123378647646346) (lf 7969732107153134878732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1666396739890462770)) (node (node (lf 647179) (lf 8043618171436002656284) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 1130534358689366042) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 855780690384781334) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178765)) (node (node (lf 14564139157) (lf 8634058105779951190060) (lf 14564139157) (lf 14564139157)) (node (lf 1107989974220161190) (lf 1130534361105285182) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 8560081973902582349860) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 2080595991) (lf 117661435084876) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 7453232278088559411208) (lf 55531042021381) (lf 55531042021381)) (node (lf 127008828350631) (lf 7969903263730184568880) (lf 127008828350631) (lf 127008828350631)) (lf 3244399))) (node (node (node (lf 11074117765) (lf 1053958868151468043) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 1130494775330652172) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 8560262104693537964044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007253)) (node (node (lf 3288604689) (lf 128653330300956) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1130500274499485732) (lf 3691421747) (lf 3691421747)) (node (lf 189121973370964) (lf 1071975465952673814) (lf 189121973370964) (lf 189121973370964)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 15033860148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 1130534363252768862) (lf 105016045559963) (lf 105016045559963)) (node (lf 123160269340830) (lf 7010555472807673069606) (lf 123160269340830) (lf 123160269340830)) (lf 3162439)) (node (node (lf 1297054836638056464) (lf 16107864148) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125908377182341) (lf 8560117987306438590472) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803303) (lf 8191246185913173721150) (lf 136905372803303) (lf 136905372803303)) (lf 1035913685531148316))) (node (node (node (lf 1188972292462395396) (lf 16644833419) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 90067113590792198824411146) (lf 1130507970007253012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429389968) (lf 7969732111551181389844) (lf 131956429389968) (lf 131956429389968)) (lf 1121531563521933496)) (node (node (lf 12013707411) (lf 131953878057000) (lf 12013707411) (lf 12013707411)) (node (lf 1387139475112869908) (lf 1130531060959739942) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16711885013) (lf 891797393312661530) (lf 16711885013) (lf 16711885013)) (lf 3277089)) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (node (lf 105015911309471) (lf 747672307484508168) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 8191210143922015158310) (lf 15369789635) (lf 15369789635)) (lf 3375445)) (node (node (lf 15235080355) (lf 1117018066544001114) (lf 15235080355) (lf 15235080355)) (node (lf 15637995717) (lf 666609712141336588) (lf 15637995717) (lf 15637995717)) (node (lf 16175177963) (lf 8191327257303536304202) (lf 16175177963) (lf 16175177963)) (lf 327691)))) (node (node (node (node (lf 1335429) (lf 837769590141796359) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049348) (lf 1080992568865276006) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979623499) (lf 693631311247785996) (lf 58829979623499) (lf 58829979623499)) (lf 131957436268774)) (node (node (lf 112711552966797) (lf 1966091) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 1130491477735243802) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522516036) (lf 855771894291628054) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3252619)) (node (node (lf 7822230220957683957892) (lf 16644964392) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 1130507972423172152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 8560145022098342395936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457325)) (node (node (lf 103914386137229) (lf 119859250413626) (lf 103914386137229) (lf 103914386137229)) (node (lf 13356277955) (lf 8191075019440519381000) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041038983332) (lf 999917870841004074) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424613))) (node (node (node (lf 2483101701) (lf 1053944576715079738) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1130507969201946632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 182524098199620) (lf 6789149493632830849036) (lf 182524098199620) (lf 182524098199620)) (lf 2023651)) (node (node (lf 1187979) (lf 116558702215196) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 1130500274231050272) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 972878680487821334) (lf 48934106488855) (lf 48934106488855)) (lf 3293453)) (node (node (lf 14564139145) (lf 16107536428) (lf 14564139145) (lf 14564139145)) (node (lf 3825655849) (lf 1130514570432561222) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 8191237164420267802660) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 6375596055) (lf 128656551526476) (lf 6375596055) (lf 6375596055)) (node (lf 13758931139) (lf 8781397851398063046664) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 7305766438277950718008) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 981902375839809622) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 1130512367516958732) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 1044916484389912596) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 1187981) (lf 11543085096) (lf 1187981) (lf 1187981)) (node (lf 12550840499) (lf 1130525563267301412) (lf 12550840499) (lf 12550840499)) (node (lf 123709622509781) (lf 7010483408616565243930) (lf 123709622509781) (lf 123709622509781)) (lf 3195163)) (node (node (lf 120407194837147) (lf 16107601972) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126003273486450842) (lf 5682227753418909384712) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321433) (lf 8560081975002093977638) (lf 15101321433) (lf 15101321433)) (lf 3293511)) (node (node (lf 15100813469) (lf 1026943874704900182) (lf 15100813469) (lf 15100813469)) (node (lf 56630687948871) (lf 8191210127429340741640) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145189) (lf 8560199081786545356862) (lf 16175145189) (lf 16175145189)) (lf 10470121500))) (node (node (node (lf 1138699) (lf 131956696973323) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1130534358286712852) (lf 1417261) (lf 1417261)) (node (lf 5704933443) (lf 7969786154746709934100) (lf 5704933443) (lf 5704933443)) (lf 2056427)) (node (node (lf 945853788618653843) (lf 1026937269984591912) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 99517816152213) (lf 138001460477994) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843417) (lf 7969786158045244817434) (lf 1843417) (lf 1843417)) (lf 3162407)) (node (node (lf 18143888187405) (lf 15033876534) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819284126) (lf 882780298318888968) (lf 12819284126) (lf 12819284126)) (node (lf 15504007331) (lf 7453376409769309945894) (lf 15504007331) (lf 15504007331)) (lf 3227993)) (node (node (lf 29140078370853) (lf 16107913306) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630345) (lf 6124985642184786214924) (lf 1630345) (lf 1630345)) (node (lf 16175177957) (lf 8781695136252470034526) (lf 16175177957) (lf 16175177957)) (lf 918828887084204043))))))
set_option maxRecDepth 524288 in
private def p28593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fc7318a9f15062b34079806308c61a6c05e8ac90d8a38bc34f8ac70daa13040954e95951a2c9403184630179398e04486810cfe0e3454680630d363a145914e5f838a07240e681ad0d062bec5528a8916122af4159808301e6018c23180d7017a1b1434f86d51d720dea49bc06b04e30c9411b40098d121a1404482a304de1a1c340867f003e00c401a8e931cc639f406181ad039a071405280a10872069c21d81771cbe00c474981e50d121a14151808505723a540318009126e2a9c58c8b1501e6118c28385e7085209c40ab46e38f761b8a49bc25704aa0a0434d8b230266290a34dc2b9010a1a0433f845d0bce24dc13c87110d361b0c05e80d7153e141c566400995ae2a8455c8adf15ba03cc06b8008961f3aac51d825b161d3aae12b825514793a56344868505461a0c73d8381064a2a345458255150939ee0188e93006a1a0433f81cd08722a2c5428a81152a2a6414085e70a0e24da72fce5f1511398e00f86890d0a0224151826f11be24747318a891d56029421d8089006a1a0433f843900623a4c55281b7003e01ac05080c902ee07340e28e5e923b19fc48e4e638d0609d447c4e5f957a2bec5528b09160a035c159808301e600262318507001109be341837b1d2a09bc5718b0d03d20c4454e80631d3a2b4473d8ebf02461b4c34d8699010a02247618e63009a00fc72f8b3c9cc71a0433f8017072610dc5a783970732398c59e4ec383d20214228844b167a2d3c0268397002d3b062d083e89d7f03b40798e93156d3af6341832506f53a461378ae315f23a441228247149210445ac4e918d063a440d6837c9d232be458682b504de2b8c0f386831cfa072454e8ab701e60dec03283111d211a8e35186d702453a5e15780650d0602f4362869f06f61c0c188822a84df3a541378683052a2c3458e8085055a39f40d681cd039207145ab8a9d156e2b44737806301ae02f4362869f0e063af457c8e971cf23ade188837a9d2f035c125824914922ca475b8e969d7b39f40d68e9504de2c340428295163a0ab40e68b571cde2a7403181c515a2035c05e86c50d3e1b540e48ab701e6031c0f78ebb846e3ae618881229d0f3a1c37f4eb7827204cc568817914fd3ad60db81229d6706247514eb1807a01c2753c7cb0dfd3a5674a80c51cf93a565338e9d15a2033c0408b0d1d4e39f406381cd03922d5c54e8ab702f603cc0318e6f1cf63a5c05e82b515f208dc18881231d2a1b42753ce7d14ce09bc74e8ad100623a4c55b817b161a1a2434282a903de2be415a8065006a033c73d80810d0219fc0e6843916ae2a745a78e6f01e6141c7534eaf8f9a1b7a756c6890d0a0a9a755c68301860df2137ce9d04dd3aa63e587569d4f055c05e8ea58dbe20063e686c28013055c36f86e30d361a8c3618767017a0024212426f90022c340428ad11cf639f406180c5039a07245ab8a9d156e39bc73980f304de033c0698a671492013c052843b089611445a78b3d0a0e0e5c0ab842504e31b8c3dd876684df018c04286830cfe3a5c05e826f04e226ba751c6830d023a8604581709ce739cc0bd808914cd3a7e06182cc9d3b1a0c74dc1c506f93a6605e8e978d823a5634b86f103ad3a4e0e48e5a9d23048c1158e8f8dae1eec3824e8d824601c4745c6d11d0f1f2c3554e7f8f9a1b3a73ac63105a1200673e8e87100124ce1a1821690031a044008e7f0cfe191c31e80c3039a07240e28b57153a2adc0798e75169e38bc5a384d3098224ca744c7d10f853a1e340867f0c8e18f40e681c916ae2a7455b8507169e38bc5a384d3098224d2742c44b08693a0e35387069d031c1c05e86a70d91085e10b801f043d39fe0d68e7d8d060df273dc1b1153939e60f5822a8e4b02f43928e778f961b0273acab715a239cc73780830d121a1c34085071156055c0d481a70dc6015405286a308761d9c212839708a22cf2739c17702f205ec53f8a671ce301540504e6f8d0219fc22f845b1cdb2d1c7178b4e9cd739945714e698d06030c1c04e6780d639960f782369cc70fcc5a34e6180d607bc11c4e5f8812292272ec021006a085272dc6830d02396604581749caf19fc3124e558cae0f2429b84ae9c8b391439e4e538cae138c33c4e5183ea07dc3284e4f8ca613dc2ed86748e5b1f3c3964e4d8cb20b741844e4b9c4600da724c3670226392239bc7d10e6d392632982df06920c22723c657090a139429c8115096139163e8872a9c870b5c114831e9c831ba43bcc7c90ef11e163c287d10dcd1dde3bb8e3f8fa21e1271ec6530bae19d271dc0e7059938e632985e30ce90d76341835c9c6f1ba4397c7c90e5d38d632a85970d1a12ba719c1f11c5938c61d384309c5f02341d3843886bf1a0c1b2835e9c5b1a0c1af4e2b8eba38a63dd86d69c4f0d8c16f83069c4b071c2aa4e2383e207cc3284e2180da19d4331866507e1387e31f864b099938760e385529c37198c33d478f8f961e3a33ec4fd0cf93866329867c9c2f19fc34189ae89a3042c10480368863023421844cb89a2190426545658aca1a4a2adc55b0d25385652185071489384e1f984ca9c1f02341d08e0e9c23071c2b185549c1f11142184e0d8426083401b4e0b8a760db43494e098a761a4a703c41f0a1d381607e816e9c07192c32082370b89122e244848b006d0d4616d837106a13806114833f04d5) (q (ReplayFast.packedGroup 6 0x1a2431c83090cfe25727a4c717002e1e5c3524f479d7204927a2c7310e171f043854f43803a013c7a0c1ab02e5278e25e89e28e7b3ccc39e4f3f953a3cf631586209c2f10240a149878d121a1c06181c3130e0b3239ec73d1c2d3cc625e853f099a15a44f14987852a06aa39ec91d0c721914342867f0d060dec4c38b1f1e620b6c1a9873d0fa21cac79d834912ba0bd40fc8203142e16642ee8a269e7719fc51449878cfe0cfc4c34f3985b20bda79bc2d906a53cd621c8b2e9e67385c1b88f318cfe261a797c2d905e93cb677f8b2e9e572cbc22e8b369deb010403a4edd83863aca765c08b0d021a0c7654ecf81161a04341803b007a297453b8ecb81ea062c0b946cf8d9e1f343564a3d947a237a593caa50bce2aba51ec2c11d96002451e824904c6098457b8411146d28f61608ecb00123bd4575824b049a28f42088b269d971a0c765837c9c2b38545194ecb9dea19fc34181ad039207340e28625121a3b742dd85b106f60c447678ecb11be117c16182c71e562a3455484c101e63c12795c263071a2b3a794cb2504c62d52793c2ad055e2b92783c45f08b63c1a749c0f51d2539c606180c51ce13c967928f27149a05e45284f2782fe05ec5354f2594da2a7c0be8a529e471a0c1a3837a9e430c0c10a4f1f959206c454a4f0385b23c0a78ecef9150206bc5414f1b824603cc0778a6a9e3302f440087109e2f1f2c3874ef58d060dec1a38940850f0a1c77a8a589e2b3bfc01d80709e271a0433f8b051c5e2c0a74bc1eb1d2d3c46340867f086a3bfc21d803b01353c3e06a80d114590a1e143828315a93c363e386ae9d6301941258eb09e17179c5794f098d0219fc22e84611e0f2bcc7178af09e0b018c05e8ebf02553c0e17a8e4506a53c063e8873c9dff1a0433f808d1c5e10d42258a5e943f168c50f4efd81ae035451a4efb827228e277cc1b1036e2a7a77bc4bd13b53bd61408a549de72bcc2d48b3e9de31f3435c47258e4a0b22744c58d0f3b18dc744879c9ddf015c05047018e023bb63e687109dd7019476f4ee9835e05ec05e809b0d821f2c35b46ff81a20a1c16446a988ba118459f46a78ec202f435486ca8d2f1bfc38386970d4e1aac3af8e5e9dcf1b1405e469f817a1b0436286970d3e1aac3ad8e5f9cbe01d2772c0bd07c61b14771c7c70eb53b8638387970ebd3b7e0f5822c9d0b0224340867f1d093b7634186490c7a0ccc1bd4ed587323a5626083e89cf73acc55f44018d0219fc22e8461162a38bc58942719c5e2d0a004c00904de1a0c1388a591d361002351c0630d451a6e07680f31d262a92200cafb01a202041598683157a0df40d681cd03922a245848e7b154909c6137800904e23ab434180850572100474e837b06fa0c440d681cd03923b5476584631d2a0344141869b071a2a0a34dc0630572021405e86c50d3e1b54091869b01e62aca34dc0630d0219fc0918129002203cc260869b155a38bc5574ed594a6293c5318a5101ae018c48cc4631da923de48c827511ed3b6e03180d504c202f436086c50d2e1a7c35586d51db301c40018122880309bc004868314b63a6c2004ed78d02384276ac0f30d453b4e36a81229da3018c09148ab811a0322200c2b9010a1a0c55f837d019e06b40e681c915162c6473d8aa684e33ab403586890d0e1a0c340867f064a3a741c08237018a06b40e681c9006a07940f781a9087209c42008abf154e296c56b8afb16322c540bd8507050a22aa200c063121a1004768869b05020a0c52a4ed185662b245308aaf1696035c73dc17b08c63a62200c6890d0e06a43408a5915aa2a9455e8b0516120a1c0bd8507115509c60628e7b15110026035800903de09c4004826f0d0639f40d681cd039207141bd831108013b3675f80bc8d471a8c05e4eb98f8e1b52200c40103de01ac11c8ecd1d7216cc323863d09a624247658ecf09822a0c1c68a8c9d9f2b1c1c68b209d972b341c68b249d73243434286810cfe191431e86330b7e38bc74a838d157a3ae45644e9585662a345608aa900c603cc06b81231d2a3afe36a87c70d89100604481ef00ae01ac11c8ecd080210444868ebf1d9628d41c68a3c9d97018c15980d504c22aa474a80f30d471a8c36344018c8a18f42df8401148f3b2c51e8263148d100634286450c720fb420083f9006e05142cb810b04353b3648686450c7a2afc5538afb15162c6415c806301e6118c09186d50d3e1b1405e80d3147610441ff85be9d9709841328b269d9313044ed4ec78d4e1ca2762caa904c228ca75fca8d04c228c275cc5e71231398e0db81bb1531397e00383e2961f179c54a490d8106021455240098d0600241be43bf8f961b42004c0090d121a1404482a300d609bc34386470c8a030c0d681cd0392071472f80850572398c486823704720c94587804f014a02840d38109006e0efc1f6844b0761398e56b8a8515422ae456f80d708c63a64537c08902ee05e4050805514dd243613780891cbe0ae404281c5039207340d680c30d121a1415186810cfe398c55f8aa715162c642318eab1476013c052844b162a179c283890c9d33018c74c4eab80c600fc0698e7780e202f473b86aa9cc709bc0048e5f03d207140e481cd035a1a2434282a300d60a041388eab0d060dec1888e629d570224340867f015a035c34d8e851591398e15c80850d02) (ReplayFast.packedGroup 6 0x397c549409f83922a3c0e18a831d2a072c54c8f7303922a3c1108a8715120adc0e18a8301a606b40308085017a1b243cb87bd018e19fc04f8a8503de08e42d086171e7d027e1108a871512052c14380c3018a1a2434086850cfe1a0c0fc825f1536088c54e85e7152a10d421c82cd00660aa404f8172844719fc2d886248443052c14381c3039607240d680c500c21a04324863d0d06088419b82231cea2a0c5478a9901a60aec7b98f871eea261c05e8a4f0d821b0c01d87cb0f9a1adc34c8a8903d610740b98177013209d44b54f87839239d454781c31f0b2a0c74ac387151539d60e1806f1cea3a547bcc0d31dfa2afa74ace750446052c14381c3039606b40308f7904962afc57d8e951ed53de611181ad1ef20aec7464f839cf22af2746c0611db21e5c383822b002200147464ed980c21acc36c8ed89f03118c7374e759cea088c0e486490c7a088419b88f09eff3cf45684f79844607240e180611d9e2b0c06980710d623a563dd8e949ceb07241298e751eef3ddc59a4e7581860b4c0e1824504a6089c111814b050e072c0d680611cea3dac3dd8f7903863a547becacf0c522b427bdc68112f93de603081c3048a094c113814b050e06b40e5822301860b4c73a8f6b0f7607ac04285e71ef218c45aa4f798576088c0e181ad00c21a0433f8463017a1b143e38703046616a474a8f71959238bc5634e958dee1b5c0d680c500c21a04341812301da05cc0bb81d69ceb18c458542278186034c0668ab9159e39d4529422382960a1c0e181cb039206b406280610d0219fc111831b1ee22b0c599824b04a6089c11480d316222cd457f80850c62188459b84630bce02f459786c51c5e10e43e38b2d07261d6c74a4f7781863d2a111c1c303922a0c5478223070e3db2111c987149e00ec0e58a991ee6072454782bb03862a0c06981ad00c23dd405e86c30f9a1a6436087cb0d561adc0a5828701860314340868300e2088c20e817302ee026413f82cc883b070c54180c50d0219fc01980ed01ea10e400b8a69152a10740bf809a930f072c54c8f7303922a3c15d81c31506034c0d680611eea02f436087cb0d563b2c534803d00e2091454289871ddd3dd60428a889ee71a0433f845b08be2a547178a929ee3070c0e4806106363b3c56180d300e21aac35687cb0f9a1b0436886b91e223dbe15a8afe9e2307240e18ac301a6072c59981ad00c21a0433f8f1114ee03bc09284c1165a38bc597808708b602f2788c1c903862b0c06981cb166606b406280610d021a0c76580f514ba05cc0408177017a116c22f8f11165d3db6588831b1515261e4c38a849ed70ad40f580850cfe1b1c38280bd0466168430786251ed539d614a8e749ed739bc5ab4f6981e606dc042834f0636055472b8f679d721b82400c017017a200434c47178f2e1c5a7b2cab7069e2c323a9c7c70ea53d8e36583e70ec31d243b04f6181ba2b9415c8af91ebf18a41694f5d8cfe3c2457c8f5b8c521882752c34f017a3a940aa4edd81a6033455d8edd14ad3d6657d834f16213d5e1e18e0c926f07bc49b4f51869e0552762c061019a3b1279dc0d3019a2afc55c8eef14a53b1604c80731d273c3435d4e5781e6048a56bc34f04ed235607388d4923b1a0c0e4837c91ab070c72d80250116032244ac08504ed05c604586890d0e1a0434182cd018603740b88e5b01ea06aa143c70f01161cf434486390d02192433f868311aa070c0b88187050e2574184834514510a1e38788d503863acc33f8895123a022c1788287127a1a2434282a701ce0322143c1c31cb600740188eb304fe08541438e3b15ad2476387808b123a1a2431c86810c9219fc34181f911aa070c0b88eb3030e0c34535895d03fe24f2535c6890d0a0aa246ac73d0e1e01bc46a83471e752356324863d02823a4c198473f8f9e1cfa387c70f154e2354535891d1cae04bc0968ec49caf1c3c55388d514d62a7c72b8a3302660e345544e57923a1cf43878a9f154e09841258f511551278e2dd8e568e1f2354535873d0c9218f43878133026a278c1984f558d021562798c6870c7a19fc3238f308e1f1c3c51949e395621a1c31e867f0d06191c74e837d039a2a0455984cd0ad2278a387c70f156a3d4e0758f4a8d7f1c5c3cb86be9e9718c41694f1d95423be606e829505991c3e03088d514d61cf4188891d04ce097c1298aa915422a8c181805b03de0c9410a8a81155604bc13f82951df22a7c5288aa5121a034c01d82b700e61aac3e586d10e1e3c6e091801104f1235639e8311123a04047a588d502722a045198063007a3a7455581bd1e361b443e586ab1e3a2a9c07382d3059a01cc0668a51052a18c4550825f15693c963188ab49e3b035403948d59e3a3d4c55386890d0e04040d38f4b0e7a0d1c46a8f251dde2a8406e83111eae2aac54082cd00c63c6c552890d04fe1b5c15b81e90f763d527abcf53154e1a243438101034e3d2c39e834711aa3c947778aa101ba0c441928aa315020b3403281e71e3609fc36b8aa5121a1eec15a8f558e2a09e246ac67f11a93d4e54f81010e7a3d2c48e8f53070e2aac1928aa3028609342088ab49ea72a7c39e8f4b123a04fc519824b1ea32a8c1928f4f870e2aaa7a5c91d15520d047a54eef81123bba7a6c6890d0e069c33f889311aa3c94777c0dd052a3bba7a5c1010c92))) (q (q (ReplayFast.packedGroup 6 0x19fc0f582b5017a08cc2d082cd0c4a09fc13c82771ed6183c1a781cd166d2b8606981ad0186018478e80831cae1b4436b87cb0f761aac36387050e2a3e64125824504a6088416682d31df209fc56a8ae103d60ad43148279017a08cc3078ae2844306b433f8afb03d60ad405e8233080216843128b1c8243074404f86890d0e06a40908f1d01061a2434381d1013e06a403081ad1e3a395c36887cb0d561b5c3dd87051f32091412586d50f8e1b8407981770442055c0aa85071f3a2c640e68f589f3b3be456f8ad5039a3da456c4f9981a606b4030867f1d1a01c415a822f857a001411785a10c4a2c3278ec0d3013e06b478e8e8d056a2a9278ec09f0496091478e422182ee034c0d682211f2f1eec37b81d68443034c35882211db93c7678e8aa684431c14344868703a2027c0d48e85007e001456e8f97049608827cbc0d3035a018433f8e8d045e0aec15e85a1165e18947484edd80c201ca110cef916290486344868703a2027c0d4817701a606b40308aa3010603cc72b86d70daa1eec3e386c70dc205540ab81211d0a2bca090c083035a192431e850715ea073419b8aed1e660dcc21080bc813f072c110809f1dba2bd204fc0c50d0219fc0908757013e116c231845f1cde18943108f798b763c1e59f8ed388ce10d23abc0850102021c11fca59016f3a14582409f816e027c0e181c9035a018411f8aff157a034c78380bd0d8a1d5c3e380031da53c1e33f82bf05622c34767cf3d15f51d5e04f81c3157a034c0e48aff016e06b406180c500c21a0434186c10d8a1f2c3e386b70daa048c076838702e62bec0bb82cd1e0e09fc04c423f8eae02dc04f81c9035a018411f80031d9e048c15b8ecc847f1d5c09080b7013e07240d680c7018a0184340867f0d0608fc0b98031006603b421c81230dae1eec363875d017a0adc15c8239165e2cdc2d085bb1daa2cb23abc1c300de034c77e80cd0eae2afa11fc1c300de08fc7bc81c9047e3e3c0bb81c3035a018405e86c11e0e1f2c76286f10506075c55f4f8f856e0ab4588423f82ee07240d680610cfe08fc3ab8f07017a0adc15c8f8d9e7a2cda783c0b7013e070c0d680610d821b143e587c70de21b5409180ef03ae294c7658a6c8eaf052c14381c30cfe034c5298e851f2e2b2211fc17703863b1413f8170824302dc04f81c3039607240d680c3018a0184340868316662b3458480d3010a0adc09080bd0d821b143e587c70d6e1b54091838701da000c0778b1902e629f416681771d9609fc04c8a628243072c5848085018a1a0433f86831f122d2c7178439168600cc1d0846102e62cec5ab817700823a143108a630c563b141418b18816f027c11081c3039607240d680c7018a0184340867f062202dc57a8b33159a034c5848085056e3dd456f803f03d23c1c75580710d561f2c3ab86951f122d2c7178439168600d41c9823f002e168409083e49f1319fc22c845d16862d5c2dd86249e0f02dc0e5831104422bd47ba8adf1612052c14380c7018a1a0433f825f046e2d5401a822308722d5c2f38b4a816f088405b8edd95ca08847c48e6b013e07245768edd02960a1c0d680610cfe021415b80bd0d821b143e587c70d561d6c7838af30bce2be431286210b423b5457885af15ee01c4132862b15cd3e2601d803d14ae3b2c5384f1180c201040394f07844239ac04f80c500c21a0433f8e2f08723e3c5784e6b8d0219fc78340b7818a1a0433f86831cd602dc22d846308be39bc78986250c4216ec59f84391dfe18ac019803b162605cc14181771d8939ae04f81c30392018473587570eb61d743e587c70f761adc35586c50dae3e3401f8f8915862bfc78880d3057201c459b825f04462cd27c4cf8d007e39ac3ad87c70d8a1d5c3e586ab038606b40308f99157a034c038825f1f122c2c0438223017a3e6e15f8b0c9f333e34735875b0f8e1b140a58287038606b4030806f0cfe021415b80bd01a63bf455f8f891f2f179c7bf4f8d9cd61d6c3e386c50622070c0e481ad00c23dd47c68ad91572021415b80d301793e5657f831515f93e4e34286330b762c4c563838716593e2e5978315164539ae188809f018e39ac7c58e651f23031403086810cfe2b74717843915b63e3e1c984c107c13e367ba8ad49f1739ac7c44ec1818e0314340867f165e38bc21c8b2d006a0e4c2608ec1047d3e26188809f0386072c0e481ad018e0314340863d0cfe1a0c3238237047a00d421c8ac9165e2c1404282b71d56097c5a685b3167e134c1b88f878982265a735c311013e052c14381c3039206b40638061010e39ac2f38aff157a0afc7ba8ad51d56097c11e8b0b0b4216cc76a8b029eeb031c7324e6b8622027c06380611eea3e1c7c485a11daa39ac2dd8e6515b539ae18880c71cd53e26063867f047e18940f78ae29f0f021c04f81c3039206b433f8f890c4a021c03085a11daa16ec5968ac71f0e2c0a7c4cb3715a22c347c3c2b71d553dd60638061046e08f40f785a11daa3a545a38ae30b66097c5ac4e958b76088c56d825f168939d612b826515c1397e2d083e2813f072c54c8f7303922a3c1108a8715120adc0e18a8301a606b40308085017a1b243cb87bd0d8a1f1c3ad86c10f961aac0a58287018e0314340867f013e107454e85e7152a10e401a8617130f168411c441d80c219fc31285bb0b42) (ReplayFast.packedGroup 6 0x73451ec38715fd1ca63428121044619fc31285bb083a027c48681ad00c21a2451e82a71d0a1ca45848b0b16062c140e6826508b23b6c39247298d0a1a2451e82a71d0a10740e882ad1cde07343944e6f824219fc31285bb0446027c48681ad00c23c245a18b4b08b21c9251eca3d1db61ca61c381210446018459a826505921ca403c87970d65107609080c50d0219fc20e846308b6117c7378f790c49107629f81d1013e048420e8009039d107629f81d1013e10740e74edb9f1e0ac457f441d82423af4090853f03a2088c784868306f60c4420e82ad071a2bf220ec09f024224340d68061017a1b0436287cb0f8e1aac3ad86d5083a3b6c72b8aa89e13048404f806f1cea291c7ba8325039d2c6e06a862b157d16be58d85af16253a06340867f08b6117c5978e2f16592bbe57782bd057e2bb2577caf905762cda138c2711695295e2838b148f9f1d6c1f1474b87f62c1a383c08315de295c020817b01350e6e2f3899a824304841cd8a888d4b3a04116439b82421a9454c8f73150e0e6c04f8a81010606b4030867f056a1d2c54e86250c4216843e7822d0e0e1e5c36480bd1cd703543158a8a8f9f092c1298a8b0f9e2a6a3a5c121150e0ad43528a991ee6027c54086810cfe1d2c54a8ab18a0e24662f389fc8e970e6c04f8a81010606b406280610d0219fc717843915260e4c1d085a9152201041f187590eb61d7c3e687c70f2e1a643628707002e02f411680f101a6093c5348a83025e2a32352c121013e192431e8683039a0cdc5478a81150e1a94544834f0e9608a44b5474b82422a1c352824b1516094c54d87cf013e2a040e68a8f15120d3c1cd80830576071c54180d3035a018434189190e9626aa48cca9d0d02191431e867f0d0609f44d487110b921f3471786c3152a117405e47cf8cfe3d6a3a5c6810c8a18f433f8a9d0b92179c7178a948d4b048454381cd151e071c54186490c7a0cdc33f83871e663c745458f3f0736027c54080830576034c0d680610d4a1c1c3cb86c90d6602f421084611e2a2a52352c2bb0d0608ac1cec37111f10e6e0f58a8887230d3c544431d8d0219fc22e84611ee1089e2f38afe8243048404f8ab10632089c5558e9d153d0c660e381cd1585089e0418ab11e4a04840d680c300c21a0c7ae831904960914129831d1d3a0dec55f8abd06220b4c11382b512323df218ecf7716210c660908ab11eba3c9433f8f7f1ede0c6415782bd1f1a3db218ccf6f062e0c7418c8e6b01e601841cd822d0e0e1e5c3af839d165e116c2838390873b0314340867f1c5e10e459683930982117c1f4439b8cfe16843128b370b4a16a459a83fd16590e4604181ad00c21b2435286e5017a055c06a81771e120e4400b874b07360e743e2c7cf0f8a18da7b7ce6b035a01847b78f9904553dfe79281210cfe1a0c74e837b06223e0c15782bd1efe2afa7c1c061035a3e0c7ccc7070f2e1b6472b4f5d96663a745664ab19e4a048404f86490c7a0dbc18d833715623d747cc88f10186092c1298b191e962d527ccc08306360aec0d680c300c2071c72b86d70f761c1438a8f8304962afc55e82cd03d60d3c7bdc27f04ed3dae3e38f618daa395a7aecab3038e2a7a558c31b06de027c29f81cf1eba027c7b084bd1562159c4bf4f618a7e18f43238977099a0fec2694f5d86de027c29f81cf1ef63d740a881d911693d76341896a9e4b048404f86810c9218f433f86830c8e2a8c55d8e9d038e0cdc5768af51e3a141c5798e2f15e2134c2608ae5069e265a78ec6810d063dec1b8899e95c319fc79e4a7180c201e245cc061048a00fc0384695807e07a413b87130f8e1abc039422181e6020c45c41218d060484188837b04420c6c5388e6b013e2aac079808301a6031403086810cfe3c2403986ab0f961a5400b839308722b845974f098186031401c803b008229745698b2a95c3027c555808301a606b403080730d561abc3e587c70d2a1bd400b81d7072e2b845954e6b83d62bfa570c0c3018a05e40bd8a7714ba0154569c451014529c606981ad02ee075c37a87c70d5e1a2434381d1013e06a40bb868306220dec18d8aab039e14fc069806100e601e401f824b1f3a3db2110c68302420c441bd80d3013e06b45518aed010603cc1b8822102ee22e60aa822f8dbe1f3437981d68443027c55180c3018a1a0c45c817902f629c452b89a300aa1194051412181a6027c0d680c300c204841108aa30106395c36886d70f961eec35b86ab0d8e08bc05e8ae115a600fc038825f04ae2bdc57382cd1ec209fc7b58a5695c3034c0308ae100e200ec52b8eef1e4e2b9a570c09f1546020c06980c305862b9c77782cd14ae09fc01d8f6a845f1a0432486450c7a19fc7848e6b15f22bd431281cd066e2bb47bd83871e6610845738af31eba38bc2e2422181a6027c0d680c30c1e08845538aa5056a3a341298f2505a508860d6860f01a601840418e570dae1eec3638705045e0882307c0d304960abc746422f80c206b472b86d70f761c1436887cb0d561adc57080d30cfe3c743078e8d045e01c2307c0d30186018412982cd05a609fc7cc860f057a2c343148b0a9f33020c0028a591ed705ec04c460f8d8e020c0d680bd0e0a1a0433f8683046616843128b0d0c1e27f44d7815111ad3c7603081ad1cae1b5c3dd87150e0a1b1c04180d30186)) (q (ReplayFast.packedGroup 6 0x1b0c3e587cd0d561b7c0ab8f5d800601ca0a9c14d03fa1c9c392809f121a06b403081531e5a02f479f8f5b839a3d2e57f82b9166d3cfe04f81ad018a0184340867f039e09bc15c8a89161213042838933160a1b5c21c87bb07261d741f04f2d83fa06b436087cb0de23cb40eb83189e5b1b143e386d5013e06b40308683039e3cb475bceb71cad3cb63938121018e0314340867f1532141c4568a948d5f027c090890d0e4e06b403081fd0e4a2cdc57f82b9017a031c06286810cfe22b20a6c1fd0e4a0f6c04f8121121a0184340863d0cfe191c0a8814d1e5a07440e281c704462a3c2698aff166e130415c89db0bce1aba796c41d039a1c9420e826f07b61a0431e864709a63b4c792c2b91e132a2458484c113b93b4e20e800902423af40bb81fd0e4e027c48681ad00c202f436086c50f961f1c35586d51da605ec542893309822c945318eef15be3c1e12d8eaa950b01845468a4f1dde2a1401f825b00e13b4e0d6806104462a0c760c4c1024910760bb81fd0e4e1c94004809f121a06b40308aff166e2b0c15c817902f602f453b8a5d0d863bbc73887cd15b209fc34c8711083939be04f890d04ee09ec0f48ae315be179c7c84b458e4e1c9409080c7018a1a0433f8ab1115b22b421c4ad3887610d2537cabd02f229ca51ec1e91ef524ce030812483fb027c4868727035a01843928987017a1b1c3dd87950d8a1f1c36a893315622b4c5828a3d157a295452383990d861f343b286990d821f2c3a786ab0e4e002404f890d01860314030817702f23bbc5398ad500aa00fc53780a3160210ec21283bb00ea053c0fe801695a71c944998ab1013e243439381ad00c2261c05e86c30f9a1c441a78b4504ee09fc5694b458e4a04841ed80090186031c0f286450c7a08e47a585be95a73a7c0044acf8c8e14fc31e83db09a61a04341899f132e141c2608a949563027c550c28715372c9c55b4a758bce10aa537c0c3018a2b4a523c09f154a06b40308a4694ab2af404f8aa5035a018452c817b148f2a2472b8371044128f60d681c715122c2426089af8a0e151a4c3c2b71f3524ce3938725013e048448681ad018e031403086810cfe10e44c38b0d057e24ca4c3c727013e048448681ad018e018415b8933817a22b636287c70eb60e4c01a8061130e0f8a393c72507b6027c0d6846108be1aa455b8b0d04de2d5c7428b37038e299c1a78ad1153a05ec110472595c20022200c4b901e60492164c4391609088e18c8b33038a2b32004c121013e06b4030867f04462a9c1648b11039a00245458b190c4a278c07985a11626117c26081251c560f9a164c12104460314340867f0592100458e862113c62c4c22c8ed316290b26090822315f6027c553834f0d0219fc34182c9162638bc58a89e3163a0fa62f389ae863b0adc1a78013002a056c211827c8593027c486822315f60adc0d68061017a1b143e386d5013e088c553812115f60d3c0d680610d121a141648abf151603cc0918221062205dc0bc817b14ea296c7ba82a31ce10b261ed863d0d06191c0e38a8b09a63e1c58c4223813e048448681ad018a0184340867f063a189431082230b4216ec39382b10592071c45680bd0d8a1f1c3ad872511ee2d5454d8ed509822d341f48393087123de132869e8e4b027c48682b1035a018405e86c30f9a1b7c5568b4316062a4c5a2834f01e609940ad87250a0e0a0c77f8b3e915b0314340867f115a2d0c22d8f06915b0314340867f08be11647698b4a85931c9c158867f063a188409082230c4a16ec2d082c9013e24340d680c50d022b3c56382650d3e11647698ac88d3f018434f4727863a048433f86250b761684164809f121a06b403083190e4e2af45638acd055a117c54180bd09823d8a393c2c906320c74090867f0c4a16ec2d0809f121a06b403081c5151e3b6c5968b330982117c35383e684e31174138431d80c2027c09082c900123b6c1c4872684e31a0433f831d08c611840e382708e5338bc5a54727921a1a0433f831915562cdc57f8b33151e03cc55886af835a3a0405e86c50f8e1d6c340867f165e3b047178311165a1304782441d95fe027c48680c500c21a0433f803f03d2005c13c83930bce3cd2164c1210cfe0b243108009083a19fc3418387058a23dc57f441d824219fc164862100123b6c34481d1013e1a1c3428387083a2aac047817b03520a9c456441d870e2cdc20e845d08c23cb220ec387013e2aac090890d035a018439280bd04ae1b1456c87c71eea2a3c36a83111cad0b2604f8121121a06b406380610d121a1420e80090c663b6c16482a3054e07bc7428239046e16cc18886a9017a1b141c387c715563d8454746a98d522d1c22c8b4e8593027c48682c90e5200ec51e8283070e2aac0bd8ec48593018401f825700e21abc3e3872705920e1c1408afe8e53027c0d680c30e522a1456c8aa114aa29bc56a834f04411ca609080c70c9218f40f78239046e17444998330883b10740e8809f024224340d6806104461ca473782ad0506291c0e68f0914c629c474286ab16961f2c7c48e758d8202f2523c7291cde0a0c13f8121044601bc79282651cea291c53281ef1eea015c1a182149e4b29c43948e6f05060ab409082230cfe18940e8809f121a06b403086ab0f961b0405e8f93070e116452e8f159d0a2cba737c41d1612) (ReplayFast.packedGroup 6 0x18401f81e91e9209f20a6c00901a619fc58d86208013048404f86810cfe05340048aad1c5e278c5584009829a002404f8121121a06b4030814f045e07140e38a470e5202f436186c70f9a1eec36f87110eca1e5434d89e30cfe1a0434d8e2f0a861a543a380f302b60d3c34ec919165d1a5654e8695166d1a6e5498b03165a1a56079834f02b508be0a7814d013e048448681ad00c21a0433f86830d36073452387250d3a08bc71786950d961b7c3e686c3147a02f2365c15702b203cc1a78a8e8d2b04840a681cd148e027c48681ad00c22d1434a80bc8d3b1c9434d81cd029e0534340867f0d0605dc365869d0e4e38bc51ec6af1e551c9e5638a7d0d511a760bb86cb0e4a04840a6869b039a291c0a78009013e24340d680c300c21a0433f80bd0d821b0c3e587cd0d561b7c38887650d3a1c9c717874701e6056c1a78b2f15b629d23a3ca8f152a0c7453a4727965a0d3c51e46cb8e4a04840a6869b039a291c5a28a548d37053c0a6809f024224340d680610d061c943658a4704de0ae4544869b0e4e055c37087c70daa3ada393c1210d961c940a68a4704de0ae455e8a8900123af457e81ad00c21a0c0bb817b14b23bbc56a803f04b601c435587cb0da23ada365c725024200240a68729029e027c48681ad00c21a0433f80bd0d861f3436f87650d963af4137872702ae004c0798a93151238bc53a8a948e4f19fc34087471c5e0024393809f121a06b403080bd0d861f343b286c10f961aac0a78a8515922c3c53a4a858cfe1a047178177013e24340d68061017a1b0c3e687650d821f2c355814f001205ec5428b0f14ea2c8c5308eef1e0e2b72587c06115b7001c039474782ee0534004809f121a06b45638a93164205ec52f8eef1e0e2b6a393c177013e24340d68abd15122bf40bd8a591dde3c1c56a46cb8d8e1eec3ca86c30f9a1d9438886df121a06b4340867f0d9605640ab80130e4e0d3c5968b371c5e29d459747278d8e1eec3ca85428d9706b406180c50d0219fc0bb85430d3a1b245968ac31c5e05e40bd8b2f14ee29742f38055085210ec05146c98d021a0c357c34f133d1a765688b371ce60d3c13f815b002209da2a1c54316110dd636580bc829f0534004809f024224340d680c700c2053c0e281c7083a291c0fe8729017a1b1c36487bb0f2e1d1c3de872504420d3c1ba8311047a168430b4319869e19fc34183e884e32a642838a9484432d5c28386ae829f053409081ad0d0219fc39381cd029e291c34e8b0f045e38bc4f18f2b069e0c64110827086332a7422e8a94845f07340a6809f121a06b4563822f06312c3e58189e31689291e52382b705722cb44f18b36948f2bfc58189e3130d1a760a78727039a053404f8121121a06b403086810cfe02f436187cd0dbe1c4418c8e2f13c61a5434e8155002203cc13e8b0f15391a76393814f0d2a1b043e586f1039a06b41a781d715851a5636287c70daa073457f8a4715790c665498b03165a03cc7a8414f86321c940a7827184e22b420a7c14d168a02ec0a881770012027c48680c300c205e40bd814f08ba3bfc53d8a611dde39c456e827f0d29053e0bd80bb029e054433f86830d5e39cc5338421082e09fc14a898f04f62b8c76187130f8e1a725a2cf1308ba2c3218cc727039a2d1418c8a79930e3d2a18cc727039a2d140a88177029a002404f890d035a030c06280610d0219fc05e86c10d861f2c3e686ab0dbe1c443b28a55147a38bc53c8ad106322b2418e85e7084e09ec21d809704fe029c5294a7982a2073453c8e6d0bce0e2c5974e6d813e2434030827d000a01ca53cc38b166d28f60bb8ac702f205ec53c8a5f1dde39c451e8ada94ab027c090890d035a018405e86c50f8e1b540a68009018e2bfc5818abd151229547778e5715aa0c44755825f047a16cc5854b4582ee0534004809f024224340d6867f0c4a278c5638a9316062cb40bd82b714be3bbc74a8eab15b51c9e0a68009013e048448681ad00c21a0c0fe8729039e1c9413782b9017a1b143e386d50e4e3adc54c47278e4e04840a681fd013e073c392826f05720024394890d035a1a0433f8507168a38bc5648e9915292d160a6809f121a06b45638e9915251c9e04f8121121a00240a68729035a01840fe81cf0e4a09bc15c80bd0d861f3438886810cfe05dc0a88b450e4e2d0a5a2c15102ee027c090890d0012053439481ad00c207f40e7872504de0ae405e86c50f8e1d6c36187cd0e221a0433f8507168a38bc5648a9502f205ec53d8a611dde39c413f8e6e968b141c5638b3f14fb05ec77f47298d0219fc5708f8116863e243944727959a38bc0bc817b169629f453185e71ce209fc13d46af8d0219fc736441d8d0219fc5968b331c5e141c59741fd9e26141c584414d813e24340d680610e4a1c9c0a68ab7154a2d1415c80bc82a7179c597414d8d02054c0a68683133e054c0a681fd035a107435781cd0632088454746af82a61c9c392809f121a06b403081cf04de1abc05e82b91e7e03cc54446af883a054c796441d82a61c9c392814f083a073479f8ed282a707f439283db0d0218f433f864703a207140e3822315fe2cdc3578a8f09a6130459785e70a0e276a0a6c14d03fa1c9c392809f121a06b403081531ec202f47ad83db0d0218f432384d3039e3c941374f61813e24340d680610d82)))) (q (q (ReplayFast.packedGroup 6 0x20c0dc8061017a1b143e3875b016e0024340831d0632156425c83e107ce0e542d18b39080e2d3218ec74b069e0c741108b4e908f188431286290b890c763a582b7010606e403080bd0d8a1f1c3ad86c30f9a1c4436f80b7063a211a3a5c0b70e96276e04686810cfe268600485551233119421a474b816e088c3a58919132711845a249198e960afc0dc80b7010600240308681017a1b143e386d508022a22423c00900c21a0442348ad801201843408a87080310042ac48478ab212e41f047fd81d603223a5c0b704462c32164c4b91e09088e0dc808300c219fc3fe89e30c422c0c3a582c90eb61f1c36280bd0562088a3fec1b915c211a45728afb1512092c3f3c31b1d191d2e581872588b22c12234c2b105762b9a164c6810012156425c8061160a0e641f0412181e60c6c78240b7824202dc16487e708d21c9404181b90e951c9606687248e972d5c15c867f0d0238bc5a18461011a018405e86c10f961adc3a58b191d0a07f453147e7816e2c22383c5a313511b2e2d489a8859302dc5a582c908d32ccc20ec0091cf90b2609080b716ae0c6458440b78592107405b41fd850607f220ec06b0cfe1a040468009086a106e23480c883fb2b4c3e740b78592002405b839b03f902de05b8121083609bc15c867f0d020b24717808d1f0206ec041800900c202f436086c50f961f1c35b87e7083a3a147078435087210ec014839301921b2c07485a90e0e2aea20ecb2d15e2107458947e78e960b221cdc08d0d0219fc1cd441b859202dc0048683069e106c4d8474b8cfe1a040468009073703ac1cd8438816f002434180b706fa2bfa137c26f166d07f67428726816f0b2404681211f0206ec04180610d0219fc05b874b00d607f44c388ad017902de06680b68e9704843a58b0c8f9f00ec04e474b82423e0404181bb06de2bbc03080bd0d821f2c35b863d0cfe1a041648e2f0c8a1724046868303fa2b942d489ab02a202dc01d8ad301350b2628382c916090e261c48b04883b092c74b42c980121a0c16483898d060d3c1c5884b108e2b2406480e707122c52090c0090242053604686810cfe10e4014814d0c41048620e8b4b0242020c33f86210c56189c58c8b551612398c156826501aa19fc31285a100c21ca45a189e315ea07ac76f86a50e0610843e3871304f91ca606a845911ed1c9e06a80cd14b51b2e03087ce883b141c004867f0d06107431082c908371a0433f841a883b141c09080090d0219fc31086250c4e168420e82210837023421c802902990886004867f0c4218ac3138683162a08845a6826508361f9c064441b962a1a2434286830835107628381bb01063c4c05b82231616117c06682b111ed106e0448a61054e0a0c3fe4221962a03a40a7c38715910536340867f011a053421a412182420024341814f0441048600486810cfe1884090808d086a10e4237839b80520322090c1210a0e002434182c986fa2cba090c5070d0219fc1a78121004600a4164422186fa2cca0a7c34f1611053623780c882430d3c0fe834f0a0e002409080e911562c12090c45f0a0e020c03086810cfe2c1455e80b7011a10d4069803b08763ba41588ece813f188431286270b89002633f809f001203540668121154e29447428f3d1561048600480cd01aa0484340867f0d0605340e281c7029e3bfc110822f083610745998b4b16ae0d3c1cd441d84421a04341841d133d151e54e80f300c2150e25c8124883b106c090800901aa053c1178221019a3bfc0a681c7038a1a0431e867f0c8e0d3c5478b37165e179c20e84cd1dee2cc220ec14d038a053c20d834f07f62cb220dc14f044205340e3868116062a24584841b13ba12f43a5441b801205340e38b09151203cc11080b3035a018425c85471e8e1e4a117c67f0c42278c3158b1284430024066814f1dfe05340e381c50c7a1a0c323841d03fa150c1a78221169608bc2668b49097a265a117c14f0012033477f822107f62cfa110c14f029a071c00480d5019a08bc11081fd038a10741a7867f0d06179c0ee89a0845f19fc1178620829f05340e381c50012033434086830836053c34a86af02a51a6e5ab84c11539054e323863d07b6134c340867f16662a3c59b8a5d09823a140a989da8d2b191c31e83db09a61a04784414f8c8e05340e3863d07b6134c0e28009019a035405b85430d2a0d3c365869b0a0e053c58c46cb8d961c967428a628d971a0c7c3469b959e2d2a0a7c009019a05340e380b7038a1a541a7854301e6106c058809f121a0e642838b5714c6179c0a78ef915bd1a565998a5d0a0e3c522a1c2711d0a293a05bcb0914b2141c05b441b8c8e05340e3863d07b6134c0e2800901aa1a0433f86830c4239ac20d862b1eb22c6426089928837002406a867f0c4205340e380cd045f18ac52d8b191d0a295a111c62b15f5053600480d3024201bc1118ac7029a3af41fd8148829b002406980cd14a63a145648abd029a2b442f386810cfe1a0c561822f069e0e5c4cd8ac5083611444c742238012034c0668a531d0a2b2455e814d15a2179c340863d0cfe191c1ed8399045e0dbc0e682231506134c2838ec8845f002406980cd14a63a145648121157a053456885e701aa2afc058809f121a031c34486870c9218f4561834f150603cc0a78f3b1572069c0f7829500ae39947908330829f) (q (ReplayFast.packedGroup 6 0x7f45868009016e032c3408221063a01b452b42218d02191431e83db0b5217244fd41fd80ea035406580b700121a043418ae115f61c9c5888089069e20d40644075883a02dc340868303fa1abc03a82211f021a0433f8f2b166638bc558422183fa01d4004822300d6278c0a68221165a116459742218cfe1884004814d016e1a04341834f0442266c41b8419019211bc4c64223844601d405c800900c21a041178a851d022bb45998b2d0496156425c8a8f01e624cc36887cb0d562c82117c22303fa01d400486810cfe116422f822f16662cbc48c8554845f01d422f845910de02dc1a7822f13b61002117c6890d021a143418b4b1d0a0a9c53182831255088e03a886f0012088c117814d08b22c52111c86f150a2c420fec07503fa264c58641fd80ea2bfc0fe8f13082a116c1118b0883fb117c39289db161101d620e8a4710de02dc04180610d0219fc5898edb017a1b0c3e686df0e221d9403a82c903fa1a541378b2d1c5e2cbc43585e714ea10a400980150876055c13c817704fe0a0c52e80df014d1a5676d8b1301061a04341834f106e056c0ac801101e203cc0bb827704fe0a0c1408eff0e8e1a520fec2c900ea2c4c0418061148e21bc76d80bd0d861f343b286c10f961adc05b86810cfe1c0c1378adb165e023474281fd14b91c0e58d82c88d2b29fc5338ae300b62d12164c07510de02dc340868505922c0c1fe863313fd0b2657f8b13148e21bc76d80b700123c74041868106221a54544855901e60b2203acb1301060184523886f00ea3b6c05e86c30f9a1c4436f867f0e06294431289e30b4216c459688f71669294603580b701060024340867f0d060d3c41b815b002209dc141814d0c4a032411085a10b62037c53289e30e52297a381c67f0c4a278c2d085b1160623dc58540759626291c05b808300c21a0433f8b3715de02f436086c30f961f3435586df0e221d94381807514a22cb41378e2f165e29d41cb83f31655294605b8aef1626020c340867f0d060d3c4cd815b002209dc1418eff14a23c2c57c4a519626020c05b834f02b6000c030824b00e1267e1c38abc8e072c4c0418061166e2bbc05e86c50f8e1c0c5238a51133e0d3c576826f049616a476f499f816e1a04341899e968b037c0504a5195ca02dc59b863d0c8a0f6c2e4868114a22c3259bcb13148e21bc0418061013e01d47c780bd0d821f2c3558b1b165a2bb41258b2187e63bd45954b1b816e1b2203acaff1626291c1588074962706e40d789a115a5291e20e886f162206e45238afa961f0d3c18d8962948f020c030886f1f1e02f436187cd0dbe1b043e586ab016e3d6452340758106018405e86c50f8e1c0c36187cd0dbe1b043e586ab016e2b9457f824b00ea000c002815b06e208aa57ac6c916212ae613780eb07362ae256dc39914e92b4e0dc81bb166501e603086ab00f12b3e15a8e7895732cbc064886b8d0219fc113886a95631a0400485550cfe1aa448cc08d12312a1605b8a7d8c9218f452cc3371e3921be05b80090d0203ac4378a5790e6032252ac68110e61ff2528c5a913f5293e3ac87cd0ec910d60468434948f3d740ad48ad817a1b043e586ab00ea001435246f18596032218ec6810d06267c1a78b02816f002434180b7063a1bc4069837d13411bc6004868306fa291c37888ad063a1a0433f8b2d162238bc4f18edb1e56293a523c6f10d0202dc004855500de3b5c5238ebd0abe0522523c2c1115a1bc4117800907360c747958a468de31074378860d115a0c74340867f165a29447178f2a8de30c74137841d016e0c7434080090ab22b8445684b9010619fc5768b2d162226847178f27035e2cbc5478aff149e108407981eb12661b4436b87cb0f761bc438a81d702a209f2523ca47149d29465778a4f816e1a04004855909720c740418061151e03cc0db8a3d817a3afc09249dd817a1b0436287cb0f8e1aac3ad8073000e0f824d0c681131d027e1ed809e931f3844561409f8c8a18f433f809e915b0f6c05b80090c35211e075874a8c371a042aa85590c7a191c2af84ce8a8f1a0433f846d811a10e218ec0b700121a0418e80d301aa03342a3861b011211b47088ac7107f01b43fe483d863616be2f3896888db02dc18e80d3019a186c04480d50a8e11b41a780cb00121d2c74285ae8e9701ac064461b8d02384452945af87b61a04322863d0cfe1a0c20b85c91c222b245688abb0bce1b2a2a3c6811c222afa236c6811c222af220bc6450c7a19fc423431d863a0234340867f134202da18ec74b069e06e405b808300120184340831d0ab212e42008417167e01b454a80f3024a1b543e386e102aa3844564817b070e298458a80890ff9105e05b874b063a1a040048555069e19fc34184170842263c41e883f08da0322200c34f07b6116411086a8863b1d2c15b81b9016e020c00480610d0202f436287c70daa0c7418c840115290c7618e874b056e020c0dc8061017a1b143e386d506de02dc2a385af0cfe1884312861b0b623b5c7c945478d0200242a385588c370b0411745af8d0202dc00485550ab212e43a582b7010606e403080bd0d8a1f1c36a834f0cfe22b40f58121153a27742d784710c3516be03085a10d4a092c12985ae824306e4041812093bb0dbc00486490c7a1a0c5708b4700da1ff419b8a9d0636208218ec74b056e) (ReplayFast.packedGroup 6 0x27e3408e111612141c04f81d580123bea090c07302422b9c1c38aba824301cc23486810d0610742ac84b9082e0d3c0ea8a7d070e108409082c711f104860908a8283ab01cc032841d08d21a042ac841709722afc53e8421085207547b48a8a8843192431e8421066e3cca214c1211515108e36380bc883b01cc20e842914f91076324863d1632141c52c41a98d121a1c34282a70352105c1a7841d084610a628383871599108e340868312560e1c1418a52883b1a043418abf14b62c640bd8507116d105e4cf8afa8723141c18ec139013f192431e832f1e3901ce039809195c2027a039c091001228fc1ff8072812301cc004809107fe290a048c6490c7a0cdc570807307fe0242189c5e71e6508be0048e150d9228e2113c31b0d060d3c4b5407380e6105c1898b2f04de089c54786490c7a0cdc576841704de2cb42d48009147e19142e486890d0e19fc341822f1352260c2838151062e2ccc4688b1f038e04cc0d343138c7a105c32285c90c920c4c5798b4f1de60c72189c4170c7a192419b841d0c7a19142e4867f0d060244189841107222bc45728af7069e179c383441d8c7a19142e480090d06292457c8a9d168e104418d8b590b4e3d944b3431d866e0c7454a439186360e4426143138cfe1a0c1898221869e16ba048c00914720d3c214407380e62c4c34d8aaa80e724340048ae1013e10741108073012109de004809187fe28fa039c6490c7a0cdc341834f00e62bcc54a831b12d501ce324863d066e01cc1a7842901c6024421c831b06322a72048c34f0d0219fc341881f1042258c4b484210a0e11bc2f3842301e62be45ab81eb0ab212e4090812b0dae1b543dd87c70d421c54370801704ee055401c809104fe05dc0508a6684431074570809f0c9218f419b80090c8a19fc32385c9044228fc5978aed165a09bc54785a90bce08bc4c18507062e2ccc58f813f099e3d52110c63d15c219142e4841d013e192419b8683069e08845798a95169e3bcc18d896684431074570809f0c360882261c67f0d060c6c5498a9d08de1b2a21cc31915f110a6004867f0d0628dc518883d1491107657086490c7a0cdc0048a3915fe2b94544831b07fe0c4e322863d16061724214898485932a1c1898a8c850f192431e833700121a043418a37146228fc70a8b0e84430d3c33f868307d22d5c28386c8813f2a6c38740758a0e002434086830d5e28fa039c073056e0ad4576407385922bfa004c41d00ea0024340867f0d0601cc555808b02ea00cc79a807500e62a3c55586810d06022c004817501da009401882210dbe0a1c043809f15da2bfc1cd85e704de053405b81bf0362263c59940b780c202dc05e414d88b2278c59640b780c21b143e386d51d75027e0398a8f013e06fc0d889a11665027e1108073162201d45478aab0d021a0c045800902ea03d453b86df1d621aac3e586d10d820abc04380ed00c202f4092845b09721564599407384420024340867f00e638bc1cd814d016e19fc3408e2f011a01d400486830872027c55644398cfe1a0404680090d06027c03a800900c21a045538a81121a2adc06a8461017a1b143e3875b0a8e0e4c1f084b909821564559409f82ea00cc21c407380ea0a1c04f8695013e1a743408683011600240ba80f504421b7c4c3854300c201bc0398b3f14f62c1401e80850e4a02f47c084c316951c96030872480e7027c34e86810d06022c004817501ea088436f898700c201bc0438073017a1aa422d845d16ae130e2ac8e110986050a039c075050e018436087cb0d561c9c2f3807314e51c9e36087cb0d56018453f8073807a01ca34dc1bd1501150e04f822100ea0a1c34e86df0d2a1a743408683011600240ba80f5130e0f6c35480610d36150c5828a7b010a00f405e87258d821f2c35580728a871a04341808b001205d4076898700ea0a1c030808708de02f436287c70daa150c2ac469b8d3a1a04341808b001205d407683db0d5201d414380610e4a021c05e86c50f8e1b5423787270bce1a6c092472780c23b04584446f88de2a72392c061160a2a545a58085098228f2381cb1515f6179c58e409f80ea00243408683013e1c9403589e3155a022c7518175019203d4381472584421c9404580091d461a043418175004a03d400480c90e071a2434387028e4b11a403a8aa7154603541258a810e2306f43f3409f80121a2434386810d06027c0458ea302ea009407a80c90e0703a406f81aa816f0024340863d0c8e06f40d980b7150615642aa8561099d1b7e00480d301aa39ec393409f844201d4340867f154e2abc1588087013e18942d085b1156a1ca40d980b71c222a7a1cdcf8f1db62bea110cae100120e6c34486870d021a0c110439b80ea0a1c0048ab707362c9a200c63d0c8a0f6c2e4842908011a7603a8aa08d2b06f454e8a9508df179c5444429961a16a4572440195ca2a2418ec31b13090b2615d8ae48443022c7518175004a03d406480dd01ce06aa0fecea90d5502de0de81c1153101d620e807501aa02dc1108af5016e07f418e8009059201ac55c431d801202dc03a82c90442032c3408683069e20dc3a542c9844202dc03a80cd03fa1a0433f8a8514ba09bc742869c845f2bb413786810c8a18f433f85c9165a16a44fc422180ea035457d8009016e2bfc110822380d62952110c07515ca))) (q (q (ReplayFast.packedGroup 6 0x72c27682f3165a2ccc26088e083ab002451f806b15fe2a3c09f8b3115c205341378b330bce3cc203ac09100d601240a586890c9218f434281d5066205c439e8e65055201d4113cecb043f103c0a241d5812201ac024814b0c8a18f40ea873d047a01d41ff8ae1082216fa0eac311043e04cc0ea8f1f160a2a5453d82b700c603bc09186d70f761ee457083ff08222d3c3548b3f169a168c30b41d58122087c071804904e201ac1698343026604fc31c86450c7a1a143238ae1081205341ff841108e2165c26685bf03aa09ec11382c716ae2d0c5aa8adf16a22cec2d184bf0b12279a163cf310cfe2d0426089ec844f089c31c86850c8a165c16385e715c62d645a98b3d097a16244ef42c78c721a1c32384b114e62c1c5808287893a273a13dc6390d0e191c258867f08de29a454b8a91093a2752113c2271611087e18880490012290c51a8a311472021c0d98063056e2b84524845d0bce05c413f86150f6e1efc3e387490daa1c6478d414d8116072c3fe4091809202440a586490c7a0cdc39e814d043e2cba0a6c6810d06022c0e18175003a00c475181871d66052c39e86890d0e18e432486450c7a1a1413d830900ea0414570840908220ffc2cb84570b82088410d814d14d62b745a78a611de60a14493412182423c72082c105059109ee09c8074812301240488b2f0296192431e83370e7a087e57f85e715c209ba056c0ad1e39024602486490c7a0cdc570821f012109de07a803681230244071814b0e7a0b4c233827684e301441384277829a2b241c28b2284e3022c34486870d021a0c7a1422188022c0a10fc091027e038c0a5873d0d02191431e864708220ffc2e084cf05a6119c2388551029a2bcc5a78a951de62cfc5a5831b098225d20a6cf1d08de107c0a6896c83ab022c34486870d021a0c10d821f00620a547a0414d86362b942f38af8815b107c056810512d9048620f896c820b0c5418d8aea815b2a0c1c28a8c8123052c39e80758012290c039cae11492179c51c4049809201cc197822080e70244024c04900e601d405686490c7a041458f833116222bfc03586890d0a08dc0f78ad905460a0412a88de820b01241638074815b002451f80e100d61a2431c86490c7a02b456c813b027204b433c8b1f060e0cc453b823d05e60b4c2ec8b3504ba2392024c105069e012403a80730c9218f40ea813906620534143827106260482138c3831651053603586490c7a0cc478e823d0b623b5c0a6822f82422c520a6c6830a0e053458c8f2911d1075603a86811c2208ba082c07500922bec0ea838315f901260dc807500e6243403586490c7a2b8453c8049020a38ec13f8139066208dc0f28ad70e261f1c36a827106262a547c580631cad09c60dc8b29153a018c18a8e56820b002452183191491012603a807300121a2431c86810c9218f43418a39015a2b545448139025a018c0798f951cae2bf4183833114e61b4402482f30f96250c4a286cd02a20412056c139015905362838271062a2c92056c06b0c9218f41988e6480eb01cc4868075015a2cbc57f814d04de179c1378009147e191431e86850cfe10441ff8633166a16fc50f8b2c829b2c4456180d7035e0e6c33f89e3029a2cb40338399017a1b143e3875b1cbe1892056c075013e01d40568277082d06a62f381a884ef0d3c33f868307d22c740d4c38715a1053e0f78218815b01cc03a83910cfe278c31080ad0d0218f4323814e815b039403581a90112073c064407580e601ac00486390c8a18f4342867f15c201d451f8b2f15fe09bc2f383ff04462cb431885bf166a08e42d181ef08122b642cc8b2b0b12284203acae100e601ac00486390c8a18f4342868300ea290c5828b4f069e0ffc1118b3f0c6216fc5a682390b4607bc2048add0b322ce42c489a480eb2b8403a86810c7a191c05683ff0446053e2078471029d088e07182d282a70fbc26740ad8012292418c8a3880eb2434340867f15a601d45978aff15862ccc22d850715c209bc53c85e710ce09dc5968adb0eca1f3436180bd019e054a03ac075039e0e2203acad300e624345708987045e038c166827f063a088c056807516ae2c242f3834f062609ec18887131ed62a6218ec45b08ba2d5a111c98715a6243433f868300ea2d5c58485e7069e20ec78c827a80eb141c0e7822280e70c7403a8073065f2a9c555832f07062aa2197c009027228ca18ec07500e608865538f4f153d01d603a8b2f04420c740e889a0863b2ccc1638b1f0c9218f4197850715da002451f86390d0204ec33c897b062e2a3a163c009027228fa110c07500e62b0c1c78b10829f133c2a840758d0201d4708807500e600241108a43029e2c52110c07500e60024163831d083a291203ac073013e01cc03a86490c7a0cdc33f8683050e0e1c55d8abd15a22a0c18d8220850f1c0c79942278bce2d5a03ac6490c7a01d45798b05066e089c54a40758cfe01d431086250c92191431e8429038e0cdc21c8421050d10e60e38b090a0e3c72214c67f0c42189403986450c7a0e44210c5d907fe17121c8c00914760e1c51a431d8a0e29f203ac073001201d45218b15013e053e09c812187062c8a04fc14f162901d60398121013e01d418e83910d023844283841d870604e459240758d023844004807514890e463408e11058f002451d83911631) (ReplayFast.packedGroup 6 0x118c6fb475b80ea055a3aac1250ea338a400b4453833e1a4a0d0c0df0342114c051474d8ca61a4a3a4c589040d1d1e24e81068e7b38cc10a473b824a3d9c0ab4735873e0412394c3111e091c9e0f58ea71e2e08ac13e83110e3d1be6141803b0df11c962e0872a854b115405242a1854a1a3c15047238dea3c3476e471f869a0de238ccf0d14e11c3e06f845101491c362fe82a68e0f38a4381c6b11db90e960cd819d0d250e8e1d283a30ca108be14f822e8dfb01c4745859c8df71cdc39546f984f21c4c7868070866b3a0c3598a70865b0cb432183348def3b841f140b780d602da30bc4630c2d1a9603286a48d2f019c34b46ef83623aaa268c11709a11bb60428ad68dc3021c56d46df88b63b5236ec0811d891b5e3298e20812306c404846d5836224ca307c1b10c1d1b4604087ce8013002470a467d8ca619f2038c06100e101de030807682ab020c0aa422b80ca08aa04ec081013909e6042827882af020c0ab415b8106056a1f2c06707c90f8e03383e28133020404c4427810e109a1f0c06707c10f9e03383e682b3020c0ac423380ca08ca116c065045908c603282308257018c095412580c60492093c063024d04a60318128884b021c212409b8102026a13ec08504f910ae043842a82e3194c0b846cb8f921cea364c7c90f3d1b1e3e3877e8d8b1f1c37e46c38f9639d2360c7cb0f691ae63e587628d5f1d3439a46a98e9a1c8a350c74d0e191a763a686ee8d371e6c3c546998f361dea34ac79b0ee519ee3cd86ec8cf31f043b846778f821e822e0c7d10b8107b63e881ec8ceb1f443d646458fa21e9a31cc7490f5518de3a487988c371d243c146158e921d522fac7970f7917ce3dd87948be31eec3c045ef8f761bda2d7c7cd0b5d17b63e687508b931f3437d45c18f8618da0f6c6f903d9005e35080168b5f1a6400b459f80ca2b3a2cec0f300c63ad22cdc6631c9d16663328e528b2f194c70d40a9811202a2052c0890149150e32a859886171964185430d8cb20c3211bc06b046d10ce0468432886f023421b45278cfe17ba11dc06b047508e60358238847b01ac11e435b8d060d6a292c6530ce912c632b84b08a431a0429045238cfe17ca28fc6810a45130e3408524896f1a0428f40a38112028a050c0890141029e04480a6896b19542cb44b38caa167a257c6550b3511be32a859c88d3195c25b44398cae12ca214c657095d108632b84b4883b19fc2f844178cfe17d2200c67f0bd90c2632c8308861f196418743078cb20c1a1f8c6530ced0fa6329867a8737194c33c43618d060d821acc68306b10e460458e0482df022c0b7416d811605b20b9c08b02e50e26340852680e71054039432f8cc638f218ec6591c4d0c660048a448627002452142f380122902164c009147509ee0048a3684e30024518426f801228ca117c29d0d25089e2c0803684431cc40d4c7c10e3d069606a8eb0834711542b24175834a1a440d1417189d6199433a41238372019418d8e568243158c70e410580da0fc205ec24b01aa3a32056c3171d1901ce024891d00921a0c039837a813f1d243b540738c7a192419980730d0601241be80c3018a3a743448687013e0b4c056804f0266069c23380a2815b1a0c024837d01860b3474e86890d0a0aa479181331e99027e03980490d060df40e680090d0219fc70a89fc80eb1f2c36e40738d0601241be8e9d00e6073403a85e715c23a4203ac6890d0e1a045528b090a0e04fc0998569034e29bc4614073801201ca024c075013e01241178b2e8093012404580090d021a0c05681c302ea009405e8a3f01c2032205ec049013e02b40e186490c7a0cc405e86810d06022c0ba8025044d02f6024814b0c9218f404f83310e7a01d405680bd03863acc3438685020a06a409040ad80ea027c0568ac3163e0e3458840ad809201d404f8123044209c4034814b0c9218f4198873d0d12022c34386810d0a1a0c056812104de396c0b980c3039608dc0f782a3014a06ac09a8171062a0b24560426f80d2089e01882368443012404f82270d0e1a140d4c40908ad048e0048391147d027e03a80490012027c09c8a43147e02f604381c31d46061c0bb8eb300121a0451d8a311e1e28b451782b100c606f4021812301321ae43e686c3017a116c7088a44824700241418a38813f01d4024800902460e6c04f8a8f147e2cbc5618b1100c606c4099808701ae29dc077813f166208840e58b3305e606a2110c0490012088451f409f80ea027c03a812300920e44099813f02e2018c0de826f03960bcc1648a6d15962b3407784bd04f50b2631e8647099a1a1c2b4838705910bce22d8f8885932c5c58c82c7897a279213dc1250dae1eec3ae840907fe2b14563839707c109be03a83910092088634486871d4606ac06c81d581161d2a0b8c0751f09048e0048123151e28fc099813f02e106a625e8a3c82e318e4343864709622cc453b8aed001228fc322863d081210441ff8b2b166a2cb42e284cf093a169c25f89c4824701d404f804900ea192431e833702961cf41c886450cfe10441ff85c50c4a1c0c0d48220812303bc091407580922354048806b0092052c00486890c72192431e868500ea2a3c51f8b2f15fe038c0ea8b1f066205c4169873d1cca08dc11e82a90bb2179c56c830700623b2c59a826f1cb6051453b825d13c6)) (q (ReplayFast.packedGroup 6 0x28a19bc6410c9e0cda587c1bf161b1304092471184960abc388401985260062585c1bd15f121762af81428603091469940198032009c18082148c8f05fc067809a89a701b403586690b89002629f80c700da01a401480250c8e18f434082710a8e396c26984c100122172584c31b0c1d2c1e2a086370db527f615a89fc960b0ad477541e7848a079a581c6030d252c061bc8bd8859301a4164806b00d200a42a3807380e60c4a57fc75d1dc638a4773800b024909b6398870b04d92bf62b9854295f7192c31f84ce95932b245de4af985761f9a2e3c72d05f9170e2e3863f0b852bde25b816e95eb2bd4670817d185d2bd60bf817918452bce25c855695e30e642124a49836e2922577c2031e5d2bb65768b6102fa2e2a576c17f02f22d7a573c6010bee10ca3e8c015000a1f42572c4ef0aad2b8e2ff84b495c3010476e83bb15bf17b43564add8c0e1a4a199c667068a0cca56dc34707352b6625f8ca28f970e543e54ad79a52095c6ac4ad5848209145e7479d85ae080c2b689d50cbe1e72569c34904352b46333839a959f363425f8cb2959b2b346c88d830b46364a566cacd1be616946fa4acd8b4e16a46ff4acb8cce0fc2564c24117a52b1e2d38b6e958b03043cb4ac384960914698433380d60b741994ac18ae6171234bc69704592afe1b2835a957b0af41164abb8a7210a2372c5b31cc1113e22786bf874210c228cc5191cb105561a782830dca055400180110d7d1b9637286e30e2e1af4376800501312ae61b38e08956f141c0ad46bf855a1afa095c1b701e604aa55ac3af0ca12ace28d8e30956306f40954aaf80d608e401680c88f0b1e140c14aad890a19b43284aab820a104a554c4f71ca9162e2b7858a8bab15cc2ea443f887e2a9e34a87a287a30f0c1e88036954b08041628290954713d44b44aa18a06386254fc6630bb60fc254ec0891537181c10782a8953313ec1cd4a97879a104a54ac08d0c7e198c20b45d58baa12d2549c66307e12a460168236951f140c1cd4a8d818a023404586410aae0e22545c4e714c92a26280839a90e7054443944178a46105c2fb862294ef07440c04a6394da298c1a78a76950f13c42144a858b1a2a0e33b873095030b5c17b4a7f8cd2054a53ec53109be24ca53bc089011629dc5314a6d94da29f40bd817d18d929f65368089180205e46154a7b818a02341c080488a13107c2844a79811a022c2958487098529de539831b18b6324c0bf8c1694eb17742924a738112022c66d8c6102fe3072537c20113a929b6044808b183e33740bf8c62903f116440f4a638112022c530ca6314c231bc0be8c2c94d71cfc39c4a6394c6337a534cd071a3a05ec6274a6780763b7474986d094cb19941cd4a6398ca05fc6104a6182f205ec6034a5f82fa30c252ec66509de0e6a52dcf1114b33a2c7684a5780b2029252ac98306da028a529c55714a3030c23b45618ac2155a524c0f31459039e0738a47838a0322522c0e71487071c0644a4194822f4c1278d5e9483098c12482611779238624688e08b2315bc2c847c98f920f8251fc4170bf610c251ec61b0d6928ee03684ca9473333466785a5195d1afe14180990d7e225251bc1b701e605523a3c04b0e8d28d67178e310bf6149a519ce0f181928c624e84d8820f12740838edc8d9f03bc0798bf8820f1b3c083445588aa02943018476945f0e5c2d786ac945b018c51e4a1f836e05547b381249423017c01b49fd83d20a1444a49f9855a07a4140827893db11842d183e293cf06c4766812893c7199c1a2839a85370a6c4efc0dd0149276e1a4830893ab15b42c649c58ada3a224d4c5010a6a15a24d2c5310d2526862988428933f199c2ee83f0933703d40b64993890e39524c7c487085126362798968930f17dc349498381be02924bac5250c7e150a33cc679088125b62ee84b492d314ac24384b092cf0b7c71649638bbe12d24a2c3cd1287121421c4933890a12c2495c6750e35249e1e9846e923b391479c49198cda0cc247cc52f11c123de33688e989ca1332470c1650a4123561e68e3491a315e42bb803683c30d9434941db83c2076c06448b9822a12c245bc103030921be354828e86ab0b641aa486b89ee38e2433c0870102110241ec087010a15bc2f5483b88fa143a006c0650ebe3b8c7418ee7001a08b241ac01d0429208602c80a2838307040db88208383070464c81bf1a1107060de81b9038232723c5c0e90f1520860dd81b91989207e1cc87d187c607f403847cf838e1f3607480c88123010c03180cf0f9a02441df86b68f9b05fc04c47cb80820f8c3e4c1fd1db91f1e02780a28f8718ac30f47c18a320e42379c0990de6075a37cc0d504960ad40f586f88f7f03d40e1818702d91dc62fc87708f7b06c407784bf024a136e26d861b0db5089e2c182268f77161432843ab8a721a4a1d4c3ab075219423dcc085056e3a923dbc36b060d08ae18d81231d1e08aa152c29b05491ed607582cc8f5b10fc34a87328dbb00ec36e41e783ce22e4743822a8f573b743d3ce9301351e8601d8edc8f3f15d425a478386fa0dfc1b387828f3703ac16847998c5e1a4a3cbc62b05a51e5615c8ee68f17158c0f1478385ca38b23c0c1cd01911dfe27084851ca91dee1ca83e08ee707343fe46f39de21bca3b8c5750a451dae2bd85c48ecb17dc29147639bf2) (ReplayFast.packedGroup 6 0x12961ab84150a5a2384081817710de129404b887f0edf11c450244a590ae270c4de8205086626e401a8021075a205408f821d136e31d463c84bb09fa31da1abc4150a5a2384081892f06ae1a4428a8e2d05aa0b9449d8929076a129419e88de86af0d5c47044a58f5a0bda1abc86f0a5a24bc081817710ae1a0c4a0893b0e9a0ed449c843300420eb41d0811f0a4220546428c8902960d5c49a84bb19020e2c25244438206110c3b787750ef21a7425188b708f2052c290487f840a0ed443f47f3886600d401087f291c311c44ab463b8a4218ec34947f3875e0e8458a46af80ae028a296c3650d0614b43f986af0e9a14541ae8e2d0c9a0bac172837f018610cc01083a101460aa44b6821a8d5f27642968a290fe61aba43ec31f0df62a02357ca0f12c221f432a86af1133040c46d46af938628741da86af0406248a357c5910f461e94357869905f618d4251488f81be028a43fc591154e110a43ec52903c121be24a816b0a4121b633485be90af0e9c21947f38a5e05943f9452d86ca1a0c296885690d314dc22284290912121c23641e18d060782088c08d091610a425883a1022200da13bc08d085212c41d0827690cf0e8442cc4fb0851215e349865310ab11ac50748538042086a427c14b10752106299874c902b139c33284c890231a643d1480987961752250c6350941200e2e985731005201e07582d29007198c2df47ff86820cec47847fb892219423bbc47d10761ddc24f47f38a4218ec34081e08fc30cec54047d9842211ba3e0c1c301911ee603189e6894b040c2528e4103011ece0e181e280130024349415585620552379c0cf0de51ec60dc87b8815b093c056478b81a6075a115c2bb045502f615780bc8f130224594476d8bfa0a8a3a1c24f15851ca60dd8ab68ddb195c556445581be1152375c1df135115860e385608dc303cc50f46df856e1bb2368c4590dc11b2603386de8c8f14c4543462d83ea2cda2f5c1cb164d17a60e58b1a8a33010c32343198cca2a32189c1cd06fd0bce06f8a54859314bc47042a5838e1e2a13dc0df054909c606686d084df1a043418173006619fc750846d03920122004c6830cfe00940638e5b121a01a4138826f01e601b417980290d0211b41898459059201ac13d82af00120c642ac84b9036e012474e8efd0e520e02286c2df167111060e5851888430da454e438f83961f020d0c05503410a6e3418a7a815702ac2fb85f910fe1b243d98081010e02142fe87fb101102ae0438081010a02ac62286c905361ecc21d868d0a1a0e3c40485eb0dd61d0c1aa884108421f6434d84348843020c04081850206040442c84350866121c1d08420871f02ac04080850d9214342ff82170c5a30ca05ac5a90d2d02ae364829b0eda037c1c784410f6610ec3468083010e295c05380a500aa02ac40485eb0e861e241aa88410f6221b4287883b08f2108442c40ab8f6617fc21d80a500ae013c05381770156000405a8083010e021467c8d2f178606242f48d1700e23e5c35847b182ca147a3b6c6c901be1ecc21d850d014a0084219469b8d1e1a3434ac1650a4219d63278e2c8c5b1db42f4c20303fe200a286c38f08831ecc04380810c0e180c43f844110790e3e3d980870102021444788070bfe1fec43e4355810602141aa429b8d921ecc3468083010e0204042853f0536223c40385ff10fa0814147871b0e4238fc34a850d088621a41d983b510ae121c3ff429b8d9214fc3d9869b0bd217fc33a8217010e02140408c450bfe1ecc29f869b087634bc1c7862d053636740278bc304be1db21c7c085010e34bc0408c450bfe1ecc29f869b0876365c1c780d91786095c3b6438f810202140438c45010633e40538189071e345a3b6c7eb040a1f8233ac6c90f6614fc34d843b010602040428433086a008428d8983183d17a63d9853f0d3610ec40485e90c1517ae040808503520a3c0ff87f28bd3021c04080851132219c3b687750cea1aa42f485eb051e18342b5857103f2222c33185d30a4a12bc1fa85be8d371a3404180870102181c301887f107a1ec434a869b088614341d983b510da2164243842909e221d2403c88f0c06201a3fdc2050ff60a3a3ffc4f90851110622087b08ff71c84220c69508811ece3d985ff0c0a21523d9c7b3109e180443f47b3810202143fd87ff0c0217ec4478809107a081443787b28fff1fec040808510aa1ffc2fb820510a60a3c495883c8ff7180c30488548d931b2440b47af89c210a2364c5f7102a17fc409883d0f621a5404380810c02204422186030ff602143d986a90d92162414746c98c061fec2ff88130bee205441e87af0d9215bc2c682010fc52cee27684ca96730d8c1ac4a6f8b9a29ba4eec031003a086a3e4c9dd0002003c3e44b37864608ea59ac64d0b892cce2ba85f90a8528fe51f852696630e541f247d181be029a34bc7d10d2d2cbe0e685549627016c08f4591876a164252fcb1314be338a596c53109612cae33585730b7d146607e8518965301a406c80c88f8f03643e34ad7890e14824cdc1cb133515fe2bf803686032b5c1258300964f146c2aa4b25859a180c1694b038a6a0db45814b2381aa01c2590c1ef04752c7e7b3815a957b16a455e4b1d8c32170a58dc51b02dd2c662af8556962f06c406b8a2c962b08542374b1382fe05e46134b118896))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9e15a8726957b018c57f46f78b521bdc55e4b6183622c9a524c08314912d66273852489e313c42b44b5782063ce2349c3690d252d5627a8b2c96a72e646728d0719e2326c1228af888af022404684568b231644327891896a3190432180fe8f070d9c04580c50f0626f206cc0d9014905560688154969f3abc3564b4d839a0df25a5c5790416150a247c48f07612d2608a81df09ea15a40ba844109612d1e0e28854968b1a0c1b38724968704545514b418c32149a3fdc6690ff52cde0468b36967f07341ad4b3d817e0b3247cc3711295058e0b188f8909f017c25a41f18c9a07c44274835806220d259ccd8717da092c6db4b37874200da594c00b0d852c9e07781249637151c0244b15875a10c256dc05713052b0e27a84689573030c2ac4ab799fe0e1c6714ab593660dc44c5415f82be148253dc66b153a1942478c03d1db90e761ce88f08e8729ec5d287431a4d2ab60ff826a821f043c01b42e385c20b8c01b4a9d85ce2ab2387c0590e1d29ee54e8a7a955b0ba401b4aa79b5a2f841258d78954b2a946ae826517752a96126825317a12a7612b824117612a4e5eb8da7049635b2546c66d09220ba432841d983b2073a53dcd550e862f223e4c0670f9129d66e185071a012906520826704c609445d74a558a6a1d3207bc0f701f21942504c5030a4926de2fe867f0d2525ee0e3855691cb23946aa82531791253e333851492931ffc47347878f0e1d342978430927b26241b889b09267177450748f9892a1482472c24d04ca2ec246fc5fd06da19fc39247f3929e252419f88e48e4b14d4349444988921a4a354c0c306fd19d628085248cc3198c27e85db0a4918d653786a9154915fe33486510afa15fa305c6350a15180619d897a8a771384499416182c2283a296c6630a590ea653d872a82cb08143f9416182c228140b282c989d628320b2ce490a76194c0b083670d060ea429c86930c16059450482c90cce21aa1d4ce490a760d9c0b28a09139e26e44fa82c905ca199c1d484d515b514ee1b386830a761804506416582ca19d22b7c4230be61502164c9f5127215bc4bf89e512ae081416b84830cc21c94221416585920d9c0b28e2d05ca153c53a48158bb605c23f9c7f3124920462e58a928f0f14ec30047778cce0d1429644eb8cca13ac71c477589d60fa239ec11509f612c2300c6010e9919d60b283670cea05941b388f9102a155a147c28f0d531aa43d245ab845216aa1abc35708d91a6e03680c88b17128c408858a8753107c1da8777029638b2199c3a9020905860b08a0e85bf1554266416194121a0c1b38a0d11be14bc4fa869b13720b7c49e89cf08fa05844ab873d0296381c3c3872f0eea25fa16fc6951419058616f816102ba0cca427c4b500be085216fc36712cd084e2f0817082c3177c1b382df137e084c4db85ff14aa258c2a181611ead105620a884e950f39fc3ac4a7b9c7e142a199c33306fe1432109c11d04260c32437c2d703fe21ba433c3d1096921561bf835a8eeb0b5c42a886f12291cf63ba85ff0bba219c39e854294ef07bc2e24a7586fe0d724b1c5ff12c529562ef85ff1c5a219c17582ed07a128a62b984ae943f0fbc43649e78bfe12ca39ec05f0e7926de2bc8577136d253e19d894e938f25b41ac49c3804e03224dfc08b1c5926f6045835c936f0d9c4b6803713530584716496d85d60bb401b494f868223ba4a0c3a1086524f629c83670caa1a0c34985ff141924be29c811509f211a246fc5ff0e99129e32084a70a49235e0ff82f490cf1dd425a4859890a138c2144815839a0d72404c60510111a6e32a8605102910de7118214875f0ebc25a41e1874210da050c055014102a630181e0805300a4054869b086a14dc23683ad10cd1a6e05484870a5600a434d886708651a6e0548029088a14ac2438858805300a434d8a0e90ab24e40ff89148ba317fc2b985d1096900a642a80a9090e14ac2908a0f086600d4014802109ea09da460c4f9096122be0c982a890df0cf417a48158d062ae23d6c5e31c3102a623380a908691a6e2358434815302a416a443f8982304216ac471139d02a605484150d3610fc46b86010d1a25743d6881505aa26fa40ac5ff142d1eb6301893c887f105447087ad102a10fc437487f8bc62a82437c0a90bfe1dba40ac0a90c0211c44dc47ad8f5a02a23f9c20311bd1eb6301847112711e8e16b87250fc1170616b865f0b811de616b82f48eeb19347164695868e267a33cc66514e918ee341836702ca18ea250c67b14ed0bee397877909420bea2c8c66d099902a623380a88a5b175c1f844c98cd20fbc2644515868e0fc2221c2d706760bd216ac3b5012e110a054c51505aa22fc29687f305aa14b44a78515136a276449889d1012e0814054449f8a0638e2054c857139e10cc01a8021075a02a410e8815187230d44e384bb09fa30da16ac51505aa235c29687f30a5a145416a88b1093e22ba21fc205076a10fc2c8449f9176215c46d88cf040a0ed42198591119600d401083ad07421e8c10e88151a7a34fc34c88c108f612ec24f45158a5e0d9c34a42d58a5a1fcc29682d512ba10544df893d012e285c1da84430a522822252c5290e990d5e1d68ab485ab14b43f98357082a238408184a50d2214a428a8e2d05aa0b944dc809710fe26043ba82f70cf21cc23bac33d122d) (q (ReplayFast.packedGroup 6 0x38641bf8361026604e42f98417111917ce044808b02ea20a43ea8a63107110ae5fe858918110d1606280bf0112006c016808b0a060dfc16985150c86198c54a842b06c204e4099834902ea086c1a28a6d0fae1f542e687d28a2b172c5044319811a022c32083190a52130a215c5cb1c3110962e5894f1145024e049888d110a105e2e687f8812b00b411d80c501162eb45c680950c4a105c326837f17660d841bac34f10950256016823b011a2edc22c808916c6022c5c68bad00ce03141ba8bbf0b46221c20e85fd0bf62014428837f084a025c04a87b1176510960458b8d01e62dda0f5c63f018a0dfc0f58897082f023420b41eb805a08ec2f2862503d60dd42d3888c86eb2eb42f38bbe83d700b411d808d17b62e0c5db8c67063620aa049c0c5012607ac335837e83d7024c06285cb06fe056628a88a2813f05ec0eb409383d6019c046808900fe022c4518881101607042f98b7316ba2de45c38b830a0e117c1cc80930da210ac2128b890bca10f4310840516fd024e15b8507069e1da43b3809f0e2e1b8c1ba872902b2024c00886de8d9303142aa8b590ab117ce2e587ed102222040de85a100ce0234044807f011617cc5f78b6b17362f1c22c834f056e1b243ac8ee31d5e3b9c51b80cf02fa2e7c0978b708d93023466e8bee8be7198c2d0845f098217cc1f3808b011a2e5c079875d1c522c3a2f9c5a10112022c36487591d5e17cc3b58b5f069e03cc39445f38d921d742f984c108be06f404589af171d1dae2d086c91dc6117c0de806700fe022c15b87f11dce03445c88a910b8618ac3b548818b4202340458bdb1726202c5be87f117bd202e33185cb1016210e2af8524901703142e581710aad1fc60db80f3098230b436447ed8cc6172c28a47e581160d941ae470181160d8c4b3434581120a84405889104ea210a0f5c3451146172c33183f1068e16840168237176a006c5698bc1048e07ac3808b0483d72f040f5808b172a02245b380c5050a27f436f834d16010d163f8888117d60d142e680c5005a08e45da83470fca2e0418d837f17b10d165f5801b005a1fb411c8bb5048e08a45d38829068a086a440c8810b9a1fd25f5c5cb07e200b454a86670c4a08ec5f2cbeb0b4a2ed23f8c5cb1112140c70c801b005a08e43f88bb5048e2b4e5698ba68c43188419786249007386c5e0808d17ca2fac2f388931006221a136c26d05f1322631f86431911389e30284b48e9b180c3a64e2186ca271a70ec03702d60d72176c03305da1dc41af816b0861386e04687708fb3181c1eb87d88edb0d943b68e158552384606e80a2924f15e410589269c1307bc5dd4e07919e080c4544e0584063c0a6ffc0d31db937ee754877c9bf307f461a4df783fa01da6fac0df08a220826f6c1bd164d37ae0ee854d0ad137263298a0e8b57197c2d5499f868a267a556cf451559370e07a85e88757195c1b683aa88db399c18e8378875b0eb428b846c85c30b841834d5f8a6e0f4c2144b3f83962cfa69bc22905b60c7a564cd3715922eaa69bcd5f0496091469b4d5f9a5a095c6af442380c2035415684229b7f00d40168027003e0d9c4e34dad890a19b42674da78d1a1a4415340d9809e036247bc48511ed367602e84288a13120c2844b418af62d026cbc605096503e607a80f90a411ebe24287ae9b2736fc2d38d609b170aec11840b588c202d26c4c0cd00e12f4632f822917a135fe6c48d8b1afe369c1208d6c9b17362c12c82471aa9362e698824d1a4d36266c4826304ba09446924d899afe090c12a8d5e9aff34dc69682491a753576074856898e313cc2924c6b98ce36246f585a91bf5319e6338d7f0b46362a633c5a70b4a37b2510ca211815286650c8bfe8ed718843b5862298c3303c634817b18e52886638817b18cd2866630817b18d51bde1ca81eb08c21bda48fca19123d10de0298436943328642e68a209a7f2a440644d3d8496310a680c03f1a0134be1328a709a5300fc76e4d1d8076026268bc0f302493426282816e9a03095c0384ce1897e136266ec39908b20f8a66dc2db06a5307e0428083183d333e029821b042a32ce30384b48d4b0db42fe8a54802b0e9c082400d801a0f8c00780150d4930be2fc8c2e99470c8464080630ea12a060818a80993b138c29246fb8df6110a3bac6650ee9324e171803702160c22565c34515953226183868f0a85321608d84f90871320618f8321037a049263cc6810a5e1d323c8c54102ae3abc3c8442f885e12da63ac491099d2cde02f8b3698df16a42d28dc8929325241a0833f12951f360e1808b0f9931b60e1816c802f0e5c026801698cb062c0b74b4f807a03c40bc80d302ae2d3c76e462d8c5a04141998035064e08ea631c1bf097a2c9a62dc45f0ef530e607280690f0130d622c839907c11eae21e87aa8f1706d43c54107807a041a619c0df0896028c0108430985f15d42934ad78a562b5a616c75d1c520492615c3711e6d308e32186410a421a441ad48b98a7222e2610c4f91ad1305e1e6896297a7000c0924bd185b60dc418f4bc986ca0d625e1c5fd0a4d2eee2dd82389717086c10c836905ba2dbe1a18308817b0c5c05e4b598cca2d625a0c5f716811cf629c873c924f18144934789839a1e223b6c3650ed9058e29781629697181c5a5498f8a56263a57fc667068e2a2230bc2bf0c2d) (ReplayFast.packedGroup 6 0x9c0fe85bb040e10fc60541fd897200d40828c0b098212fc6088c0f03ab073458c4127864a07f460240e397ee038410f80e301c22fec6098311027e0b4c607840907fe18ac6048c0b182a0e543eb8e2b13d9038609c841107fe302c0ea813b181e03840938c07180a0a045fb84bf062a23bc3ba88ea85031044609813b181e0ffc6058409181203840938c07004601a41888bf7037a12fc3ea86db0ec2316c3e78c1083ab03842088c130272301412e826317fa300c02981ef1cc2399c71d8b8b052e10242ea40e197fe038460a8411182604e46028251081230241ff8c010dee302a070c1d518061044609802301c201a409c8c05050203220eac0e10f2d049e4128c130806302c09381d5182a300c3148222904b01a407081c50b93008c0644281838a0e0c6034207840e03945ad420783d207e42dd8c0b0b62304c2d080cb007e097c038881f0d561ab46068f1701d61724601828113f2081c2f2880f085504ae156812a901701a407180c88ff30c442ce8bf68ebf03ac601471f83660ac436141fd84ce0f8c0fe8a7088db021415b8ee6856b0ad460043a38746284201cc06b149a292c680807117fa00e40f78041006e0e8c604443f8f0210fa18bc45f1016304215ec77b0ff108ce3b0877a83ab0b040938c1501c201a41ed85b1047208f4730813b180200b41738bfd0542303c09c8281180a2fdc12a84bf11ba132c3c08918824f049c5fb412b85021c7c44a4127904a11842058c090ef61d743af8e291d0604e4602812b17fe0af42d4831704660044093412b980a04ac1888315047a301c2ed81c508da1fca095c0e1025604a45fc81ad03a920965fb84bf0276303a40ece6717f920662ce8bf8902310445ad480f888a2502405c459181a023461c46118b4a0abc3084805810a3002401ca7116b51f9e3f38bf68fff095c5fe47f988123022387c2950e1d1fd624288e88fe326ac1b889848fdb26041b889a6898f24a41b8892c898b13142638e508c430d94310415f8a5e057a3efc34f04f91f6e1ca89ec8faf06c43eac4bf02511f4e3698eed0dbd1ec62388dc88ed70334533476980aa047a3b3c05d023d1c96044802f05511c5e35880768df7118c37746e38896215a364ca2d157a004e00983e08d4f091c69d8d6d048a2f5a123c6a704a6091c5d246a79a4e097c5d846398c7234b41338ba08c73096c12e8bbc8c430d7c0e483588c0b07742b445cf8b9e18145b2824d16c5181612982651879173e6258d3d16d9171652088e51525144e0e585131d4107c60f88216812b2b242e780950b8a2b242e78095174517ee4cb837112ed173e564825904be091c5d745c5849a2e8228ac44d0a221afa22bc08d0ec90f4e70d862486bb0234045835d06c21a4432784c286eb18141ba437994be31821bac53707a6115a13ac3cd0f5d00be00d802d0435008e13a8877004600bc2e5837502e204121bac5cb0633140c172c6630a4909d6011802f0b9609d45ac8661020909d6238889a842b182470541598076173c6c486390d69024e24185c08047024c01188a2826f02241538089003600b4303821b0541008e17287f90046031405f8d3f003600b41bf81370e021f941668215012904de09b85cb0d920c64062808d01160564261852915ca14920acc6c90632031424688430aad04de2e581370632282209bc023018a02fc69f8253026e0dfc046808b02b2339c6a88d4f0a0e20dc1b8882482b3008c06280bf1a7e094c09b808b06fe0704030808d011201fc0ac8cef19da307464a8ceb08b6033426082b70d4e30d20acc0c506fe09941298023017e34fc04683751ae632b46b88d570a0e130416984eb10bd04de062837f0116354c6bb837519e50256129826504be3492049c09302b204dc04a85cb1c3617fc13a4095812a226c172c5cb129d09d63128632826f02542e5894f026d07ae04582e506bd04de09b80931c36224c3fa8159017e0b342108819068207ac444802d0472023413a8dc70bce18946e542758b46169c3128d6e826f056413a8093017e0b3421088890bfe00b411c8655011a00ac00d85cb06f201cc2e28515026e2a5c08f45c586da1c9443b451582b2222406280bf0fb6145423881e28a2b02240458aed158e17121bcc089011604e409981750fb617142d38a73143205e40be8c2883d70564444802d0472022404581eb06f204e40998a6d02ea1f6a1bccd4d0b4e366213ac0bf05a5056604a866b0b96056204ac0930b9602540628023017e34fc56086631145025613a8095167907ae5e085a7175902560498607084209d42fd8e1b06f214540f58625012a200a2fdcb3d0c0e108405f802d0b960b4c1bc8503093e25d431f85f38812333a1bcc089105e22243fa834b10321fcc32f822906f20b5c3f2836506de0aa418f81f90df50de60628379005a08ec4178819108a222419d83711b25171657a8a2084eb09d4062837e84eb09d404944258bfe18ca04ac0931c361894016823b17ca169c04a43458ae6198c2e28e6715f909d645185cb068a0224419837104ea203c210860705420a9c40e81f906da1ffc50487df1e060c64439427586e2386c44b82751b2a0b143fc43458b96212c045835d0fca1a3c00d802d0a0638644ba83490429024e0498425068a228a20bc64316690d160628023017e022c2e583451a7e127c28186430cc6))) (q (q (ReplayFast.packedGroup 6 0x94c00680d317f6070c0e28bf717f2301c18d80e3045638a40028716801b00440058bff04a606b40328c0b0b4e003415d8c07004e0772032c00b17fe094c00883f31812010415a800b17fe01940d68e7701062fe40e482228023002c5ff82530166087c608845f1816004403c421f80162ffc0d681cd043d088e3f38c0683ef0c6c60340119d4e0efc05d800b17fe07dc2d0822d046200445fb831b180e07140e68bfb18221b5425e86fa83ef0efc059800b17fe06b40fb821f980e2be45fb41f7838a07240e68bfb17ee1b3c60886d508b612e400a8c0c83eb035c06a8bfb01c22d6a0eec1ad039207345fb86cf161a30420adc0d51a01038e0e1881917ed031e2d98238804f38a43588a708017002c207815a80172fdc0138bf703a2002c0a1402797f6071460381c71822070c5fc80e3004e08e411b838d0b420c4460a859d0db217d430b402797f6071460381c317f2038c0fa8c0106c20d3c0ee88f480172d6c07180d3001630541c681ef17fa00fc03886ab077e009c60380c7070e0f9a013c1ad0392009c367812480172d6c06980e3035a0eb415c800b0002000c3cb86a28017038c15c80d3035a07dc038800b14b107de03080e3035a034c15c86fd1cee2fe415f81c9180d056e1ff80e1028a303c5fb815b06222fec60584bf0fae1b6c3b081f71822117c15e41f782b60c8c19280e303962fe4603821f1801056e071823703ea0ffc6008c0b17ee056c09f8c0f097e07dc0e681cb180e2fe410fc361069e23cc2a688f483ef038c1ff8c0b17ee08f40ad813f181e12fc59d89030cc2241a0adc0e1043d038e5fb81f701c6056a0fbc15b07fe08dc0f78bfd047a07dc2d88c1304b2300c315880683ef302c11b815b03de2ff40fb823d0822304c436825d180a04fc60784bf081210ac51489e881c7088c20882351826038c601826304b230145fe805317160d0c2b985f2844703845fd8e61047a2ff418884111826097412c8c05180604fc1118c0f07fe302c25f87d70db61d8415e862b0503118460a415b96b6056c60982811cc22ff412b83159ea6300a140cbf702b6304c2d88c150b66302c2308327062a30440e681c705010c9e0ad8c1316b6030c11b81ef17fa095c12d8c03180a0b4c1668b250bae0aa41b4834a85030a045fd4315981613042d081ad062204a436d87610629056e5ad81ad0186293452583e504be099c1328c1117fa30146018e671cc20c941918311064e2fdc60380c717f6070c5fc86cf05a616745a08c010da60d3c757872902b630342828356871b08e42d88bbb18160e3420143e5839a071c5fb80c717f50e36609823717ee0e342608c11039a071c6038bfb018e038c2db438d846e2fdc18882390b4206b409486db1c521d84358838d16b601dc00383e4871b08dc07080e3027e2fec601838d1809100e11c8bbb181608dc18885a1035a303c5fb84bf02521b6c71487610d620f945988007181201dc2048b5a87cf304c2c98c02875b11841fd8c0a862b13041f342b98c1a0c440618237047a07bc6008bfd010a0ae418a862908062d6a18ac31118020ae4042823703de2ff40fb823d0c1a301c18a8c05075a0ffc09f8c0b181e12fc2048411181228a4609886d0b1224121d6cb5b018e1bbc60984610b66302a140c0c718262d6c0698c07035a018414083111cce08f45fe8c010b6616c46058c1508c211b47868d288503031c6098b5b01a6301c5268a4b05022ff412b825b180630142c98c15057e0eb460585b3047218b460084b9098a021460884630f71164e0618f5e875b06b415f8461075a130460881cb17f21b3c04186a2875b20143dc4281818e304c5ad80d303de399c3728e61181616842d88c1508c21f2c604805f0b262e2a063cb5b01a6301c0d680c7018a29345258281182a0eb412f826717fa30140f78e671cc238241938323062216842da8c0b0ca216f460881cb17f21b3c2ce8a5b0db638a460487610d620e8c76e8495000e0f8c22c8a32875b0a0460a8b5b01a6301c0d68061149a292c34f83111cce2ff401f823d046e01c42d085b90b76079460086ab1e1a394460582b708da3c5c40f845f181a30441d681cb0bca1f7c5fc469f96b6034c0d6869f17fa00fc37e807117f21aac0e583bf182204a43e4c4c1097a302c37dc3fb181d1a7e1408c1516b6034c6038e09181616f45388c110d56072c1df88188b6f0e1c601428196b6034c1408bf9039630442318797180e06b406380c500c22934525869f04be099c5fe8c0503de399c2de8e6106220c9c1918c0b0b6e194407e83a318123c4452d8b290d551a7e60884630df60c44733869e8df7301c608846301a606b476c85f50c2e1684730869f8fee1bbc5fe45bd81a606b4260845f0f920adc60042818f2e06b45ad80830502302c2d184610d3e1f5412f81ef17f90a060e8814b039e020c3cb860d16b6293452586fb006a07dc0f784c517fa041412f85bd0dde394422e828118191bee0798b5b0df606b45ad8e670622296c1f98c088fab03cc04181ad016d1e5e15c8c008df72ff401f825f0dfa1bde18882368b9301b42e44629838a07345fd86fb1821100e201843f87fe302a201cc15005a1684230840307ce2fdc3ae8e2901c22fec0d881250d9e07243a5440397ee07f426081cd18210a0628b8a3f075907f601689c2804f30040f78bfd005a) (ReplayFast.packedGroup 6 0x945ff8003017a0c94194832b180a098412d8c0317fa07bc0368027181102f600680bb16b6399c5fe82570ebd000e05e8002816f07a40954003804a2ffc4028bf7001a032c05d8b5b00c239dc001803f0d462ff41888e66804b2fdc0068805016e009205ec00d17ee02de0d881dc804b009400680cb01762d6c03081f6804b003405d802516b502d6603800d01d203ac2db8bfa80db07bc1d1402584961d7a008c0eb001b003460580050455003600880b9001900460128bff002201b415780bb16b6092c0fa8696802316a42d38011182900361ed806d004a2ffc15780bb16b6092c0fa800517ee02f460280b70b4202d460a80110b96008c34b845f1822001c2b180c7001a301c3c08557027a2bec269400d84960c6c6c587051d4e38a43558ab100060032063c4bf027a303a05ac0bb16b601b40128bff055e092c0fa80b4816f01b40128bff055e02ec5ad824b03ea018405b8c150b52118444588ac816f01b40128bff01762d6c12581f50022169c0638c00804b01ac03681f501762d6c03080051156303404380b71816009422c839904ca095c130801117fa301460a8e61126e0acc2d08c0717ee06f477240b780d60014064802301c501e621d8426804b01ac03681f5016e304c0088c15056602ec5ad802500f101b60368c0280e3399c154406d8246008c036807117fd01b60368023000a169c34d8c0a80db02ec5ad80b700d62ffc12987ef016e01b403585cb158a170a05bc023016d031e19a8b048177104460980e5004601a405bc005019102b61598ee680e300144234065980602dc0e8806f064a0502008cc130022304c0918c030822019426a814280cb001407080e916b601c4125806517fd01c60fa862700e230043558f17017602b45ff40bb800a3a9c582859f0b422fdc18d8c070c3e179439340ad8b62398430f8c0117fa17944fc407181c2200a032c5b1155d009e11b8325180a009c60582390b4200141ca804100e2305403283e30ec21ad403b8f5304ce304a038c06b000a16c460980230ff9009e00280c71826008c41f40259e2e001460085e7004a302c2d986e517fa27e46018239005a20fa012c45d0d72179c36885050d8200942d08612804b179c1df8f170002001411e823903ca09f41a68e590ff22fe200cc3f3181201041fe8c13004601b400280c9107e106c0658c0310ae01c42f286ab0d821842004c0071822117c60583fb0285001e5fd8b5b016602e405d800700d600945ff8c030c560024603812706260c44746400980da302c22c8c0d016602ec05c806b17fe02b460280c1149a292c18d81e717fa0b4400c82970012156c2238476800f009c00287fd000d009e0468023181a304c22c8026804b01ac0128bfe800f2fec6018007016f0e1c60340398dea3c346ff400797f62d6c0128bff000a2934525885d0aae001c2f58c0d08b2302c2dd84c50471001e0028557097202cc00086cf17f2001c1a686d5070238a4194832b064a1ac46028261007100963078b0906220c4c60340078172155c59784b90a0a2c7c36a40018066049460580ff17f2000422f84591822303428d843108ca17aa000c0ff17f22fdc00380ed004a00ac002821f1822000440280c901d205345fd8b171805000607e8bf7043e3044012802b000206c43e78bfa800302dc1888001040e301a05bc4b9016d00065fb84b900022ffc18d80b797ee001c07686a3043e304407f8bf9004a00ac0028087181a146c55c80c88003087c60880fd01fe2fe40928c0b17ee001c0768025005600c400287cf17f603240d880e516b6000425c84bf181e157c2a9851b181a021c05b421f97ee06fc0928c0b0982001c07680fd100a28b207fc0ff004a00ac00287fc81ff2fdc07f8bff0446300c07f8bff024a302c5fb8025005600141188c07043e0c5c06480e916b6183c5fd421f980607d410f423181fe2ffc5fb80250056001406480e501d22d6c5848bfa845b157c2a940ff829604946058025005600c400280fd046e0c4417480ff092a124410f845f01922ae4608421f97ee020c0db80ed000e1a8a092cbf7043e04945ff82238636301c1888207800a0dfa092c207043d00065fb800701da04945168e2900021c0a10fc2231c521ac41ff8b5b043e300c0fa83f31e223022111cbf7000a088c0d88bfb01d208ae1fe85c91825088e5fb80ed1da1087e0158005107d081e01886f683ef1c6477341dd81d22fea093c25302473d4c60940fd804a00ac00280cb0191038e1fe8c12800f001c3cb8c14800f038c05d80b100660074012802b006200145268a4b0192300415682b71806301c4058b5b047216842d885b50b76081c6098c0b17fa24dc7338c05062229ec093826701fa2fdc00386fd17f1038e15a8bfe80cb118422e8c0b181a023441f400d84962c8a005cabd07c100160028b5b01c22fec0328c0f001a1b6c5fb843f00162ffc3eb81dd03ed0196002840f16b500363b0800d182600145ad800b17fe103c1ff8409181e302c60485a7166212fc5fb400d902200160028c13001a301c0e281c9039a2fec5fb86cf1822034c20383fd1812302c0208707161d009e1fe8c0a801b00345fb4011881a303a006c00b17fe0c6c0d6800d024604a45fc81cb0f923042006c00b17fe001460986d91d0600341258314801b002c5ff831b0b3e3002002c00b17fe)) (q (ReplayFast.packedGroup 6 0x33440f487d30651023e6f08ddd0376141c22d85410f263ae41948cc2800313a400b82c9097200046f081bb1986132c19483850db6377431b850708b61502000c4e90d22005c30285691aba0b2425c8369000203440478a650b2202f40aa82b11492116c3f98dce82ab32fc6698507066102f604784e914ca005c164836909960e143f98dcc811f034415881b9058213a434880170ad20b2425c812f0272132c70f808f02aa02f40d2838588ca38c20d2cb3919a22fb45858d8682ab334c5f887111b19023e06882b103720b0415081ef177628d404780bd191e367c076c17d02a902f6041850708b615bc52480611709023e66887631491000615884b918aa023c0978139000230645b4832901aa38a452486b108b6069462980bd1881023e53285910fe6313200bc2b509d215342b1808f002e03b42158c4d06ca0df41c28c4e885713a42b1801706da10ac0a440ed81060b2425c836d06d230c4619829d1bea348c68c8d131a4207a40268397028a1da40768ca100c61d441944017811e158c04182b509d20b241b68369002e01842a9858b186231cc619829d05321da46fa8d231a32344c68d80ed1a4207a401f8a2f02b5162e274854d011e005c25c836504fe167460c83290da61b647148eed1d061ac42cf8c490526311c61b81e90b15167e1b2815b070e30dc627893706f6311c62083110496167a2cec563002e01bc274814306da11940a945939d720ca22a9c06f0202050a00bc08f0ac613a425c80170b3a154c71483290b251676274808f09721bd475c832906da2e142158c188aa713a42b1808f002e154c2c9cca1035e05e40eb80d718320a6465d45538e2a040404785630a9a13a41b681430aa610ac1b2827f188e162e36f837d189d154e0db81010296154c618837903ae035c6248293188e07a461b45538202050c1b6842b88ca1f1a00bc2c90972154c1948eb91c521bd400b842b02662da414e8bc503d22ea2215c001053a31f40f48c76802f10ac2a981b701e6018c0418017026631cc2c580d703ad005e1b68b6918660a746fa8bed1752005c5f1458b8106052c1b6837918660a746fa8c8d18ee005c643442b885604cc000829918fd10ae5b48299179d023e2b1854d056a13a425c836d04fe10ac047817b035e027c37986f5008600ec75c83290aa731740998b84811f158c27484b9011e2d642a985630822050a2a9c13319422e741948e290d620f92047c4b909d232841948e290d62023c09983e51739023e047814b06f2236a215c36d06d205140a4806900a2039408f802b01910ad61b484e909a60ad42b1840902920fcc242842b07c60d2a269c485134106060c086e90dce1cbc71f860b05ed0b2626982c909cf11c451544d38592283a266c8f912991316067809c89230dc466d446386e222d2164c2c90cca12342a484e70999117619c8a5c887f0fdc215c665099d05b60b684c2884f043408c8036813f06bc04f442381d2291a095c6690255106e0d78b4e8073010401c4415867e2f42201c0850845100606a8d2e82ab06e40aa43e988b22bc215fc4f9057d0f9e33f86a487cb03343d043e389ca36b21dec4bb18b50eb62708944875717e43cf43a38102307a1c6c53115850d5e5738786869f14d45a4416585e20592088c53902210d0e297863a866b369c10b43318c022542056c51b01590cae02d8e4a813f033c04f4329836e345a193c2831a39088e11182aa8647199464e431b8c060eaa18bcaa90c8221aa18ac65f1a6d0c4e11c8e610af2150a183c0c30aad0bd61b6874c857f04641e78438857b0f0421442bb89ea22e215ac4f505690ae62b685aa856b121470989a08503195c4d2427d82060602133ca0102a2236a08bc3431926045c72642638796258a12fc6230801097629b842884b320d458942518bba17fc2a14235860e190c1cd423187b6133a115c34714b9088e10b8603054d049e0b8834a824b049c09242218362075a10fc64d05d20b9c1e88ae282e70f2c6cb416d82da05cc0e584b6840f117c25d83e103ef37ec26c41f584be162403b8adf077900e601c878a820f03c408341e7818618c423b41dd876a162a0b7c0f502dd054e02a888e829b015405141418cb20b8c58d8650825713b40a941278d4e094431c41258d4e18e412782431755048e10180c705f903fe018801d043103f62fe83650551038e33f898681c3178464483e8818f2a0c2c740c18d2237aa05ec08d0e9502ee2258434816f023452140b58cd60cc2056c1cb0aa501b6320864f0661019632a8adc804f0a2411082f4804b196434940198c7e190446a401181e61cea006c63f0c86001c20a8e2c801307342ab40078bfa148a002c0f518c9000e06b80ac800300040088c03055a3002000c00d000603a400040038022300c05d8b5b0496000c5ff4001800202ec0038c0d17f600946058bf716b600145ff801900123052003cbf70176117422d8006800b009c40e80bb16b600446018027001a032c0028d010d563c5c6008387016e301a001c0111806000405d8b5b00061ffa013c311004e2ffc5fb800d01762d6c07480eb17f6183c6014027801a02ec5ad80e901d601945fd402597ee003405d846108be03a4003cc15000e3042001c1ef01762d6c11c80111806099460986e50b620a046054001801a030405f80bb16b600045268a4b016a) (ReplayFast.packedGroup 6 0x9161228ca8882b31c4279864116590fb66f38d7b0b4e376a0d3c1a705e605d21f4c36d05450abe1578cc4870b0e1444e439f86da181c52a4391815e3b721c5ce8b06510e162388878849309245d143838c0600921bec4c119ad0d4e12b8bb885ff0abc66142b5890e0e42152c3cb1c4d08e62f0823789ee14920a7c5cd1c01045e29c8468816b18fc32084f711a9014e04587c0801f1044029400b8d92003c005407d8102021c61240698a2e2c52029c1ef047208dc20481ef00a601a415a810b02260c141a9814f054a180c03e80c5006e399c1f681170c56119c17f407d80fa02d43a542ff8f8e0a9a05ac237026607bc20482b505fe1c04733837d01690d4e20485d1054b0d4c11b8133054a28aa1bcc2c5127d0d4e09a823783de08dc11c4331810a02040438c44862314c42344237846e07bc2048411056a0d24188832588e2283a188c1ef0812104415a8237069228aa184cdab097e36a217bc4bf097a36ca11bc237153e176451542af855e130425e8dd4855f375c25f8de0846f10240f78053056a0abc16e823685b7127410342c9884e10e2160c6810ca20ade24a8493006d0ad6029821b0ae6333a157c2af06121a3c2ea41178cd607bc59585bf029e086c2be8369022d0abe0f7814f04360ab61b48308854b165c4a78b20816b02d4730429d868e199c54c427d8bfa160c2934279897a0ca20adc56d0406056a0b2c16511ce0804101892484e312fc61a4267810a0ab4773422b8ef601046fb41d387d2293c61a40918c0e177c0488b4b07a10706220899b0a2612c20dfc4bb097a33020adc5cd0b1d05161a08aee802f13e44c940018002005c50740bd89aa051200bc2c900020db4348836502b6069400b827f017a27cc4cc890b118627241a08b570e561cdc20a822b12f102f634881a5134602f445e88c708fa0b6411588b30cbe229c20a87390e5a1f14221856b0ada07e44628251119102f60a880bd139a08ac4b78c2b0e8223f43658414817b054425c847d0206117405e8b5703a61cac3998e3f0cf61a6441d850b116e128c22d843d008e13142a2878f0d6d069619184ef090a10fc42c4181892229ac20a415b902a000450741558fc23914248406b890a14ec27283e3084e0e7c214401780020da44ab400186da0da40008017020229f44b0889913b1005e00b806b06e20b6c00082c906da0da44b0833b05ee1cac780826719b501ae1b280011365005e035898b000301ac00084d505920db41b483650d2205544b58a8b067225f445a894b02a2005c79c815b0e6612842b44017820229f400b415b8a7e252c16c88b512fa054454583391e7206043958f0107160d4a0aac00109aa0b241b6836902b60dc40aa88b112a6239c0a88cdb0e821b2c20a895b065e257a0aac2db15160ce40aa88a91222054461587410e5e0bdc5ab810114fa24020aac37115160ce40d2832f0cf2055439c841511a627ec50981511c0905561b8872d02aa381c22141a591b20dc416d8a8b06722d640aa8739082a27fc0a88c2b1e061d04101872f05ee2d5c0808a7d13a2174c4e9415585b61cb439f82f719b604040a88a7d02a9056e5ac83650bc626c20aac9cb0206254a048c091096904a60198021023d03061cf83e2817b05445ab8e3704f9024646882110965023e5a5886680d708ac27340458b261bd200bc94b116a040c4b8400186ca0b241b680171d4213a41b4868b0d120ad4000808f008a299468187f309d202440a4814506fa014448c82e9023d0116047836505920db400b8ea105320e8c00084e919f603ac149827f00d60c440228e9b017901162748c9b184e339402281e90972338c1be81b10de6033c683812906f20adc36981330f723bb47788b9916a609e4138874b08320234686406b86ca0b241b680171d420004274808f0532309c1498ce5008a03ac13f837b1a0e02f467181b30de6033c1bc813316a601ac69f40bd800213a41b282c906da005c750808f19f6341c15b82990746309c25c82a5025e04e46878c691936132c0e08b991bda018c1c280cd1d7202f46864091854a28ec2658e1f0b222a3407383ff0036047c0a3408f80020d94164836d002e3a842748cff011e0e0c1be8d06811f0d94164836d002e3a842748001011e33fc681809105620abc683832519e102461b282c906da005c75084e90002023c64d83110d2209fc0608b99027204cc2b48ce3156e31a40488d070f12309a060c36505920db400b8ea109d200040478c9b062233fc06a80c11a0e0c94678860f0496338c74682a5037e343a060c36505920db400b8ea109d200040478c9b00c60c4425c81bd156e04a41528eb91a1e132c1c28d0d19f6116c236408f89d20d94164836d002e3a840008cff09720dec68382b1011e340c55b82a5025e04e468784cb038231a464d8b99070a2c9c03180d51a1a3ae404380bd88b63b9a047c33914ca0da41b282c906da3a843f98d02802f13a40604001800213a434880171aba0b2425c84cb070a023c23882d2811f36e46db808f197500062748691002e18141b2837d0001023e0dd815a800313a434880170ad20b2425c836d06d209fc0008c33053a023c0dc80bd034a05546cf815b196906966a38ca702b7141c22d8b070651055625c81e90dbe1c4c7868eb902b60ca45c28cd30272141c5328591066232fa05ecd9b1a86)))) (q (q (q (ReplayFast.packedGroup 6 0x101420483f31666017c35f84250bca02343208e6702ce00c4106820b185e0324052862b02be1d9c07681c3028503b661184cb122a185c125854b0bf612ec26080ed170a099465d416787e62c7420286bf011a15040b384d30996073c5a8866f025e38620b3c16709a5152e55285cf1b462fcc6c886f91b79092e2a5824b17d209345da424b84ca092c6c2454b9b6a2f341298d58848b09146d845479b0212f465740fb8ca2388c07d8540875f10cc40783ae884b109404684d2884b0eac35f851b166615d433f8069011a19540e3854b0a9e10242028547084a18643088b210c2638e4321836106e2245430bcaa70c2e09941298d568c2f2f2c1268bb28c2719bc711854101ee050a308c655043e19442bdc667141d151e2ba85ff0c56149a299c9630aee15d4219444980ce021c22c8ee6888f36ac6ba824b17b9090e1218742861f0d24187430988e2178c507415b967e15620a2c15b02890c062e6856d0b590a7e02b82f315b60a7c2ad42f78af6149a133c0d104cd004e1df8ea90982117c0098b0e85a7111c224424585ee32f425d8cb88483091416983010482151c25f8b7686032e9c25f8b7485a70c0412b824b15b1091629984bf194a09145bd42af861232da0dfc1bf055d030e06182d2852f0a5c1674605968e2afa299c5471a65139e6b2845f1ad512360628a790c090f1e21483c7084d11be3038579041611ba236c64b0fb211b206dc0db0a65096e1f183eb084d01ae298806a84ab15d420e424984aa092427342558492283a036c06d123d093e49185cd1449005e00b816c84930ce43338a8e8487090c12782491741090e12a824304b62eba217c1cb0aad0fbe04482a680db0fbc0958b3b091a2cbc03641638a5e058c217460f8656183601a88528c17101c20684288be7310c2d48c508b1737642d48d7889d3119c2c542a989d20aa22ecc5051c610ae62e682b88b3f0cf42cf42398bb217ca05ac0b50471147e340867f1c5e01243418b4c861b0314186442f8a3e10ba304cb3f0aad15ae0998468812b08f404a451f8116023428f44e980aa0a8a164c48509ca0b221ebc3d7078e13a20b6c56b12d2263c1d0816c8c0b1214272866d05bd18060e580c8821f0dac32685770af2043a2fcc7b5087d17d61928a2a85f319fc17c458f8bbe279a20fc991083e267208bc089017e045a2a3c301176a09045e6450b937627dc20f8a148357077c0d543539c461eea170c0570b1d08ee11d8b2105c10b8e28582e281ff03fc1a940fd8a8e015407e45f38c3215ec50f45e786b20dfc2eac359039238b22e4ca611195170e2d285a31ae10ec6320863f07610dc64d1837112fd0a8e70a82a28b7716ec48d40ed9b7634446d08de3192203b462b45bf83c201247568e690d5d16f62de85a50b4e372a2decd650b4635ba20ec6230a4d0d4e293841d011a089a142c28515aa2ea41258d34850b356c1a98d2a84c3349c61f82851a99093e130825b049e349222ec64b0c8211722ddc8fb083e243a2dcc47b13e116de6e58d6f0b4e3742274c50b09d21bb22dac089017e0b4c15345b381120aa22d8c4e5090a09722d5c6030e490ea61bd804886eb14ac13a416f822a0d944df816f084d0bae1ba89270752357a0b7c2eb1c5a18840b7436786ce01622cfc2030ef115363fd854c8b3b1a0429483828b2f092c6d243c5819a165a007c411001d0c9e0668326816b178405a41f58aee0f1203ec08300f900fe01f81f48b2f011c3d5459383761e421a2c5d3068900361b2800c8a27035c38f435d86ba144a2a3c5fd0ed90d5e2a38356843f177c10f45178fca145a284c9bd0a1105b6219816c8b23046c53e41cd839a0e022c7c29513bd162e2328a0a81c71a0c071457f89c2250a15ec46d09f212c427c82bd084d003e1ff800f0b850c360b4838885c70f444b1411d86d61edc187811d05c5043e087830c8afb0734265445d94ee11722b7c4f9131d14ce29982a281b7036c153456b82da25a229dc4270a7501961b68064878b0f14713455385ba046c5b7408f8c0e023a299c6af054d0e2615b838881f325a456b852b01f231b40a444df806a008410c416d890e14ac0b680f50985134e23a80c8887f1a3c31943d586ee032213bc34f04ed0ea629b848908da109c1ea8468870b155c0e584c2869f3674258415182a23ce218dc4df09a50aee299843e81c70c6c32b853901c5069e3c2850e81c70d9c071415182a20ea208bc2d30541016629c834f0576045427a81df022e15a402c84510882069a0adca8302b5053e1008a6f058a1e94350814e80a70e1402942c1870a0b0215bc385056d0b261c282c880d70e14035432b870a0caa213c385084d02461c28090811f0e140474423870a108a10fc385043d02de1c280b68a9b0e142bf4141870a05022a2c385115515061c28b368a2f0e147104513870a3872285c38511a114261c289c689ef0e143e644ef870a2912171c38505c513a61c28a9c89a30e144b64277870a09da088c38502210f461c283d081cf0e1407344c5870a1bc20edc38503b512861c28780892b0e143b94493870a1342245c3851c1903261c280c8806f0e1401b446d870a122a22ec3851c0510fe3048024885f0e1415b842f006d0be63288227870a089a087c385023a043a0b0c2d705f1038e07181608523025c148442b9c7e142220cc5cd0f39) (ReplayFast.packedGroup 6 0x140468ae915d6244c089810912aa01b43aa80f319d202b40c6818f00160cda036c1e503f60b8c10d8d2680c730fc0bb83ff17620f9401c86b11ad617bc559809f19d1016e031800f800a00ec007844b0299003e0888d63187e016c5d8813508220ffc6b68d65025a3454067800f1a4e1624036858f1c32280a036cd270b120e5461f8047007611dc21d83bb0ea61aec130809c801f016c5d8803b07fe359409a8d69195612fc2088d6d00a20014046811115d22bac007847700da38644f7406d8eea2bec713806d123e105c22e854c801f016c5d8813508223864489805b17620ffc6b281351ad232ac25f84111ada03e46aa862b00f2003c2de84cb13c103e602d8bb1195604b468a8c3f019e0ffc09a8d6900f2002e0d88d65097e139c161800a80f3016c5d8812d1a2a04d42088e1907fe03e46b68051187e00140888aeb00f20eac58e8385144a072c2e68ce902f6233203cc467011a10d42198511006a00cc094838305c6137a02dcc3f010204446b1803b00c20f9406686ab1e1a3aa402d840d07fa35a46b283bd072a35ac03c810b01fe11dc31886271aaa35bc15984611dce1dec0d68af282170334037803b1a4e090c318847708761dac1008ae080f3016c61f83e50d663b1c01d810b1a4e049403c8476824b18c43138d551ade0acc37f410b807603fc23b85e3122503fe00280f915d22bac21d876b04fe096418282d280b730fc0888d6300b604940e28111000a03e401d80ff08ce14cc08589dc824b03d467483e50d560efc6558329097200cc6b68ea900de00140888d630b8a04940ac84670c5618bc2198d6f05ee1f6c00a8d6482b303e401d80ff88ee10ec3b5827f0216096202dcd6d187e0f943558ea900de03e401d81590b8a0494589805b08ee10ec3b5827f05a1016e02d8005011a04446b184670a6618ac3178d6f0fb635941d38857092603fa0accc3f000a04446b180f9038a016c589830502b2161c0e9876b04fe137c10c8d4d03e60a0c6aa820708ce2b9c3158264840f00ec5748aeb05a611da0e9c3b511f905660ac8d6c838b35b461f8d270b12056203cc43b04c21daa031c05508aa06845748aeb08a500166b381111ac600ec6558063081a0ff42088d691aca2ec425f804105fe03ac61a8c3f0eba1d840a68e290d6a10ec1948dff03a633a468a850503860012031ccab1ace018c1968d6880c704446b1813507f62ec46b2845900c603ac61a822b187e1d742e281251c520714777406387f6359422c8135176235b403180870222358c25c84c11ad601e40bb820703ab008c031803b01a606c478886ab00ea1b0c0ea8d6101920dcc0e58a3719d101e61fd8d6508b204446b18135176201046b68397010e00ec19586ab1d521ae466e85a10b7a07546b081311a2a144c6aa87c30c56179403c8476865b32ac26a832d097212f425f8d6b1aca0ffc4bd8148865b359c19683ff1aca30d41c5c75d0be21372196c4d51956359c0888d6300762ec402082ff06561aac1df832919d21ecc0a4432b976201dc1f285c5024a3bbc61f42ff8222358c0208177078a30fc0ca818b1a2a33a41c58dfe822303e402e840508120fcc2038d691762359465584bf0222359c0758c35187e1d746fa8e29038b062c15b4111976235946b48cab097e04446b6803b07420f6423b805f070a07140a44271825a2ec2103c1311a2904462288445187e03ac6b340f981f2358c0888d67072e0bfc24b803b09f235a408a814d187e011c21e83b90e9e185475486b507ca2ec41ff8d6504e232aa0e3c3ff1761044661082ff007611dc07c849709aa263c2188b151c6200d40198021072610a46b28111038e12fc65541c7834230fc6b28d63038e10443138bb11ade0f9423086ab1d521dea0e3c1a1187e359426a808d082604b468a82071ad617a461c8ce91ac20cb4655817b08c61b8207cc4ab095210242038d6d0656383c1c281c702be2b5c0b480f8838f071c0a44385804600ec064432b880e35b42048bb105fe00ec1f98d65095635a425684a900ba125c6b3832b1ad611dc1cc84b9070a15421cccae915d630d40758761187e1ad41798401066f1e646aa432b8732081a17fc4f907920974320839b141d0ade1948ce884cf2ec465584bf01d737e41f240e9825a345206fc02f0c1d032e0798caa8077032c06f80e5187e2ec401d8edd01d60394074814881d703a468a82b707f6359435583bf01ca2ec403080e91a2a037c61f80eb1aaa099c22c84e71ace157c17f84b919560ca42f58ce885ff07541c38d6084cf3c341338d4c858335ac009c01319550ade0d88caa821f043c128428588fa040c3d142658a4e10ca120c241050906fe0df82fe8497146c218421f8c060fa2108c0850f290836282855083e308a419d886f058a2ab20e7c4bb098233520b3c5df00bd058e108851681f709243f940f7917e24c404b89b481db13441b0405f88e217fc1d783ab0d7e03b42bd83ab1666017c32a808d0aea087c33f8651058207bc19b40ed8bfe0ebc1d5840501da38e459984250d7e11d40b18575182e102402f83a10cfe023432a80f7056e0b040a080fb0a4217fc5998691185e18ac15381f081ef0eac59980f7041a0d2c0a340f7874215d433f808d0caa03dc245832b0ece14740ec80c882c7017c52b86af0416058a076c4750bfe0ebc2ba8c170756)) (q (ReplayFast.packedGroup 6 0x35ac01c8ce900b630fc6b4809d013e359405081770089028625d800518f637d46b1849d03ee0ef204cc05b187e112c0028c7b007233a4078805b187e35a401d80991ac6028405380a501b205dc0108bb10e8e041c21886cd015e14143ad40a1800a31ec01c8ce900b630fc01d80a10042013c2188bb10a0a106c05b8d14814302646b1800518f600e467480f100b630fc6b4803b014605dc3a386cd00ea017468a819d014210d42828157036e32aa050c36d15d226da04cc05b187e00ec5748a570a2a2504410836d136d00e602d8c3f00762ba4575844b014235ac01c81770f8e028c3e88bb1013a008406a80d30866355468a85fd053215943d94039815a14745758ae90076016c61f80a11ad6112c04c815f03861f1c6fa8d15176200e46b140ad95d62ba401d805b187e02846b5844b1ad2001463d844f1c6210c46b18d6507260b6a050c44b0a36072c12580bb186600840c880a50bfa156c2aa405b80b6345402ec05d1ad1016e6b4808d000a31ec0568bb1019a0f940508ce902fa041c02d806d1ac502860568bb11ad20f9435885f1014235ac0028c7b0a36383c0908d63097228c2056c3ff1ad210246b18cab1aca001463d849d097e02b43bd80b909b62c9a056c49d03ed02865d880cd0139027e6b4800518f6112c3718e3112d20fcc1fe83ff1ac635b41d58bb1093a03546aa82e11a4e091c2c488fe813b35a40028c7b176200f476e86ab077e026e6318caa80b7001463d817d01e21aac35680751de2055c0028c7b02fa06e46b080e700b5003e225809b187e1aec35e8eb90bde027c67483ff000a31ec00781cb0a3608b425c8b611955003e6b2800518f635ac0da800f164e32aa031c063081e2ec2031c09d1aca001463d80d301421aac3588ea90bde018c0bb817f187e30cc28d82c080c700ec2028d63015a11dc2068d6d0fb635bc3158d550a8a0e1c03140ad8abe075c0da8d6a8143034c00288f118f502760028c7b081e2ec401e80d30e46103c5d880d3000a31ec67481af02f2075a04dc00518f610ec2258519187d026601d8544800706bc041806708c2000a036c5051c1d01760e88005017901160028c7b01e2117c25d85930a0a383c6b18041877a2a1c3a3400f898232aa005c6431511001665580451aca01746b1800f1ad2002c002803b00da03d4674809b176201041fe832b0d561ac41df85ef04f235ac2328563029a345404f8c3e80db01b404c409b808a0ffc6b2406d800a01b42b18d6a80db026c674800f1ad212f413c86db1c52186c35884d9092e09c4005800500762bac1f28c3f014201b40a6409b813200ec0294099801e01146b283ff029101e60208dfe80db0aec3b44045808a11940024045995601146b3845900d9011601d800b029a30fc1ed800f1ad2001465584bf00da139c2b18d15008a370c6744045808a027a036c00f1ad201746b184bf07161dea031c1c91ac101760078d6900160fcc6b28df5187e01746b3840904cd0176007840917620e84222880f011a002c6fa8c3f07e6359402e8d6907ca1aac35883bf0be2018c24b83d9080e2ccc03680f5195633a425f832880db122c08f4063801e35a46708caa809b37d461f400f89fe0012005c00f1ac6002c61f81951a2a062c67481af02ee01345d8804100ab034c39181d6809b0ffc0028d6508ca003c6b18395026a35a4033800b187e065468a818b19d206bc041819f00aa05dc002803b15d22bac052806304f60a542ad8d271a9a35ac02681e9077a1d6406585ae80c709fc5748aeb1aaa035c0eb86f51dc61b141de8d6b053e349c02684111a9a35b46bf81e90e91003e0058c3f032a34540c58ce9035e05dc00283f3001e011e2048bb0801f034c0eb86f50bde3c340078d291a4d003e2288ae915d61c3c14f8d551a9a139c201400b801e33a40238d1500162ec404580cd02ee0f9435686b11de217bc0eb878b036635ac6b0849500b735341938d54801f011c68a800b1762003c04f404783be0012005c00b002310246b1400b8016033406780e91761002e002800b1ad232ac09a81771762159c68a8221001f1bd478683e4801732ac26a800b097e12f46b28d6b000a0ffc2b18148801700140238177001e1d7435e800b0136359421d843d1ace38c4282805b19d206dc008405b82ee2acc0c38d6b1a2a00e40e3400f82ee38a42f78329044233a40c38d1480170e5402383bd07c235ac05c85631a2a1bcc13f87b500d900165748aeb0222358c002800f02ee002c21d844b187e011c0288bb1026a0ffc6b48d65195612fc02d809b0d763ae41948ce9031a0b4a02dc00f02ee002c21d8005089630fc0888d63008e01445d883ff1aca04d46b48cab097e02cc067877b1a2a1d740c38e29056d01461f280cd0f4d002e0078177007611dc02d8c3f001610443188bb11aaa014436e400b801e002c68a8199032e04c4096803b08ee38645758ae90f321714489400b9ada001401d847700b630fc00781770222358c0318d65072a002c6b4813517620f9436e86ab1d5227b46b7862b00db3554028c2831a99002e0888d63000a003c01d847700b6018c6b2839500ce30fc0678047010205dc26a84131c3232ac25f81b10016132c2f58ce901e60ca437087550da63bc404c82731a99002e65581b11aca12fc02881111ac60e54033805b187e033c0238081001e) (ReplayFast.packedGroup 6 0x13ac2d582c907d6012411e84c501f60d2c10d857d01fa18c40074049802e15fc00087af03421c32023c03500d500ae01580170f5e1a3424282bf1c8e1dfc00082a3002e15fc0868485190a012400d86570696199410980de802f1dfc1e080170bfa011c298852b095a027405e84311c4a13842428a7f02860fe457d825e817b121427084c9013a011c29580170bfa1dfc70f8b3b1c62097a04ec0470a5614c400b809d018a115c2aa863f0fe9027602384ad09c2385c3bf8017008e14ac72384e10d7e17f4000876501b613bc70f406b8bfa160c0654047819a005e2428e470efe005c15f800105461a3430181a5145500ae2cc8a2a802f01ac1e08485057e0004284800100360124035802b07820f3424282bf09c2195c00b8e2314fe16140a0821a802f391c2708017008e04345a881c11d422cec0e183f90285011e33486650efe391c270801703c2000400d804900d600ac1e083cd0766121415f80370412289455a80fb069625846e085bb0a160514023402b87820f342708485005a00ac0628a79137a29fc04e84850cae0d4c16f859105dd027633288a280e713441af406b89c20fcc2be801b06fd0126270877f0036000424286850d0e0a6c3d7834f0782391c29d82a30cfe1a040f080490d0602740f7838100e60fe42be401b91ee0f8c05f80bd00d6006c33684850cae04ac1f5851f06a502fe1f183f30efe13947238001090a250c21481190d1a0a8a05ec06b017a1bb42bc84850cda0eb41e684e10c8e0dd416f80c504b502f6343827480d702f4035831b05ce0eb4246825a817b391c03582e905ba19243368001090a195c27285b10afe10a406f868d055101ae17382dd0c92000405e806b017e04dc5928280817b0f3c17382e9091a030401b401b817a0b9c174801b019e023401b83a707c5033e2fe80bd0c9a148a00dc11900360f3c2bf40cb8862148a00dc0bd05ce0ba400085fd003616cc01b80c10afd006e05e864d0196033c70d801a819f15fc05e82e705d2032c33f83d7043503360008657136d02f6066867f0dda15d42c185fd0cda000424286570afe02f41e78b8b0b660be2066c66d019619fc376810d0b0215d42c185fd0cfe0004242865701be16cc21340cb8002154a05ec66d09da0fcc63a40bb8aee123a05ccdef1b02094c5f340b7820a176c36b40b38b2a085a058c65f0c8a17042d68479046102be19e8160814708a405140ad86da1a3445740a785ae21f2052c56d0b3e080c2e68a84814708ec00240a18a6a019201cc5ff0072174204cc6190131027e1248948813b1a042df409b8cfa1404208814880eb177c03a89a312ae282431f866304a20dc40fc8a0712fe3cbc3958737062a245204cc5f70bae01de3da863280eb01d412488ed0676238a03ac249067e0d044a3406386f2248202ec5e306922a8202dc3491531015e131863f093d01562f98c5880a315d460b404f86062c4a026c84f0a85012e29884f0808f107c4d64045897a37ca020c59717a900461a58010807f059448b893b03fe256201ec33907e203ea008c011000900ee124898a803700b400d808d000e087201cc3f5068900460088a24802705c41928012801f289455a800e802705c4515401198de16da007cd931b8900160098041008e35a40028c7b008a2ec401e8013002234540078d6715d22bac1cb849d07fa35b401f8d2700721ab41f28077065630fc2e2819b00ae0e9417081a308a900e60028c7b008e35a424e80451762003c6b38397002600f41fe8d6d007e349c0088d15007617b473f83b9087610f461f86af02ee062401c8746808f0fec009404587fe004e6b280111a2a32ac0098045097e04ec6b440459956003c6b38d65186a001463d80ef00761d747148b0f065237b46b58ce91ac2022c2504013995635940078d67000a31ec5d8803d008a004c61a40459956359425c84c1097e35ac6b480110ac23452009c75d0ec238a435a8391164d004600881b5001e359c0028c7b008a358c025801300ba103c1fd8bb11aca034c76e8f0d0891004e008804d00262ec41ff840f1aca12ec6b440138162001463d80451ac6012c00880471dba1aac02780131ac9013e0028c7b07f6026c6b4404d816201345d8800518f601146b1804b001e359c008845b1dba1aac3588ea90be21dec6b283fb146235a2026c00f1ace01146b183970022001463d83ff081e359416d8d68808f38a435880b1000a31ec0228d6300963b72022c045002206d40028c7b008e00f402a4045800a31ec0bb817f009901061f98d628023004402e403981e233a2008cd6b07f635940078d67000a31ec2028011097230d40278caa8023003c6b383fb1aca1164043800518f600ec6b1840f081a2ec46b680230192072c6748cab02f20752007c01107f6011461f80411a2a001463d817f0072358c025801100c610ec0078051176101162258044809f38ac5b040458082345400883fb00c5010600883fb1aca00e46b1800518f600ec05b84f71ad6139c6748cab098203c458782330db500e62028011808a004401c83f91ac500e6020817700220e9c01c8ce9013235ac0dd800518f603c402d8c3f1ad21d1c366807502ae141422584308083016c61f8045009e00ec588401180b630fc022804f00762c4404c8d6b1ad23594022800518f600e467480f102ee010400840458132))) (q (q (ReplayFast.packedGroup 6 0xdec00387c705e60bd463c83570326006c2a8837100ee06fc4f580110b9a27a201cc411081e386409c852501ca04cc31e83ff08ce13ac238808106f6180c315803901121f1c14c82e109a60bd463c80ad0aa2076201cc32f047a0dec1b88039007a00e4300817514c200cc46340818822253a03fc603044501f6150821f0f8d01de6858de50a0e377a03ac487003500be017811680e312dc00d405f95ae006a005c00b11bd01760058b0280b3002c21b405780162d12028c00b01510076232801c809b0dec01dc3710071007627483171419006639e864f1c8e0d9c02c815b0dd5004e2b681228017194c3d88a2a800f17744a785dd02e2007402b8007001611c42ff800900be1dc43128076801717744a785dd0bfe05c400e823d0026001c74f837f167a11c402b850310fe127c028805f12ea0d24321863f0ee2397441a804d096a189436b83d1081200e400c85fb0fe22b34635803b0016013e25d837c803325d472e8dbf01da0d6434880188017168c02a800b039e03aa01dca39122a0b1c05c4039837e27ac019c07d07d9004e02e85dd0bfe18cc4a7801d0026189200cc9750a4a20d43208af68027177400385ff0c66253c00e801307a61dc459983ab1c1e10b441a84090686017c21185030a4a38640a18019009d004e2ee894f0026007601c832e802717744a7837b0bfe18cc23381670ee21892008c37b073a06fc4844007810211c430380070022150c107801280230204303801108420da4107810f007637d454d4011810218fc1f88471000e0d1c03a40078102195405480070c7e15d41f883490021001e04086070a8632cc10780111c3601fc226800680271a5403a401180220d940408b4b08e2004c1838551007a024400e803309420d7201ec0c50aad004600880138102004a008c081002232cc1e18607009a0d9401e8783012213444d4403d8102004460b82630c0e01340148b4b08e200f4041837f061a01c450740838022305c1318607010201340148b4b03d6024404180710649020e0b58388807b020465983c30c0e058c2a140118c9a2f2432685730c7e1a0c32a83330ae60d943268625137e18fc04086070c660b2c18983d5007a2824008405386ca014c0f1860506ee0d6a040c471126501fe2ba82ed011d01f62e1858a80e30d94341874d08e214f2034c2d513ad016e0138e4280a30b8406e8a57096500060008ca2808f0004400403b841e12ca015c46d078e12c2013c33f0076092419c85030f5a2622010c4fb00b6046c320864309621a444ed401b93ea11c44ff401790d210ca005cbbd17d216a45fa4001800220343fb8081010a0b14005802b0519002e43d88a1001607fc038400b858a005c00580210106020404282890e3a1c84397867b0056074401388b70682006c17e88271046040455180468057002c390867b010602040c1402790360b1404080850512005c45083490056009c38d8f01010a0d4444f88490a5a0d8c051888a80570cfc013c82708e220b200bc0170056009c40b81ff1241009e45086950056005c013820503fe1faa015c0171142227c4cf802b15fe1fa2015c2011105005e450801715fe21d200bc8a10102021400b899f0eee2b2c44585cb110615b4147858c802f005c02840278fc60204013888b0c6a204a013c001114202643bb895d0fc6204c162802a802f2284333800b15fe0a741a3839b09aa005a00dc33b05ae020404282c503fe009a005c0210fb9000600d88a10042020c043808110e21f7443d800110b620ec3c6869d116e061440d810106d20d2400589da800321ec01087dd003621c404180870102000443284830a1e069c3c681d10d3a061408080468093198c2e98674803721ec00d881b0b3a227a00dc87b003621241b282f11142008402480ab0949006e01087dd069a22843298021009201a4295887b09e62634080801b10360da415d89b702d9006e041801b02aa092441840699142020c040887b10b601a43a2867b116e060c038c81b03a201ae1a4809a80d32284041849115fe20c2028c8e1102d011e29884f5071a2d546fa8e0f0ad20e3c03e4021914221ec3298083010e021429a80210eae0144117806919f2062c3ab836d061e011a034c3e70eae194c10a843507ce194c3ab821510ae14d417a839f0106021437580690a3625042a48c9719ee02140418cf50cc213f4323888b0c3a33ec67e84bf13ae168c430884d10c6127424c81dc80a3194c1f38757042a0e8c1988051086a0cc2028c51b0dd500860438081010a08fc028846506d601ac29a81ab00fe260c56d802106920472035c11300a302ac23284fd0a6a021c040808514aa01442b4806b031a06440e5814308222d642ac851b188901ae27e83a3033e03640a1405180fe076a024c26f1219011e0558a54805702040428201107a24ac145401b923a0d5200bc0830102273c08188b705f61ba2007c683075100063bf8001090a005c3d7857f0ade3214346802b086a003c1f78047059211bc00d81a10669011e346800107d602ec306801b83420aaa007c00f002e0c6c1fe8323141d003e24282bf0efe391c70880170f5e1a3400d800100e213842bf856f005610d4642831b14fe132c26786430cca0ec42aa816f039a079c09380fb001d00ae2428017190a15bc2bf82bf1c8e13843bf801b0002011c015823900a2) (ReplayFast.packedGroup 6 0x2a60978004810b02a4002813d0109025e04b8004813f00140298097004e049c555409d800a01ac008840b0ad5015602a8019141901560028097131224fc02a8921004e011c0ff886f0e6223640d48291003a2702048c95f009a080c50d4055858a248201ac0a50549008619c800580420012018c053141900b61b2885480470154067401b802212c2002c0db005a006c04f804d01a208f40028023144500b6055809c803f00d400f802d09a200c4113809106b103760088087020a1cd42448428813302a404c4019803217d2024c0490be9001e00385f481b71eb42fa40b7816e17d206cc6750be9035e10985f481a32b442fa40cf85ea17d2066c4150be9032e63885f481932d642fa40c1893e17d205fc4a70be902f64ba85f4817738e42fa40b98a4a17d205ac6710be902b633385f48157198c2fa40a98bb617d2052c5e10be9028e33985f4813b0e6c2fa409b89e617d204cc3190be9025e1a385f481231a3c20e407f9dba28f426c402b8bea13ec00883650c0e0bac2da802b003e082c03f407d80fa17d2042c2e50be901fe1b282a280d713ec2fa404d809a2452029c5010be901362388920808f23844af403f8b3617d2013c5f50692006a012c2d905ae25aa00dc01b141a21fc2fa40218a0617d200dc01b06de14342fa803f0042198459084fd0f5a006c1ce87f1004e0014011c2291311006e2fa867d082217d4026887f007e00845448663164218fc31e8025003601ac013800500460a5c1678623052621042938072803717d454486410a02011c04d81470a1a1efc2b1801a804b17d402985f5009a21fc01f80211512198c59086430c7a140401380051b82008c14b82cf0a1a052401282ad0f7e157453a804680d717d4029c87f124101362fa803f06f60d8c54486430bcd00fe2fa84fd13c500862fa84fd046a0da40708ad1063a0dec3d6803f059e0e6c321830b009a0084490404d8bea04b4035403f859e0c741ce87ed098e009c10082c51a6100860138bd51a72095c6d240118bea02642928641002202443488021010a001c3338663047a021c02785310c8614e46fa847507e601fc3158097041a014c02640118bea02640108085000e085c02785390a6200fc29b87d1010e0834008809d082601ec0368d491a9630ec6a08bab1a8a12ec075409d8bea021404c84750a4a198c31f804f0a6e1a342ec809d059a18ca04ec7650c4902662fa85e30109004600885f4812f02142fa8091095a00440a1409188521a4434689a104ba10e455d81530122201c15340918bea023c0a98691065e024403f86310a4a199c48a8a07140a255c052897e812300842fa408f816a17d2041c08b0105023632785d5056a38b2038c07500e1020608180808113011c02840878bea199427184eb090a0c8c26783f706362832042c5311419020e046806680ef01dc2b4408188f6128a03dc5cb0bea01ec03ec663046d01c6027807080f701ec12783cd143901ee03e807b140e173448a407d80fa001c03d8a0480fb283403dc3cd08e2286c51185cd124101de282855880e7141421a401b8a42006a033c4c30035016e0b4801a80ab14bc00d404f8a56006a023c5290035010e340801a80332d0c00c40418cbe016a01ec02704d500ee01382688067009c46b4029804e09b2011c02700810046208803b0072103c0118171002202040038909126a27a40a78976804702040728171007600a411e8033004611c4021803d094201142d38cad097e35d2022cde3097e331a021c0470b4e073c66c84bf1bf9008e072808100760ffc0b88029047a00cc027862b08e2010c011807709420abc1268d70808737646f78ccd00120112019c467000e1024040803b07fe08f470c81330a4a013c238836f02e218ac00880d900e6015402185cd0b4e1fb40198047959e130425d8cb080870f741ef80670c8210e403d8dbb19aa363c6488c57056206f411280ef00860344023407b897e332c62f8c1b093a03da02ac6410872015403d8def050e322a03dc36f0b9a1fb40198077848a09342a38d8280ab37a46be824d1b5d013e23889148067190c2ab81cb06c100a60b8803b07fe00440408039081e1494321847100aa00cc11e890900522b342ab86091d3e10fa014c04f00ee00a451c40778b46073a027c04f147212f46f8403386f60e7411e803280ab004423380d908e200ec1ff808100e6001c11e8a050b9a01544658939012e26e2039c0e51c3204cc204817107fe0204003813902ea052c039837b00ee17343f6807b085e06fa03dc995030225ca03bc37b06e2331c6418dd91bc6374c68f849d0f7901ce045815d019100ee197813f0a5900e62388a06802310440b8840f08ce0042014c547097a16946f740118102104470c85250c860d240088365137e11c403d8609007200a41bf81c900e500a620885250c7e0ffc20480070c1a0ec40148077178500e61b2864306b10046208840f1c320204197823d07fe119c275847106f6001c1a480110c1a00e401d80778c5601f201cc3ff08121044207852500220ec470c8133027211c431e846709d602041bd85570aa2072c28882f50f8e0dc42e440118822103c70c8349027211c4099808107fe13ac1bd80070072004403f837106da01dc2ab81cb0b9101de0df89e480231044301840f00f6149431e8081065e0ffc23384eb08e2)) (q (ReplayFast.packedGroup 5 0x6a40318097127e0a4449e805711b1005602682291445004e0f8893e802307d406b803502e60f2c404864b0c7e01645554009812e2622002c0690007008403e8021000a004c04d80250196190c298834f0ad2000c013801908e211cc02a802f06ca0af459f81fc800b0094004806b000a006a004c02109f2004401280b908520024036863f002a005c3b28015004213e400880b9015a005c00180510c8618942f380210bf1005e27c80210172190c056801d000629440168054802b009427c801108520f0401080b9015a12c41a7801d0012000c04580f5006e005452884771a121aa46df401589f200440128429096203d401080b9001201b431f8643000601440718d090eca18942fc85d4801300940108003010e013c041800900be01c402d801509f2007420983c1017209dc00b80ad09a611dc354801e8013009402780830042000c043802b00ce005400484f908260d3c1e080ec8057000c043805b0aad0096010864100d602e2010c09d0146004405a8003018201541b28021011a182a010c115125e00840a1401980061a0c003805500ca00aa001c0970005004e03580a900220084234400380060dc404d808f007e1fb43f880190172033432081010c8e0ecc03d8027099a004c1ce40198006023c3f680870bf600fc3f8865d06e214c400c8471013602dc2e584070c161044234839d08f201d403b80c3047a09040fc80db138a0094266401980060dc404d8531004202a42344003807e0dec022807f010e0c244f2847309f2004420384690c1601d420883fd003a125c054804b003201dc220814d047a030c311808509ae01e43638c99193e330465b8003199102165348447114901e626b877d0be20efc3588329172615a42208cdf00f2341203fc4f90022125c05c8641118210a4054807b0812378c6638be11a3e135c06981b10efa01fc1df8bd2808b0dec042801d09f2021c02283fd0612294c0df404589f2004405c864108520fcc03d8044810b0dec05b808500f6101c04d8045808a3762042c09b0a620dec04285690a7e021c18889a108f2190403a8489017201dc2e580c5007e023c23284710c4604040138019084e015413e80c7144e024407080e90e5610ac45d4091944e26ac2b8809101be1cc43958677012627544b240c7804e011a05bc09b010e0fcc05b84891341021604d80850ac603740df40bf818e110a010c011015212c420380be8027008400940a78042029a075c0210b8d03a6010815081cf0084540400180420002072c021190103860108f38800b04cc00240b5816a001206fc02105f9036e181800481a3008418f40cf80420c82051c0a30009) (ReplayFast.packedGroup 4 0x2640008039144500060138017000e025c00180050002233c004800b002a01742358073001d001e0008a048007001c023804d000a025c00689890006181c00880b50146172c03485a10452039c3958255144e15c42e080b10b71003600380098002286a003c00300d2011c081804d000a000400380971302197c11480e7014e1cac3f68e3f140a014c04482850ae202ec0068a16800b025c0268047000a262400885cb0025001600080070edd0006002809700020024238897e80130024000c047009a15b42e68203017e106423d847f090208a410185cd0cbe0b5c2b683b7093602bc01480eb0e56018438487390f5200f402080e5019e000415c830101aa3ae40de81ed08c2084200bc007014a004200ac04300450046013895f141a000c03480d9015603240088009009a27c45118a1b08f61062008c003001200c40088607141a032406c80bd0c7a18fc0fc80a1196601a41d984430e661a644f8808111b10046506806300120b5c0268049127e07fc01987310e160054008806f007500460268049127e07fc01380d90c7e00442578e5d013d004602680970092009c3cd801101660252008c00908861cac39b802701b2196c16b8049006218f4008801501a2270400484430e62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28593 : (runProg 6 (evenMask 217) (s28593,get4 s28593 0) p28593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h32 h64 h75 h76 h84 h85 h87 h96 h100 h103 h104 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s28593 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4224,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,(R (R (R Z5837 u60 60) u63 63) u127 127),Z877,Z877⟩,⟨(R u100 Z1853 100),(R Z6889 u85 85),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4688 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z6172 u75 75),Z1077,Z1077⟩,⟨(R u57 Z2093 57),Z7137,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z440,(R (R (R Z5156 u63 63) u84 84) u127 127),Z440,Z440⟩,⟨Z1325,(R Z6464 u85 85),Z1325,Z1325⟩,⟨(R u76 Z2287 76),Z7353,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3500⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5498 u63 63) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z6757 u75 75),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2550 121),Z7614,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4316,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5866 u56 56) u60 60),Z917,Z917⟩,⟨Z1885,Z6923,Z1885,Z1885⟩,(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨⟨Z294,(R (R (R Z4731 u60 60) u63 63) u127 127),Z294,Z294⟩,⟨(R Z1123 u85 85),Z6240,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7198 u75 75),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3323⟩,⟨⟨Z509,(R (R (R (R Z5191 u56 56) u63 63) u84 84) u127 127),Z509,Z509⟩,⟨Z1365,Z6544,Z1365,Z1365⟩,⟨Z2344,Z7464,Z2344,Z2344⟩,Z3533⟩,⟨⟨Z696,(R Z5568 u48 48),Z696,Z696⟩,⟨(R u65 Z1692 65),Z6793,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z7683 u85 85),Z2613,Z2613⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4411 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z6004,Z971,Z971⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6967,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z5028 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z6312,Z1182,Z1182⟩,⟨Z2207,(R Z7258 u75 75),Z2207,Z2207⟩,Z3382⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R (R (R Z5312 u60 60) u63 63) u127 127),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u32 Z1405 32),Z6640,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2423 u48 48),Z7550,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3593⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5751 u56 56) u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1740 100),(R Z6822 u85 85),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2661,Z7735,Z2661,Z2661⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4599,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,Z6080,Z987,Z987⟩,⟨(R u7 Z1996 7),Z7055,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z365 71),(R Z5079 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),Z6396,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2270 100),Z7300,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3445⟩,⟨⟨Z631,(R (R (R Z5417 u60 60) u63 63) u127 127),Z631,Z631⟩,⟨(R Z1499 u85 85),Z6716,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2487,Z7588,Z2487,Z2487⟩,Z3651⟩,⟨⟨Z799,(R Z5797 u48 48),Z799,Z799⟩,⟨(R Z1787 u36 36),Z6854,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2706 100),Z7791,(R u100 Z2706 100),(R u100 Z2706 100)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4243 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z895,(R (R (R Z5849 u48 48) u63 63) u127 127),Z895,Z895⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6893,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4704 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z6188 u75 75) u85 85),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2117 121),Z7149,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1337,(R Z6484 u85 85),Z1337,Z1337⟩,⟨(R (R Z2316 u46 46) u61 61),Z7367,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3509⟩,⟨⟨Z680,(R (R (R Z5507 u56 56) u63 63) u127 127),Z680,Z680⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z6763 u75 75),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2576,Z7621,Z2576,Z2576⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4348,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R (R Z5871 u60 60) u63 63) u127 127),Z926,Z926⟩,⟨Z1895,Z6933,Z1895,Z1895⟩,Z2911⟩,⟨⟨Z298,(R (R (R Z4920 u63 63) u84 84) u127 127),Z298,Z298⟩,⟨(R Z1127 u85 85),Z6256,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2171,(R Z7216 u75 75),Z2171,Z2171⟩,Z3328⟩,⟨⟨(R Z518 u12 12),(R (R Z5221 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1378,Z6568,Z1378,Z1378⟩,⟨(R u126 Z2377 126),Z7494,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3550⟩,⟨⟨Z702,Z5577,Z702,Z702⟩,⟨(R u65 Z1700 65),Z6802,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7698,Z2632,Z2632⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4419 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z975,Z6028,Z975,Z975⟩,⟨(R u104 Z1953 104),Z6988,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u121 Z2960 121)⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z5039 u48 48) u56 56),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R Z1205 u56 56),Z6328,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2236,(R Z7264 u75 75),Z2236,Z2236⟩,Z3388⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R Z5325 u60 60),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨(R u76 Z1436 76),Z6660,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2428,Z7562,Z2428,Z2428⟩,Z3613⟩,⟨⟨(R u71 Z745 71),(R Z5761 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1749 100),Z6829,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2665,Z7752,Z2665,Z2665⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4635,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z991,(R Z6104 u75 75),Z991,Z991⟩,⟨(R u104 (R u100 Z2069 100) 104),Z7064,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5088 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1277 121),Z6410,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2275 76),Z7322,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3454⟩,⟨⟨Z641,Z5427,Z641,Z641⟩,⟨(R u126 Z1544 126),Z6727,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2503 u128 128),Z7593,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3668⟩,⟨⟨(R u1 Z817 1),(R (R Z5806 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z6867,Z1791,Z1791⟩,⟨(R (R Z2743 u54 54) u61 61),Z7801,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4163 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4271,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,Z5853,Z909,Z909⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6898,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R (R Z2847 u56 56) u63 63)⟩,⟨⟨Z259,(R Z4712 u56 56),Z259,Z259⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6204 u75 75),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z7168,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3209 126)⟩,⟨⟨Z473,(R (R (R Z5171 u63 63) u84 84) u127 127),Z473,Z473⟩,⟨Z1341,Z6500,Z1341,Z1341⟩,⟨Z2323,Z7393,Z2323,Z2323⟩,Z3519⟩,⟨⟨Z686,(R Z5540 u60 60),Z686,Z686⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6768,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7630,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4367 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,(R Z5964 u75 75),Z942,Z942⟩,⟨(R Z1919 u103 103),Z6942,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u104 Z2923 104)⟩,⟨⟨(R u7 Z305 7),(R (R Z4951 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z6280,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,(R Z7223 u75 75),Z2185,Z2185⟩,Z3355⟩,⟨⟨(R u76 Z585 76),(R (R Z5276 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1390 u75 75),Z6588,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 Z2386 126),Z7512,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3568⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5585 u56 56) u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z6808,Z1706,Z1706⟩,⟨Z2646,Z7714,Z2646,Z2646⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z6040,Z979,Z979⟩,⟨(R u104 Z1963 104),Z7020,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z337 7),Z5047,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z6348,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2240 u75 75),(R Z7279 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3422⟩,⟨⟨Z609,(R Z5395 u60 60),Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),Z6692,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z7572 u85 85),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3633⟩,⟨⟨Z758,(R (R Z5778 u63 63) u127 127),Z758,Z758⟩,⟨(R u100 Z1754 100),Z6836,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2693,Z7768,Z2693,Z2693⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4647 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1027,Z6120,Z1027,Z1027⟩,⟨(R u104 (R u100 Z2073 100) 104),Z7075,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3106⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z6424,Z1288,Z1288⟩,⟨(R u100 Z2279 100),Z7328,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3469⟩,⟨⟨Z649,(R (R Z5472 u63 63) u127 127),Z649,Z649⟩,⟨(R u32 Z1554 32),Z6745,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 Z2518 57),Z7598,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5815 u56 56) u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u103 103),Z6878,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2769 u85 85),Z7829,(R Z2769 u85 85),(R Z2769 u85 85)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4308 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R Z5860 u56 56) u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1874,(R Z6913 u75 75),Z1874,Z1874⟩,Z2852⟩,⟨⟨Z268,(R (R Z4723 u56 56) u60 60),Z268,Z268⟩,⟨Z1116,(R Z6224 u75 75),Z1116,Z1116⟩,⟨Z2138,(R Z7179 u75 75),Z2138,Z2138⟩,Z3319⟩,⟨⟨(R u76 Z481 76),(R (R Z5187 u56 56) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1355,Z6524,Z1355,Z1355⟩,⟨Z2334,(R Z7430 u85 85),Z2334,Z2334⟩,Z3525⟩,⟨⟨Z691,(R Z5559 u48 48),Z691,Z691⟩,⟨(R u1 Z1672 1),Z6775,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2608,(R Z7645 u85 85),Z2608,Z2608⟩,Z3757⟩⟩,⟨⟨⟨Z35,Z4400,Z35,Z35⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5984 u85 85),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1923 u103 103),Z6956,(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z315 7),(R (R Z4978 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z6296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,(R Z7241 u75 75),Z2189,Z2189⟩,Z3373⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5297 u48 48) u63 63) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1394,Z6608,Z1394,Z1394⟩,⟨(R u126 Z2393 126),Z7522,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3574⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5737 u48 48) u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1734 u36 36),Z6814,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2657,Z7727,Z2657,Z2657⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4579 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R Z6056 u85 85),Z983,Z983⟩,⟨(R u7 Z1990 7),Z7036,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5055 u56 56) u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z6368,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z7290 u75 75),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,Z3428⟩,⟨⟨Z623,(R (R Z5407 u63 63) u127 127),Z623,Z623⟩,⟨(R Z1495 u85 85),Z6712,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2453 u103 103) u127 127),Z7581,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3644⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5788 u60 60) u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1763,Z6849,Z1763,Z1763⟩,⟨(R u100 Z2698 100),Z7780,(R u100 Z2698 100),(R u100 Z2698 100)⟩,(R Z4111 u56 56)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z4670 u48 48) u63 63) u127 127),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1046,Z6144,Z1046,Z1046⟩,⟨Z2083,Z7092,Z2083,Z2083⟩,(R Z3120 u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u58 58),Z6448,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7337 u85 85),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3477⟩,⟨⟨Z653,(R Z5481 u48 48),Z653,Z653⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z6752 u75 75) u85 85),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u121 Z2542 121),Z7603,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩,⟨⟨Z864,Z5828,Z864,Z864⟩,⟨(R u100 Z1848 100),Z6885,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2803 126),Z7839,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R (R Z5841 u48 48) u60 60),Z879,Z879⟩,⟨(R u100 Z1854 100),Z6890,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4691 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z6176 u75 75),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z7143,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z459,(R (R Z5158 u48 48) u84 84),Z459,Z459⟩,⟨Z1328,(R Z6468 u85 85),Z1328,Z1328⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7358,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3501⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5499,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 Z1611 32),(R Z6758 u75 75),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 Z2551 121),Z7615,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4331,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z919,(R (R (R Z5867 u56 56) u63 63) u127 127),Z919,Z919⟩,⟨Z1888,Z6925,Z1888,Z1888⟩,(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨⟨Z295,(R (R (R Z4732 u60 60) u63 63) u127 127),Z295,Z295⟩,⟨(R Z1124 u85 85),Z6244,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7202 u75 75),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3324⟩,⟨⟨(R Z514 u12 12),(R (R (R (R Z5192 u60 60) u63 63) u84 84) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1369,Z6548,Z1369,Z1369⟩,⟨Z2345,Z7475,Z2345,Z2345⟩,Z3534⟩,⟨⟨Z699,(R (R (R Z5571 u48 48) u63 63) u127 127),Z699,Z699⟩,⟨(R u65 Z1694 65),Z6795,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z7685 u85 85),Z2619,Z2619⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4412 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z972,Z6008,Z972,Z972⟩,⟨(R (R Z1949 u46 46) u54 54),Z6969,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z320 71),(R Z5029 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u32 Z1187 32),Z6316,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2220,(R Z7261 u75 75),Z2220,Z2220⟩,Z3384⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z5313,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u76 Z1423 76),Z6644,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7553,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3594⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5752 u60 60) u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1741 100),(R Z6823 u85 85),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2662,Z7738,Z2662,Z2662⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4607,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,Z6092,Z988,Z988⟩,⟨(R u7 Z1997 7),(R Z7056 u85 85),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z5081 u48 48) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z6400,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2271,Z7303,Z2271,Z2271⟩,Z3446⟩,⟨⟨Z632,Z5423,Z632,Z632⟩,⟨(R u126 Z1533 126),Z6718,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u104 Z2489 104),Z7589,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3661⟩,⟨⟨(R Z808 u96 96),(R Z5798 u48 48),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1788 u36 36),Z6859,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2709 100),Z7792,(R u100 Z2709 100),(R u100 Z2709 100)⟩,(R Z4127 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4244 u56 56),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R (R (R Z5850 u48 48) u56 56) u60 60),Z897,Z897⟩,⟨(R u100 Z1860 100),Z6894,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2821⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4707 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1099 u54 54),(R Z6192 u75 75),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2119 121),Z7156,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z469 76),(R (R Z5165 u48 48) u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1338,(R Z6488 u85 85),Z1338,Z1338⟩,⟨(R (R Z2318 u46 46) u61 61),Z7368,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3512⟩,⟨⟨Z683,(R (R (R Z5508 u60 60) u63 63) u127 127),Z683,Z683⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6764,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7622,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4352,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R (R (R (R Z5872 u56 56) u60 60) u63 63) u127 127),Z938,Z938⟩,⟨Z1897,(R Z6934 u85 85),Z1897,Z1897⟩,(R u104 Z2914 104)⟩,⟨⟨(R u7 Z302 7),Z4929,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1128,Z6260,Z1128,Z1128⟩,⟨Z2177,(R Z7217 u75 75),Z2177,Z2177⟩,Z3351⟩,⟨⟨Z519,Z5227,Z519,Z519⟩,⟨Z1385,Z6572,Z1385,Z1385⟩,⟨(R u126 Z2380 126),Z7497,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3563⟩,⟨⟨Z704,(R (R Z5580 u63 63) u127 127),Z704,Z704⟩,⟨(R u65 Z1701 65),Z6804,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,Z7701,Z2635,Z2635⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4420 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,Z6030,Z976,Z976⟩,⟨(R u104 Z1954 104),Z6990,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2961 121)⟩,⟨⟨Z334,(R (R (R Z5041 u48 48) u63 63) u127 127),Z334,Z334⟩,⟨Z1224,Z6336,Z1224,Z1224⟩,⟨(R Z2237 u75 75),(R Z7270 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3390⟩,⟨⟨Z599,(R (R Z5326 u63 63) u127 127),Z599,Z599⟩,⟨(R (R Z1442 u84 84) u96 96),Z6664,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2431,Z7564,Z2431,Z2431⟩,Z3615⟩,⟨⟨(R u71 Z746 71),(R (R Z5767 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1750 100),Z6830,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2666,Z7753,Z2666,Z2666⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4636,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z992,Z6108,Z992,Z992⟩,⟨(R u104 Z2070 104),Z7069,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5093 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1279 121),Z6412,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2276 100),Z7323,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3455⟩,⟨⟨Z644,(R (R Z5430 u63 63) u127 127),Z644,Z644⟩,⟨(R u126 Z1545 126),Z6728,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2507,Z7594,Z2507,Z2507⟩,Z3670⟩,⟨⟨(R u1 Z823 1),(R (R Z5810 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1793 100),Z6868,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7821,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4291,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z910,(R (R Z5856 u63 63) u127 127),Z910,Z910⟩,⟨(R u100 Z1868 100),Z6899,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R Z2848 u56 56)⟩,⟨⟨Z261,(R Z4716 u60 60),Z261,Z261⟩,⟨Z1113,(R Z6208 u75 75),Z1113,Z1113⟩,⟨(R u121 Z2126 121),(R Z7173 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u76 Z478 76),(R (R (R Z5176 u48 48) u60 60) u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1346,Z6508,Z1346,Z1346⟩,⟨Z2325,Z7407,Z2325,Z2325⟩,Z3521⟩,⟨⟨Z687,Z5551,Z687,Z687⟩,⟨Z1659,Z6770,Z1659,Z1659⟩,⟨Z2602,Z7631,Z2602,Z2602⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4368 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z5968,Z943,Z943⟩,⟨(R Z1920 u103 103),(R Z6947 u85 85),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u7 Z306 7),(R Z4959 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z6284,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,(R Z7224 u75 75),Z2186,Z2186⟩,Z3357⟩,⟨⟨(R u76 Z586 76),Z5277,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1391 u75 75),Z6592,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 Z2388 126),Z7515,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3569⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5586 u60 60) u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6809,Z1712,Z1712⟩,⟨Z2649,Z7715,Z2649,Z2649⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4539,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z6044,Z980,Z980⟩,⟨(R u104 Z1965 104),Z7023,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z5050 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z6352,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R Z2241 u75 75),(R Z7287 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3424⟩,⟨⟨Z618,(R (R Z5396 u63 63) u127 127),Z618,Z618⟩,⟨(R (R Z1470 u30 30) u61 61),Z6700,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u103 103),(R Z7575 u85 85),(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3635⟩,⟨⟨(R u32 Z761 32),(R (R Z5782 u63 63) u127 127),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1755,Z6837,Z1755,Z1755⟩,⟨Z2694,Z7774,Z2694,Z2694⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4648 u63 63) u127 127),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1028,(R Z6124 u85 85),Z1028,Z1028⟩,⟨(R u104 (R u100 Z2074 100) 104),Z7078,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3117⟩,⟨⟨(R u1 Z398 1),(R Z5106 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,Z6428,Z1302,Z1302⟩,⟨Z2280,Z7329,Z2280,Z2280⟩,Z3470⟩,⟨⟨Z650,Z5475,Z650,Z650⟩,⟨(R u32 Z1555 32),(R Z6748 u75 75),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 Z2535 121),Z7599,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3677⟩,⟨⟨(R u65 Z847 65),(R Z5818 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6881,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2770 u85 85),Z7830,(R Z2770 u85 85),(R Z2770 u85 85)⟩,(R (R Z4179 u56 56) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4311 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z914 u84 84),(R (R (R Z5861 u56 56) u63 63) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1876,(R Z6915 u75 75),Z1876,Z1876⟩,(R (R Z2872 u103 103) u127 127)⟩,⟨⟨Z269,(R (R Z4724 u56 56) u60 60),Z269,Z269⟩,⟨Z1118,(R Z6228 u75 75),Z1118,Z1118⟩,⟨Z2145,(R Z7184 u75 75),Z2145,Z2145⟩,Z3320⟩,⟨⟨(R u76 Z482 76),(R (R Z5188 u60 60) u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1358,Z6528,Z1358,Z1358⟩,⟨Z2336,Z7440,Z2336,Z2336⟩,Z3527⟩,⟨⟨Z692,Z5562,Z692,Z692⟩,⟨(R u1 Z1677 1),Z6776,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2610,(R Z7674 u85 85),Z2610,Z2610⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4405,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z5988,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z6957,Z1924,Z1924⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z5011 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z6300,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R Z7244 u75 75),Z2194,Z2194⟩,Z3375⟩,⟨⟨(R u76 Z590 76),(R (R Z5302 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u32 Z1395 32),Z6620,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u126 Z2394 126),Z7529,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3575⟩,⟨⟨(R u7 Z720 7),(R Z5741 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u36 36),Z6815,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2658,Z7728,Z2658,Z2658⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4587 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z984,Z6060,Z984,Z984⟩,⟨(R u7 Z1992 7),(R Z7037 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5056 u60 60) u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z6376,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z7294,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,Z3430⟩,⟨⟨Z625,(R (R Z5411 u63 63) u127 127),Z625,Z625⟩,⟨Z1496,Z6713,Z1496,Z1496⟩,⟨(R u104 Z2482 104),Z7584,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3645⟩,⟨⟨Z788,Z5792,Z788,Z788⟩,⟨Z1765,Z6850,Z1765,Z1765⟩,⟨(R u100 Z2700 100),Z7781,(R u100 Z2700 100),(R u100 Z2700 100)⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R (R Z4671 u48 48) u63 63) u127 127),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1047,Z6148,Z1047,Z1047⟩,⟨(R u57 Z2086 57),Z7097,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3121⟩,⟨⟨(R u65 Z430 65),(R (R Z5146 u60 60) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6452 u85 85),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u76 Z2284 76),(R Z7339 u85 85),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3489⟩,⟨⟨Z654,(R Z5486 u60 60),Z654,Z654⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z6753 u75 75),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2544 121),Z7604,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3713⟩,⟨⟨Z866,(R (R Z5831 u63 63) u127 127),Z866,Z866⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6886,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u126 Z2806 126),Z7842,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4236,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R (R Z5842 u48 48) u63 63) u127 127),Z882,Z882⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6891,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4692 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z6180 u75 75),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z7145,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z461 u12 12),(R Z5159 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1331,(R Z6472 u85 85),Z1331,Z1331⟩,⟨Z2295,Z7362,Z2295,Z2295⟩,Z3503⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5502 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1612 32),(R Z6760 u75 75),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2556,Z7616,Z2556,Z2556⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4340,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R (R (R Z5868 u60 60) u63 63) u127 127),Z921,Z921⟩,⟨Z1893,Z6926,Z1893,Z1893⟩,(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨⟨Z296,(R Z4912 u84 84),Z296,Z296⟩,⟨(R Z1125 u85 85),(R Z6248 u85 85),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7204 u75 75),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3325⟩,⟨⟨(R Z515 u12 12),(R (R Z5207 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1372,Z6560,Z1372,Z1372⟩,⟨Z2346,Z7490,Z2346,Z2346⟩,Z3545⟩,⟨⟨Z700,Z5572,Z700,Z700⟩,⟨(R u65 Z1695 65),Z6796,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z7688,Z2620,Z2620⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4416 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,Z6020,Z973,Z973⟩,⟨(R u104 Z1951 104),(R Z6976 u85 85),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z324 71),(R Z5036 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u32 Z1193 32),Z6320,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2226,(R Z7262 u75 75),Z2226,Z2226⟩,Z3385⟩,⟨⟨(R u76 (R Z595 u75 75) 76),Z5319,(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨Z1424,Z6648,Z1424,Z1424⟩,⟨(R (R Z2426 u48 48) u63 63),Z7555,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3595⟩,⟨⟨(R u71 Z739 71),Z5756,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,(R Z6825 u85 85),Z1744,Z1744⟩,⟨Z2663,Z7739,Z2663,Z2663⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4619 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z6096,Z989,Z989⟩,⟨(R u104 (R u100 Z2067 100) 104),Z7059,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5086 u60 60) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1274 121),(R Z6404 u85 85),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2272 76),Z7316,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3447⟩,⟨⟨Z635,Z5425,Z635,Z635⟩,⟨(R u126 Z1535 126),Z6720,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u104 Z2495 104),Z7590,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3663⟩,⟨⟨Z811,(R (R (R Z5801 u48 48) u63 63) u127 127),Z811,Z811⟩,⟨(R Z1789 u36 36),Z6863,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2719,Z7794,Z2719,Z2719⟩,(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4251 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z899,(R (R (R (R Z5851 u48 48) u56 56) u63 63) u127 127),Z899,Z899⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6895,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,Z2825⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4708 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6196 u75 75),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z7159,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z470 76),(R Z5168 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1339,(R Z6492 u85 85),Z1339,Z1339⟩,⟨(R (R Z2319 u46 46) u61 61),Z7384,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3515⟩,⟨⟨Z684,Z5534,Z684,Z684⟩,⟨(R u32 Z1623 32),Z6766,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7627,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4359 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,Z5956,Z940,Z940⟩,⟨Z1905,Z6937,Z1905,Z1905⟩,Z2917⟩,⟨⟨(R u7 Z303 7),(R Z4934 u56 56),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1132 7),Z6268,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,(R Z7218 u75 75),Z2180,Z2180⟩,Z3352⟩,⟨⟨(R u76 Z583 76),(R (R Z5234 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1388 u75 75),Z6576,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u126 Z2382 126),Z7499,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3564⟩,⟨⟨Z705,(R Z5582 u60 60),Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z6806 u85 85),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,Z7703,Z2637,Z2637⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4519,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,Z6032,Z977,Z977⟩,⟨Z1955,Z6997,Z1955,Z1955⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z335 7),(R Z5045 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z6340,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R Z2238 u75 75),(R Z7276 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3412⟩,⟨⟨Z605,(R (R Z5339 u63 63) u127 127),Z605,Z605⟩,⟨Z1447,Z6668,Z1447,Z1447⟩,⟨Z2434,(R Z7568 u85 85),Z2434,Z2434⟩,Z3620⟩,⟨⟨(R u71 Z751 71),(R Z5769 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1752 100),Z6832,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2670,Z7755,Z2670,Z2670⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4639 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z994,Z6112,Z994,Z994⟩,⟨(R u104 Z2071 104),(R Z7070 u85 85),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u121 Z3060 121)⟩,⟨⟨Z387,(R (R Z5095 u48 48) u84 84),Z387,Z387⟩,⟨(R u121 Z1280 121),Z6416,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7325,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3456⟩,⟨⟨Z646,(R (R Z5463 u63 63) u127 127),Z646,Z646⟩,⟨(R u126 Z1546 126),Z6729,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),Z7595,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3671⟩,⟨⟨Z833,(R (R Z5813 u63 63) u127 127),Z833,Z833⟩,⟨(R u100 Z1794 100),Z6870,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2766,Z7822,Z2766,Z2766⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4299,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z911 u84 84),(R Z5858 u60 60),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1871,Z6900,Z1871,Z1871⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨Z263,(R (R Z4718 u63 63) u127 127),Z263,Z263⟩,⟨Z1114,(R Z6212 u75 75),Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R Z7175 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3317⟩,⟨⟨(R u76 Z479 76),(R (R (R (R Z5177 u48 48) u63 63) u84 84) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1347,Z6512,Z1347,Z1347⟩,⟨Z2330,Z7413,Z2330,Z2330⟩,Z3522⟩,⟨⟨Z689,Z5553,Z689,Z689⟩,⟨(R u1 Z1663 1),Z6772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R Z7634 u85 85),Z2605,Z2605⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z5972,Z958,Z958⟩,⟨(R Z1921 u103 103),Z6952,(R Z1921 u103 103),(R Z1921 u103 103)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z308 7),(R (R Z4965 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z6288,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R (R Z7234 u75 75) u85 85),Z2187,Z2187⟩,Z3359⟩,⟨⟨(R u76 Z587 76),(R (R Z5284 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1392 u75 75),Z6596,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 Z2390 126),Z7518,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3570⟩,⟨⟨(R u7 Z714 7),(R (R Z5716 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z6811,Z1729,Z1729⟩,⟨Z2652,Z7716,Z2652,Z2652⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4543 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z981,Z6048,Z981,Z981⟩,⟨(R u104 Z1966 104),Z7031,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z340 7),(R Z5052 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z6356 u85 85),Z1235,Z1235⟩,⟨Z2242,(R Z7288 u75 75),Z2242,Z2242⟩,Z3425⟩,⟨⟨Z620,(R (R Z5401 u48 48) u60 60),Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),Z6704,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2451 u103 103) u127 127),Z7578,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3641⟩,⟨⟨(R u32 Z772 32),(R (R Z5785 u63 63) u127 127),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1756,Z6839,Z1756,Z1756⟩,⟨(R u100 Z2695 100),Z7778,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z4100⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4663 u48 48) u56 56),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1032,Z6128,Z1032,Z1032⟩,⟨(R u104 (R u100 Z2075 100) 104),Z7088,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z5108 u48 48) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6440,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u76 Z2281 76),(R Z7335 u85 85),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3471⟩,⟨⟨Z651,Z5476,Z651,Z651⟩,⟨(R Z1579 u63 63),(R Z6750 u75 75),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2538 121),Z7601,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3679⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5822 u48 48) u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1846 100),Z6883,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2771 u85 85),Z7831,(R Z2771 u85 85),(R Z2771 u85 85)⟩,(R (R Z4184 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4312 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,(R (R (R Z5862 u60 60) u63 63) u127 127),Z915,Z915⟩,⟨Z1877,Z6919,Z1877,Z1877⟩,(R (R Z2873 u87 87) u127 127)⟩,⟨⟨Z270,(R (R (R Z4726 u56 56) u63 63) u127 127),Z270,Z270⟩,⟨Z1119,(R Z6232 u75 75),Z1119,Z1119⟩,⟨Z2151,(R Z7185 u75 75),Z2151,Z2151⟩,Z3321⟩,⟨⟨Z483,(R (R (R Z5189 u63 63) u84 84) u127 127),Z483,Z483⟩,⟨Z1361,Z6532,Z1361,Z1361⟩,⟨Z2339,Z7457,Z2339,Z2339⟩,Z3530⟩,⟨⟨Z693,(R Z5564 u60 60),Z693,Z693⟩,⟨(R u1 Z1678 1),Z6789,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2611,(R Z7676 u85 85),Z2611,Z2611⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4406,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5992,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1931,Z6960,Z1931,Z1931⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z317 7),(R Z5014 u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z6304 u85 85),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R Z7245 u75 75),Z2196,Z2196⟩,Z3376⟩,⟨⟨(R u76 Z591 76),(R (R Z5309 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1396,Z6628,Z1396,Z1396⟩,⟨Z2396,Z7539,Z2396,Z2396⟩,Z3589⟩,⟨⟨(R u7 Z722 7),(R (R Z5742 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1736 u36 36),Z6816,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2659,Z7730,Z2659,Z2659⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4590,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,Z6068,Z985,Z985⟩,⟨(R u7 Z1993 7),(R Z7049 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z363 71),(R Z5064 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z6380,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60),(R Z7295 u85 85),(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60),(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60)⟩,Z3441⟩,⟨⟨Z628,(R (R Z5414 u63 63) u127 127),Z628,Z628⟩,⟨(R Z1497 u85 85),(R Z6714 u75 75),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2484,Z7585,Z2484,Z2484⟩,Z3647⟩,⟨⟨(R u76 Z791 76),(R (R Z5795 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1779,Z6852,Z1779,Z1779⟩,⟨Z2703,Z7783,Z2703,Z2703⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4679,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1049,Z6160,Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R Z7114 u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z5150 u48 48) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6456 u85 85),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u100 Z2285 100),(R Z7342 u85 85),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3491⟩,⟨⟨Z657,(R (R Z5487 u63 63) u127 127),Z657,Z657⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z6755 u75 75),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),Z7605,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3725⟩,⟨⟨Z868,(R (R Z5834 u63 63) u127 127),Z868,Z868⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6887,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u126 Z2807 126),Z7849,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4239,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,(R (R (R Z5846 u48 48) u63 63) u127 127),Z887,Z887⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6892,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4696,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z6184 u75 75),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z7148,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z462 u12 12),(R (R Z5163 u60 60) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1336,(R Z6480 u85 85),Z1336,Z1336⟩,⟨Z2310,Z7366,Z2310,Z2310⟩,Z3505⟩,⟨⟨Z679,(R (R Z5505 u63 63) u127 127),Z679,Z679⟩,⟨(R u32 Z1614 32),(R Z6761 u75 75),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2560,Z7619,Z2560,Z2560⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4343 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R (R (R Z5870 u56 56) u63 63) u127 127),Z922,Z922⟩,⟨Z1894,Z6928,Z1894,Z1894⟩,(R u104 Z2910 104)⟩,⟨⟨Z297,(R (R Z4914 u48 48) u84 84),Z297,Z297⟩,⟨(R Z1126 u85 85),Z6252,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z2164,(R Z7211 u75 75),Z2164,Z2164⟩,Z3326⟩,⟨⟨(R Z517 u12 12),Z5217,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1376,Z6564,Z1376,Z1376⟩,⟨Z2347,Z7491,Z2347,Z2347⟩,Z3547⟩,⟨⟨Z701,(R (R Z5576 u63 63) u127 127),Z701,Z701⟩,⟨(R u65 Z1698 65),Z6799,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7695,Z2623,Z2623⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4418 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z974,Z6024,Z974,Z974⟩,⟨(R u104 Z1952 104),(R Z6978 u85 85),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z327 71),(R Z5037 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u32 Z1199 32),Z6324,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2232,(R Z7263 u75 75),Z2232,Z2232⟩,Z3386⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z5320 u48 48),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u76 Z1430 76),Z6652,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2427 u63 63),Z7561,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3610⟩,⟨⟨(R u71 Z740 71),(R (R Z5760 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,(R Z6826 u85 85),Z1746,Z1746⟩,⟨Z2664,Z7748,Z2664,Z2664⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4633,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z990,Z6100,Z990,Z990⟩,⟨(R u104 (R u100 Z2068 100) 104),Z7061,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z6408,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2274,(R Z7320 u85 85),Z2274,Z2274⟩,Z3451⟩,⟨⟨Z638,Z5426,Z638,Z638⟩,⟨(R u126 Z1536 126),Z6724,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u104 Z2498 104),Z7591,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3666⟩,⟨⟨(R u1 Z814 1),Z5802,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u36 36),Z6865,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2735,Z7796,Z2735,Z2735⟩,(R Z4134 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4252 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z908,(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),Z908,Z908⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6897,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z2837⟩,⟨⟨Z247,(R Z4711 u56 56),Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6200 u75 75),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z7167,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3208 126)⟩,⟨⟨Z472,(R (R Z5170 u60 60) u84 84),Z472,Z472⟩,⟨Z1340,Z6496,Z1340,Z1340⟩,⟨(R (R Z2320 u46 46) u61 61),Z7392,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3517⟩,⟨⟨Z685,Z5538,Z685,Z685⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z6767 u85 85),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R Z2584 u58 58),Z7628,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4364 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z5960,Z941,Z941⟩,⟨Z1914,Z6939,Z1914,Z1914⟩,(R u104 Z2920 104)⟩,⟨⟨(R u7 Z304 7),(R (R Z4936 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z6272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,(R Z7220 u75 75),Z2183,Z2183⟩,Z3353⟩,⟨⟨(R u76 Z584 76),(R (R Z5267 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1389,Z6580,Z1389,Z1389⟩,⟨(R u126 Z2384 126),(R Z7506 u85 85),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3566⟩,⟨⟨(R u7 Z707 7),(R (R Z5583 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6807,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,Z7705,Z2645,Z2645⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z978,(R Z6036 u75 75),Z978,Z978⟩,⟨Z1957,Z7005,Z1957,Z1957⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z5046 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z6344,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R Z2239 u75 75),(R Z7277 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3413⟩,⟨⟨Z606,(R (R Z5381 u63 63) u127 127),Z606,Z606⟩,⟨Z1461,Z6672,Z1461,Z1461⟩,⟨Z2440,(R Z7569 u85 85),Z2440,Z2440⟩,Z3632⟩,⟨⟨(R Z754 u75 75),(R (R (R Z5773 u48 48) u63 63) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u100 Z1753 100),Z6835,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2692 u36 36) u56 56) u60 60),Z7763,(R (R (R Z2692 u36 36) u56 56) u60 60),(R (R (R Z2692 u36 36) u56 56) u60 60)⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z4646 u63 63) u127 127),Z141,Z141⟩,⟨Z1025,Z6116,Z1025,Z1025⟩,⟨(R u104 Z2072 104),Z7073,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z5100 u60 60) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1282,Z6420,Z1282,Z1282⟩,⟨(R u76 Z2278 76),Z7326,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3458⟩,⟨⟨Z647,(R Z5466 u48 48),Z647,Z647⟩,⟨Z1553,Z6735,Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z7596,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3674⟩,⟨⟨(R u65 Z840 65),(R (R Z5814 u56 56) u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1799 100),Z6871,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2767 u85 85),Z7828,(R Z2767 u85 85),(R Z2767 u85 85)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4303 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z912 u84 84),(R (R Z5859 u63 63) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1873,(R Z6901 u75 75),Z1873,Z1873⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨Z267,(R (R Z4720 u63 63) u127 127),Z267,Z267⟩,⟨Z1115,(R Z6220 u75 75),Z1115,Z1115⟩,⟨Z2136,(R (R Z7176 u75 75) u85 85),Z2136,Z2136⟩,Z3318⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1349,Z6520,Z1349,Z1349⟩,⟨Z2332,(R Z7428 u85 85),Z2332,Z2332⟩,Z3524⟩,⟨⟨Z690,(R (R Z5558 u63 63) u127 127),Z690,Z690⟩,⟨(R u1 Z1666 1),Z6773,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2607,(R Z7637 u85 85),Z2607,Z2607⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4392,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5980,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1922,Z6955,Z1922,Z1922⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z310 7),Z4971,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),Z6292,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,(R Z7239 u75 75),Z2188,Z2188⟩,Z3372⟩,⟨⟨(R u76 Z588 76),Z5288,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1393 u75 75),Z6600,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2391 126),Z7520,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3572⟩,⟨⟨(R u7 Z716 7),(R (R Z5724 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,Z6812,Z1732,Z1732⟩,⟨Z2655,Z7719,Z2655,Z2655⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,Z6052,Z982,Z982⟩,⟨Z1975,Z7032,Z1975,Z1975⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z5053 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z6360,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2263 u36 36) u48 48) u60 60),(R Z7289 u75 75),(R (R (R Z2263 u36 36) u48 48) u60 60),(R (R (R Z2263 u36 36) u48 48) u60 60)⟩,Z3427⟩,⟨⟨Z621,(R (R (R Z5402 u48 48) u63 63) u127 127),Z621,Z621⟩,⟨Z1476,Z6708,Z1476,Z1476⟩,⟨(R (R Z2452 u103 103) u127 127),Z7579,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3642⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R (R Z5787 u56 56) u63 63) u127 127),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1758,Z6846,Z1758,Z1758⟩,⟨Z2697,Z7779,Z2697,Z2697⟩,Z4104⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4668 u48 48) u60 60),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1044,Z6136,Z1044,Z1044⟩,⟨(R u104 (R Z2080 u103 103) 104),Z7091,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z5112 u56 56) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6444,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u100 Z2282 100),(R Z7336 u85 85),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3472⟩,⟨⟨Z652,(R (R Z5480 u63 63) u127 127),Z652,Z652⟩,⟨Z1591,(R Z6751 u75 75),Z1591,Z1591⟩,⟨(R u121 Z2541 121),Z7602,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707⟩,⟨⟨(R u65 Z853 65),(R Z5826 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1847 100),(R Z6884 u75 75),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u126 Z2800 126),Z7837,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4313,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z916 u84 84),(R Z5863 u56 56),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1879,(R Z6920 u85 85),Z1879,Z1879⟩,(R (R Z2874 u87 87) u103 103)⟩,⟨⟨Z293,(R (R (R Z4727 u56 56) u63 63) u127 127),Z293,Z293⟩,⟨Z1121,Z6236,Z1121,Z1121⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7193 u75 75),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3322⟩,⟨⟨Z491,(R (R (R Z5190 u56 56) u60 60) u84 84),Z491,Z491⟩,⟨Z1363,Z6536,Z1363,Z1363⟩,⟨Z2342,Z7459,Z2342,Z2342⟩,Z3531⟩,⟨⟨Z695,(R (R Z5565 u63 63) u127 127),Z695,Z695⟩,⟨(R u65 Z1689 65),Z6790,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2612,(R Z7682 u85 85),Z2612,Z2612⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4408,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u87 87),Z5996,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6961,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z5020 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z6308,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R Z7253 u75 75),Z2198,Z2198⟩,Z3378⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5311 u56 56) u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u32 Z1399 32),Z6632,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2401,Z7543,Z2401,Z2401⟩,Z3591⟩,⟨⟨(R u7 Z723 7),(R (R Z5749 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1739 100),Z6817,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2660,Z7734,Z2660,Z2660⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4592,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z986,Z6076,Z986,Z986⟩,⟨(R u7 Z1995 7),(R Z7051 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1268 121),Z6392,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2269,Z7298,Z2269,Z2269⟩,Z3443⟩,⟨⟨Z629,(R (R (R Z5416 u56 56) u63 63) u127 127),Z629,Z629⟩,⟨(R Z1498 u85 85),Z6715,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u104 Z2485 104),Z7586,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3649⟩,⟨⟨(R u76 Z797 76),(R Z5796 u48 48),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1782,Z6853,Z1782,Z1782⟩,⟨(R u100 Z2704 100),Z7785,(R u100 Z2704 100),(R u100 Z2704 100)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4683 u56 56),Z194,Z194⟩,⟨Z1076,Z6168,Z1076,Z1076⟩,⟨(R u57 Z2091 57),Z7124,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R Z436 u75 75),(R Z5151 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1322,(R Z6460 u85 85),Z1322,Z1322⟩,⟨(R u100 (R u76 Z2286 76) 100),Z7349,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3498⟩,⟨⟨Z663,(R (R (R Z5493 u48 48) u63 63) u127 127),Z663,Z663⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z6756 u75 75),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z7612,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3727⟩,⟨⟨Z875,(R (R (R Z5836 u56 56) u63 63) u127 127),Z875,Z875⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6888,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u126 Z2809 126),Z7852,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28593 ok28593)
