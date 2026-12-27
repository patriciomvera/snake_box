import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s21711 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116992773615435804) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 972878683977744396) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 7453376411968333201450) (lf 57729796874311) (lf 57729796874311)) (lf 132507192058031)) (node (node (lf 1155211) (lf 1144050659424714842) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 8781541973183208931348) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 891817186803892286) (lf 13893198023) (lf 13893198023)) (lf 3383707)) (node (node (lf 10403094675) (lf 666607518621007880) (lf 10403094675) (lf 10403094675)) (node (lf 12416622757) (lf 7305658335394219212826) (lf 12416622757) (lf 12416622757)) (lf 1108007568621060246) (lf 3440955)) (node (node (lf 6862900449933387776138) (lf 7969849198544423469064) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371810785588751548590) (lf 7453232293481722200100) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 123709622460577) (lf 136349911965724))) (node (node (node (lf 1335435) (lf 136352328220736) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 8781559983183671934988) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013063) (lf 7453340386469849055280) (lf 119311039013063) (lf 119311039013063)) (lf 62129454063665)) (node (node (lf 7527046286980976582794) (lf 81373255860236) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11611185293) (lf 7969714098252183502870) (lf 11611185293) (lf 11611185293)) (node (lf 101553901350691461298487312) (lf 999906876395864132) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3293455)) (node (node (lf 12147925125) (lf 693629116385280008) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 101165405372442) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101272277) (lf 3293511)) (node (node (lf 10537361549) (lf 909801898499457032) (lf 10537361549) (lf 10537361549)) (node (lf 12953460897) (lf 7453376408669798318116) (lf 12953460897) (lf 12953460897)) (lf 125909316706469) (lf 900819990092513334))) (node (node (node (lf 9463472261) (lf 136353670414390) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 7969714097152671875092) (lf 12416508069) (lf 12416508069)) (node (lf 129207314800843) (lf 972874283515314224) (lf 129207314800843) (lf 129207314800843)) (lf 16712130791)) (node (node (lf 1302663) (lf 111062083518506) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 891813891356016662) (lf 12819226795) (lf 12819226795)) (node (lf 8855378520966094717072) (lf 8781623067663315697738) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293467)) (node (node (lf 12416376981) (lf 6494001586253917896712) (lf 12416376981) (lf 12416376981)) (node (lf 172627486793754) (lf 972862188887408666) (lf 172627486793754) (lf 172627486793754)) (lf 999919527894007962) (lf 3490145)) (node (node (lf 10805829787) (lf 7969669056758351577100) (lf 10805829787) (lf 10805829787)) (node (lf 42336097181763) (lf 855785095410728998) (lf 42336097181763) (lf 42336097181763)) (lf 1108016365720846502) (lf 116561655423048))) (node (node (node (lf 1630343) (lf 125358554284104) (lf 1630343) (lf 1630343)) (node (lf 32438613270563) (lf 909828289731313684) (lf 32438613270563) (lf 32438613270563)) (node (lf 114362968211596) (lf 108864000032838) (lf 114362968211596) (lf 114362968211596)) (lf 210015244501054)) (node (node (lf 5436219409) (lf 7010393326728413020168) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 891795196571336726) (lf 12953460909) (lf 12953460909)) (lf 117112082825364) (lf 3326247)) (node (node (lf 828750302433935496) (lf 7010555456314998652936) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 864793395117523100) (lf 101165808025632) (lf 864793395117523100) (lf 864793395117523100)) (lf 17114587355) (lf 3416479)) (node (node (lf 10625756967207516225552) (lf 7453232280287582666764) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56629748359235) (lf 828759099868315690) (lf 56629748359235) (lf 56629748359235)) (lf 129207784521898) (lf 16644866183)))) (node (node (node (node (lf 286739) (lf 136353670201372) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 7453340366678639755276) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 7674755355251759988778) (lf 57729259986953) (lf 57729259986953)) (lf 131407411994799)) (node (node (lf 1155085) (lf 136355147186282) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 909808495569223700) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 909831585313407038) (lf 16040714439) (lf 16040714439)) (lf 3260681)) (node (node (lf 12013756563) (lf 7010438362724686807048) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 7305676349792728727578) (lf 1499191) (lf 1499191)) (lf 1777753) (lf 3211583)) (node (node (lf 8043618172539877081226) (lf 7674728314962298044424) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9371806279240076607646) (lf 765702103586127908) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1013431976446263456) (lf 864785695783780396))) (node (node (node (lf 1597603) (lf 16644735156) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 7305586274501646270484) (lf 30239724199971) (lf 30239724199971)) (node (lf 972891882211819656) (lf 7969876242132420296752) (lf 972891882211819656) (lf 972891882211819656)) (lf 16175186096)) (node (node (lf 385041) (lf 104463537258516) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 7305658333195195957270) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 7969930297422576746566) (lf 123709085573321) (lf 123709085573321)) (lf 3227925)) (node (node (lf 7822230220957683957892) (lf 7453205256490795139080) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184567) (lf 7305793443383040573466) (lf 136902151184567) (lf 136902151184567)) (lf 15101272265) (lf 3457359)) (node (node (lf 720662262378037388) (lf 8781587002582412951560) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 8191264186018032074788) (lf 4765294659) (lf 4765294659)) (lf 15369535652) (lf 864793392365174842))) (node (node (node (lf 13221601413) (lf 136353670447162) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 7305658332095684329492) (lf 12416508041) (lf 12416508041)) (node (lf 8634058124478226456714) (lf 936853188446388286) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2089207)) (node (node (lf 1695903) (lf 111063425695806) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 7305766419586253045782) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 999917871512141912) (lf 14698586323) (lf 14698586323)) (lf 3178785)) (node (node (lf 14563942551) (lf 7453232278088559411208) (lf 14563942551) (lf 14563942551)) (node (lf 105015911211163) (lf 7969741125347505913888) (lf 105015911211163) (lf 105015911211163)) (lf 69825498701903) (lf 3391851)) (node (node (lf 10671579287) (lf 7453178237092054122508) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 7969876236634862157862) (lf 125908377182403) (lf 125908377182403)) (lf 62129454243913) (lf 1144024265575612488))) (node (node (node (lf 9740205138888510980100) (lf 1117021363870974024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 7453340371076686266388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 111063023288394) (lf 7449747535) (lf 7449747535)) (lf 140204243271870)) (node (node (lf 14026940557) (lf 630578721601978376) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 8191264178321450680342) (lf 16174686353) (lf 16174686353)) (lf 16577716441) (lf 3260715)) (node (node (lf 972878685320429704) (lf 792708308187611144) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 69823350956087) (lf 7453367399271520305184) (lf 69823350956087) (lf 69823350956087)) (lf 17114587295) (lf 3506559)) (node (node (lf 15100813469) (lf 7305676342096147333132) (lf 15100813469) (lf 15100813469)) (node (lf 12027736546106338197510) (lf 792726999885283370) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 69826572574827) (lf 1080990363466727526)))) (node (node (node (node (lf 1138821) (lf 136353670332460) (lf 1138821) (lf 1138821)) (node (lf 1315075282931302404) (lf 7453376395475658784780) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 48933166948361) (lf 8781559999676346351658) (lf 48933166948361) (lf 48933166948361)) (lf 8855513644349823500462)) (node (node (lf 81000833945388945089052676) (lf 1117024664419172454) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 999880488116797460) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 7674737355146901635140) (lf 53331750412361) (lf 53331750412361)) (lf 3195149)) (node (node (lf 1243008891726479364) (lf 675614717875765256) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107957927) (lf 7010555466210603302938) (lf 101717107957927) (lf 101717107957927)) (lf 16711885013) (lf 3408193)) (node (node (lf 15944730714125) (lf 7674737322161552801800) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 792723701350400036) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15369789635) (lf 136350985707564))) (node (node (node (lf 1409359877) (lf 16644866228) (lf 1409359877) (lf 1409359877)) (node (lf 11745419427) (lf 7010456383720266088468) (lf 11745419427) (lf 11745419427)) (node (lf 99739700883462732043010058) (lf 891809490222497840) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023651)) (node (node (lf 1187979) (lf 104463939911706) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 7453250300183650320406) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 972886378143219782) (lf 132506252353741) (lf 132506252353741)) (lf 3227927)) (node (node (lf 1252030385236402182) (lf 6272631650169745866760) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 16711622837) (lf 7969885237237047148570) (lf 16711622837) (lf 16711622837)) (lf 1558297154224209946) (lf 3277145)) (node (node (lf 4228128799) (lf 1071931485487693832) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 972867686445547556) (lf 13624713411) (lf 13624713411)) (lf 57731273252903) (lf 136351925231674))) (node (node (node (lf 1105927) (lf 1117004870659440704) (lf 1105927) (lf 1105927)) (node (lf 12416589961) (lf 7969759133148945661972) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 909834889216999492) (lf 44535388921869) (lf 44535388921869)) (lf 2023607)) (node (node (lf 1140957193) (lf 130855440597066) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672337) (lf 855766399552307222) (lf 62125695672337) (lf 62125695672337)) (lf 1728707) (lf 3293473)) (node (node (lf 12416458901) (lf 6494019600652427411464) (lf 12416458901) (lf 12416458901)) (node (lf 1532077) (lf 8781415878990712094752) (lf 1532077) (lf 1532077)) (lf 123710025195727) (lf 3309935)) (node (node (lf 14966579351) (lf 7305631306099873546252) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 891803992664358950) (lf 125908377215173) (lf 125908377215173)) (lf 199018987479114) (lf 119860995645530))) (node (node (node (lf 13490004101) (lf 1117024662674341964) (lf 13490004101) (lf 13490004101)) (node (lf 96218878664867) (lf 7453367392674450538516) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989319) (lf 999917876880851032) (lf 6375989319) (lf 6375989319)) (lf 3187075)) (node (node (lf 11879587985) (lf 6124985639985762959368) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 972859989864153110) (lf 12148170899) (lf 12148170899)) (lf 16577667223) (lf 3211569)) (node (node (lf 85231410240267290920763402) (lf 891813890416492552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251527134608856825886) (lf 891800694129475616) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 53332690018337) (lf 16644136967)) (node (node (lf 15101075617) (lf 8781415867995595816972) (lf 15101075617) (lf 15101075617)) (node (lf 15503777987) (lf 909828291207708714) (lf 15503777987) (lf 15503777987)) (lf 69826438324327) (lf 1144040758518464614)))) (node (node (node (node (lf 1204359) (lf 1144014372990861366) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 7674755338759085572108) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874249) (lf 909828291610361904) (lf 57729796874249) (lf 57729796874249)) (lf 1974385)) (node (node (lf 112711552868493) (lf 1144050660901109872) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234445) (lf 7453178242589612261398) (lf 11611234445) (lf 11611234445)) (node (lf 62127843418185) (lf 936856481612562500) (lf 62127843418185) (lf 62127843418185)) (lf 3162383)) (node (node (lf 14295408787) (lf 7010456377123196321800) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 891813891624452122) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843417) (lf 3162439)) (node (node (lf 88521223397525) (lf 8781541966586139164680) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 7453340379872779288612) (lf 106115691389089) (lf 106115691389089)) (lf 15504007331) (lf 126455917928550))) (node (node (node (lf 2483134469) (lf 136355549446256) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 693635713455046676) (lf 15503646887) (lf 15503646887)) (node (lf 129206509478091) (lf 8191264192615101841456) (lf 129206509478091) (lf 129206509478091)) (lf 1859763)) (node (node (lf 1695889) (lf 111061412429856) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 7305703369191469744150) (lf 11879702695) (lf 11879702695)) (node (lf 123709085524113) (lf 7969930299621600002122) (lf 123709085524113) (lf 123709085524113)) (lf 3162395)) (node (node (lf 1499287) (lf 7453223270889304653832) (lf 1499287) (lf 1499287)) (node (lf 2039993) (lf 8191264180520473935898) (lf 2039993) (lf 2039993)) (lf 122060489244874) (lf 3277151)) (node (node (lf 6375596059) (lf 7969660049559096819724) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 7969759143044550311974) (lf 15235342531) (lf 15235342531)) (lf 127008828350631) (lf 1035933476472012864))) (node (node (node (lf 581639) (lf 8634085138372831739968) (lf 581639) (lf 581639)) (node (lf 101166211170440) (lf 7969786154746709934100) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724033677) (lf 909835988728627270) (lf 114912724033677) (lf 114912724033677)) (lf 16711876792)) (node (node (lf 3288473609) (lf 6124949611188743929864) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 7453376400973216923670) (lf 11879702701) (lf 11879702701)) (lf 117112149942421) (lf 3211559)) (node (node (lf 14564139157) (lf 7453250292487068925960) (lf 14564139157) (lf 14564139157)) (node (lf 1581213) (lf 891813892027105312) (lf 1581213) (lf 1581213)) (lf 15101321375) (lf 3252619)) (node (node (lf 10625612834976808796176) (lf 7453223273088327909388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7822338331541218279556) (lf 909818391173873702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407411765419) (lf 136354072715354))) (node (node (node (lf 106507) (lf 136354878619750) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 7674737328758622568468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 7969876249829001691198) (lf 14027448523) (lf 14027448523)) (lf 3260675)) (node (node (lf 1543675923) (lf 7453151213295266594824) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 7969714100451206758426) (lf 12550824099) (lf 12550824099)) (lf 16577716375) (lf 3424567)) (node (node (lf 120409073885339) (lf 999900281473581064) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551866527) (lf 909815092638990368) (lf 140200551866527) (lf 140200551866527)) (lf 1585320401457250336) (lf 1008892087498440732)) (node (node (lf 2886000675) (lf 8781442889593360089100) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 7969849217236121141290) (lf 48933166964805) (lf 48933166964805)) (lf 140203907735787) (lf 139654620864638))))) (node (node (node (node (node (lf 286725) (lf 9371765730346996776988) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 999900281742016524) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 7674737340853250474026) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735759)) (node (node (lf 1269899) (lf 8855491120846208843872) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 7674755343157132083220) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 7674755366246876266558) (lf 14966972619) (lf 14966972619)) (lf 3178761)) (node (node (lf 12013707411) (lf 8781316786604770230280) (lf 12013707411) (lf 12013707411)) (node (lf 12416622741) (lf 7453232287984164061210) (lf 12416622741) (lf 12416622741)) (lf 1108004269683425430) (lf 3473723)) (node (node (lf 8043492070650799079562) (lf 855758702970912776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9371810785588751548574) (lf 828755800930730020) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123709958062288) (lf 819749699241558060))) (node (node (node (lf 1597579) (lf 136352865091656) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 8191327223218675843084) (lf 15369412773) (lf 15369412773)) (node (lf 114912455614601) (lf 7969849220534656024624) (lf 114912455614601) (lf 114912455614601)) (lf 1657386792662138960)) (node (node (lf 7527046286980775231620) (lf 104463000387596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 7305649325995941199894) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461164236816) (lf 7969903275824812474438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3326223)) (node (node (lf 14295408773) (lf 6493974564656153624584) (lf 14295408773) (lf 14295408773)) (node (lf 12416639157) (lf 7453340374375221149722) (lf 12416639157) (lf 12416639157)) (lf 136903762026697) (lf 3162443)) (node (node (lf 88521223348365) (lf 8781559980984648679432) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 7969885242734605287460) (lf 106115288670369) (lf 106115288670369)) (lf 15369781444) (lf 981884783653765174))) (node (node (node (lf 11074084997) (lf 1117012566569861174) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 720657311219318804) (lf 11208532105) (lf 11208532105)) (node (lf 129207314768067) (lf 882809992917844030) (lf 129207314768067) (lf 129207314768067)) (lf 2040055)) (node (node (lf 1433735) (lf 130853293113386) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 909828289865531414) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906933904) (lf 972891875701358672) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3375389)) (node (node (lf 14563860629) (lf 828753600028393480) (lf 14563860629) (lf 14563860629)) (node (lf 12819325099) (lf 7453223284083444187168) (lf 12819325099) (lf 12819325099)) (lf 1826911) (lf 3514795)) (node (node (lf 10805829783) (lf 6272586616372495335436) (lf 10805829783) (lf 10805829783)) (node (lf 1459208065542299652) (lf 909828290939273254) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1071983720075411622) (lf 1035937874518523976))) (node (node (node (lf 1122313) (lf 1117012567777820744) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 972878684514615316) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 936859785516154954) (lf 1695823) (lf 1695823)) (lf 140204310388959)) (node (node (lf 9731940489) (lf 7305541231908302716936) (lf 9731940489) (lf 9731940489)) (node (lf 16174686381) (lf 8781541974282720559126) (lf 16174686381) (lf 16174686381)) (lf 14967054547) (lf 3162411)) (node (node (lf 972865490509791368) (lf 7305703361494888349704) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1564735) (lf 7453340377673756033056) (lf 1564735) (lf 1564735)) (lf 14967070879) (lf 3359103)) (node (node (lf 123705863954589) (lf 7969741114352389636108) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630151028807) (lf 7010555475006696325162) (lf 56630151028807) (lf 56630151028807)) (lf 1071985919098699946) (lf 16644866187)))) (node (node (node (node (lf 548883) (lf 136354743943196) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 7969849200743446724620) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 7969903260431649685546) (lf 57729796874309) (lf 57729796874309)) (lf 140203773485263)) (node (node (lf 42333143932933) (lf 136355549839472) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 8781559987581718446100) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 8191327250706466537534) (lf 16040845519) (lf 16040845519)) (lf 3293449)) (node (node (lf 14161240211) (lf 7305586267904576503816) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 7453250302382673575962) (lf 34638307581975) (lf 34638307581975)) (lf 189122443157576) (lf 3309887)) (node (node (lf 1286173) (lf 7969876220142187741192) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8781415881189735350308) (lf 1581121) (lf 1581121)) (lf 123709555343520) (lf 1008900883591462956))) (node (node (node (lf 7158066364012550996100) (lf 136354073051226) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 7453160227091591118868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 7453376415266868084784) (lf 1663051) (lf 1663051)) (lf 132507124760752)) (node (node (lf 647185) (lf 111060741341206) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 7453232285785140805654) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353743) (lf 936857581124190278) (lf 132506252353743) (lf 132506252353743)) (lf 3326229)) (node (node (lf 1237015) (lf 7969714090555602108424) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 7969876230037792391194) (lf 1515703) (lf 1515703)) (lf 1794139) (lf 3178833)) (node (node (lf 1302559) (lf 8191327221019652587528) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 909817291662245924) (lf 5033730115) (lf 5033730115)) (lf 1892455) (lf 116560715898938))) (node (node (node (lf 11074183301) (lf 1117012566838296634) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 7453232284685629177876) (lf 12416589989) (lf 12416589989)) (node (lf 8634058123378647646346) (lf 972881985465417790) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 17114783927)) (node (node (lf 1695919) (lf 130854635290686) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 7453340372176197894166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 8781650096957661364312) (lf 14295916739) (lf 14295916739)) (lf 3211553)) (node (node (lf 12416376969) (lf 7969741112153366380552) (lf 12416376969) (lf 12416376969)) (node (lf 855786745484361882) (lf 7305676353091263610912) (lf 855786745484361882) (lf 855786745484361882)) (lf 12913153249393756454942) (lf 3457387)) (node (node (lf 12819095707) (lf 7969687071156861091852) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 7453376409769309945894) (lf 117111747322053) (lf 117111747322053)) (lf 197919610052680) (lf 1035940073541779532))) (node (node (node (lf 1188989884648439812) (lf 1117024662405906504) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90068884478223274941366282) (lf 7969849205141493235732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1071967774337515594) (lf 5302214727) (lf 5302214727)) (lf 140204243140798)) (node (node (lf 10805715081) (lf 5534689829625983565832) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 909809595080851478) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14967054487) (lf 3309867)) (node (node (lf 972878685320413320) (lf 8781442887394336833544) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 34638576148511) (lf 7969876233336327274528) (lf 34638576148511) (lf 34638576148511)) (lf 9371954918371161129118) (lf 3539327)) (node (node (lf 123705863938193) (lf 7453250294686092181516) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512067) (lf 8781442906086034505770) (lf 13490512067) (lf 13490512067)) (lf 69826572574823) (lf 1080990363735162982)))) (node (node (node (node (lf 1204357) (lf 136354744074284) (lf 1204357) (lf 1204357)) (node (lf 1315075282931302404) (lf 7674737324360576057356) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729259970569) (lf 8191327239711350259754) (lf 57729259970569) (lf 57729259970569)) (lf 9372026984762365821102)) (node (node (lf 81000834017446539126980612) (lf 1144050660230021222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686315) (lf 1071938082557460500) (lf 11879686315) (lf 11879686315)) (node (lf 62127843434569) (lf 7969885260326791331908) (lf 62127843434569) (lf 62127843434569)) (lf 3244301)) (node (node (lf 1243008891726479364) (lf 6125012661583527231496) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107957911) (lf 7453277323980437848090) (lf 101717107957911) (lf 101717107957911)) (lf 1777877) (lf 3522881)) (node (node (lf 18143888187405) (lf 7969885227341442498568) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575609) (lf 8781442902787499622436) (lf 12953575609) (lf 12953575609)) (lf 15369789603) (lf 14228553863))) (node (node (node (lf 2483101701) (lf 136354878357606) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 7305604288900155785236) (lf 12282290339) (lf 12282290339)) (node (lf 99740291179273090748661770) (lf 8781541988576371720240) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023635)) (node (node (lf 1187975) (lf 111061009776666) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 7969759134248457289750) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 8781623065464292442182) (lf 123709085556881) (lf 123709085556881)) (lf 3277079)) (node (node (lf 10256632915856606773254) (lf 6493992579054663139336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581241) (lf 891797395594592282) (lf 1581241) (lf 1581241)) (lf 190221619118106) (lf 3391835)) (node (node (lf 6375612447) (lf 7010429357724455305228) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 828755801064947750) (lf 14161584323) (lf 14161584323)) (lf 61029808136231) (lf 1144016569262653498))) (node (node (node (lf 73735) (lf 136353670496320) (lf 73735) (lf 73735)) (node (lf 828759099600830600) (lf 765693307493105684) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724082885) (lf 936856486981271620) (lf 114912724082885) (lf 114912724082885)) (lf 16712122584)) (node (node (lf 2214731789) (lf 5460866824533992112136) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 7305793441184017317910) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1728659) (lf 3195173)) (node (node (lf 14563942549) (lf 828755799051681800) (lf 14563942549) (lf 14563942549)) (node (lf 1532061) (lf 7453277327278972731424) (lf 1532061) (lf 1532061)) (lf 140202833862875) (lf 3342703)) (node (node (lf 14966841503) (lf 7453205258689818394636) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 8781541983078813581350) (lf 125908377247941) (lf 125908377247941)) (lf 199018987479082) (lf 126458065379430))) (node (node (node (lf 1187977) (lf 136354073313370) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 7969876226739257507860) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 118759604682840) (lf 7449731143) (lf 7449731143)) (lf 3195139)) (node (node (lf 14027071633) (lf 828743704423596040) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 7010483408616565243930) (lf 12550856883) (lf 12550856883)) (lf 14161600663) (lf 3244337)) (node (node (lf 85232590831888008332066826) (lf 909828288926007304) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117047) (lf 7674755349754201849888) (lf 140200686117047) (lf 140200686117047)) (lf 53332689952801) (lf 819740903416971292)) (node (node (lf 8265006124671624773776) (lf 7010555458514021908492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486430125394151096454) (lf 101166479114282) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 110620845065368920025317422) (lf 136355146457194)))) (node (node (node (node (lf 1335431) (lf 864793395116638266) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 7969903243938975268876) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745161) (lf 972878686393663536) (lf 57730333745161) (lf 57730333745161)) (lf 62129856913489)) (node (node (lf 6346382602072256233604) (lf 91268592222216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686309) (lf 7969687076654419230742) (lf 11879686309) (lf 11879686309)) (node (lf 62128917192781) (lf 8191327254005001420868) (lf 62128917192781) (lf 62128917192781)) (lf 3211535)) (node (node (lf 117110136283283) (lf 7305604282303086018568) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 909828290133966874) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16711885001) (lf 3211591)) (node (node (lf 88521223397517) (lf 7674755336560062316552) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 7969849213937586257956) (lf 106115691323553) (lf 106115691323553)) (lf 15772442819) (lf 16644472967))) (node (node (node (lf 2483200005) (lf 139654621200510) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 7010483405318030360596) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 909823888732012592) (lf 120410282221763) (lf 120410282221763)) (lf 1728691)) (node (node (lf 1302667) (lf 111061680865316) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 7453277321781414592534) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353681) (lf 936859780147445834) (lf 132506252353681) (lf 132506252353681)) (lf 3195163)) (node (node (lf 12282159251) (lf 7969732104954111623176) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 909811794104107034) (lf 1531963) (lf 1531963)) (lf 122060489244826) (lf 3318163)) (node (node (lf 4228112407) (lf 666609717644263436) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 8781415882289246978086) (lf 14161633475) (lf 14161633475)) (lf 135805726941383) (lf 1035933476740448320))) (node (node (node (lf 1122439) (lf 136354744238144) (lf 1122439) (lf 1122439)) (node (lf 101166882275464) (lf 792714905257377812) (lf 101166882275464) (lf 101166882275464)) (node (lf 114362968260804) (lf 936857586492899398) (lf 114362968260804) (lf 114362968260804)) (lf 2089087)) (node (node (lf 5435957257) (lf 6272523563778688778248) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 7674737329858134196246) (lf 106114751783085) (lf 106114751783085)) (lf 119311307415701) (lf 3227943)) (node (node (lf 12416458889) (lf 7969759126551875895304) (lf 12416458889) (lf 12416458889)) (node (lf 1482925) (lf 909828290536620064) (lf 1482925) (lf 1482925)) (lf 140202833862863) (lf 3449251)) (node (node (lf 10625756950164884652048) (lf 7969732107153134878732) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412634141899923931268) (lf 8781559997477323096102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130857656139978) (lf 1035951068658057312))) (node (node (node (lf 221195) (lf 136355147055210) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 7969885233938512265236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 7453376422963449479230) (lf 14027448519) (lf 14027448519)) (lf 3293443)) (node (node (lf 1812111379) (lf 7674512142180183867400) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 7305649328194964455450) (lf 12550824083) (lf 12550824083)) (lf 16577519767) (lf 3473719)) (node (node (lf 120407194820755) (lf 101164197412872) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551833775) (lf 8781559994178788212768) (lf 140200551833775) (lf 140200551833775)) (lf 123710025179345) (lf 1035913685262712860)) (node (node (lf 11208532131) (lf 855785093665898508) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 855777394668585002) (lf 57729259987013) (lf 57729259987013)) (lf 132507192090831) (lf 116560313417756))))) (node (node (node (node (node (lf 548869) (lf 8043618171436002656284) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 101164465848332) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 891806191687614506) (lf 57730333745223) (lf 57730333745223)) (lf 140203907735727)) (node (node (lf 1400971) (lf 1117024664016519264) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 7969903248337021779988) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 7969903271426765963326) (lf 16040714443) (lf 16040714443)) (lf 3211529)) (node (node (lf 14161191059) (lf 6493929528659879837704) (lf 14161191059) (lf 14161191059)) (node (lf 12148056213) (lf 7969741122048971030554) (lf 12148056213) (lf 12148056213)) (lf 1108007568620961942) (lf 3506491)) (node (node (lf 8043618172539944263818) (lf 8781505937789120135176) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9371810785588751483038) (lf 7010528450110397169700) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123709958062240) (lf 819749699509993516))) (node (node (node (lf 1335443) (lf 136353133527116) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 972854492306014220) (lf 15369281669) (lf 15369281669)) (node (lf 119310502109321) (lf 8781505959779352690736) (lf 119310502109321) (lf 119310502109321)) (lf 132507191877809)) (node (node (lf 139275) (lf 111060070252556) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 7453223278585886048278) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 909835983359918150) (lf 123709085573325) (lf 123709085573325)) (lf 3178773)) (node (node (lf 14295670933) (lf 828750301493461000) (lf 14295670933) (lf 14295670933)) (node (lf 12416639157) (lf 7969849208440028119066) (lf 12416639157) (lf 12416639157)) (lf 14564368585) (lf 3195211)) (node (node (lf 10805813389) (lf 7969930263337716285448) (lf 10805813389) (lf 10805813389)) (node (lf 869299194036617376) (lf 7674755351953225105444) (lf 869299194036617376) (lf 869299194036617376)) (lf 15369781412) (lf 1035927979182309430))) (node (node (node (lf 10000375941) (lf 1116998273186922554) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 7453223277486374420500) (lf 12416589991) (lf 12416589991)) (node (lf 8043708269824413548682) (lf 891817192172601406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130743)) (node (node (lf 1695879) (lf 111062486171696) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 972878684648833046) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609772716176) (lf 8781623070961850581072) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3473693)) (node (node (lf 10805764233) (lf 7010510420318724866056) (lf 10805764233) (lf 10805764233)) (node (lf 12819325083) (lf 7969732118148251156512) (lf 12819325083) (lf 12819325083)) (lf 53332690034767) (lf 3342697)) (node (node (lf 12819112095) (lf 7010456379322219577356) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 101166210678822) (lf 117111747289283) (lf 117111747289283)) (lf 1108012517094375590) (lf 136352864723016))) (node (node (node (lf 1188959098322862084) (lf 1117015866312753224) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831894059) (lf 101165002719252) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 972888582535184458) (lf 5436465223) (lf 5436465223)) (lf 140203773386943)) (node (node (lf 10805715085) (lf 7453115184498247565320) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 7674755344256643710998) (lf 12953460881) (lf 12953460881)) (lf 14564352199) (lf 3195179)) (node (node (lf 972878685320429716) (lf 7453277314084833198088) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356244535) (lf 7969849211738563002400) (lf 35738356244535) (lf 35738356244535)) (lf 140202699612319) (lf 3383707)) (node (node (lf 12953329823) (lf 828755799320117260) (lf 12953329823) (lf 12953329823)) (node (lf 12027628456416746422278) (lf 7453277332776530870314) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1957999) (lf 1053968765702455398)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144050655263965212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 855760901994168332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 8191264189316566958122) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017742)) (node (node (lf 42334217805837) (lf 139654621593726) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 936830093333495828) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 972881980096708670) (lf 1712209) (lf 1712209)) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 7453160220494521352200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170428463505430) (lf 7969759136447480545306) (lf 170428463505430) (lf 170428463505430)) (lf 15101272277) (lf 3350935)) (node (node (lf 18143888236565) (lf 882780300735184904) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 7010555471708161441828) (lf 35738356162593) (lf 35738356162593)) (lf 15504023779) (lf 1035922481355735084))) (node (node (node (lf 1089541) (lf 136354475704416) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 7969669061156398088212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 7969885249331675054128) (lf 58829979623499) (lf 58829979623499)) (lf 132507124760752)) (node (node (lf 647199) (lf 87971265249306) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 7969741119849947774998) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 8781587036667273412678) (lf 123709085556937) (lf 123709085556937)) (lf 3162391)) (node (node (lf 10256632915856606773254) (lf 720650714149552136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 7453376403172240179226) (lf 16711622839) (lf 16711622839)) (lf 52232909840411) (lf 3244369)) (node (node (lf 2214846491) (lf 972852293282758664) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 8781559996377811468324) (lf 5033746499) (lf 5033746499)) (lf 61029942616135) (lf 1035930178205564986))) (node (node (node (lf 13221666949) (lf 136354744188986) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 747678908983590932) (lf 11879620745) (lf 11879620745)) (node (lf 8634058124478159274122) (lf 104465953521726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023655)) (node (node (lf 7600842271574581133446) (lf 114362765934666) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 7969849206241004863510) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1071975465952804952) (lf 14295916691) (lf 14295916691)) (lf 3244321)) (node (node (lf 14564139159) (lf 747672311913824264) (lf 14564139159) (lf 14564139159)) (node (lf 1581243) (lf 7453250305681208459296) (lf 1581243) (lf 1581243)) (lf 12913288357932668928030) (lf 3244399)) (node (node (lf 14966579355) (lf 693631315408535564) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 7674737338654227218470) (lf 125907840344261) (lf 125907840344261)) (lf 1925227) (lf 136353133191244))) (node (node (node (lf 1188989885118226438) (lf 1117015866581188684) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 90068884532267570048622602) (lf 855765300040679444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 972891881070067792) (lf 6375989323) (lf 6375989323)) (lf 140203706269886)) (node (node (lf 11879456905) (lf 5682263782215928414216) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 8781559988681230073878) (lf 12282405043) (lf 12282405043)) (lf 16577667271) (lf 3375405)) (node (node (lf 1269787) (lf 855785093397463048) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 7453376406470775062560) (lf 69823216705591) (lf 69823216705591)) (lf 1843297) (lf 123154362793995)) (node (node (lf 12953329809) (lf 7969759128750899150860) (lf 12953329809) (lf 12953329809)) (node (lf 13893181639) (lf 855785095679164458) (lf 13893181639) (lf 13893181639)) (lf 62129856897103) (lf 136354877988966)))) (node (node (node (node (lf 1335429) (lf 837769598329110582) (lf 1335429) (lf 1335429)) (node (lf 160531180961796) (lf 7969885229540465754124) (lf 160531180961796) (lf 160531180961796)) (node (lf 57730333810761) (lf 972870984980430890) (lf 57730333810761) (lf 57730333810761)) (lf 9372026984762097385646)) (node (node (lf 81000834017453136398098442) (lf 1117024664687607914) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 7010456384819777716246) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 891820485338775620) (lf 62128917192783) (lf 62128917192783)) (lf 3260685)) (node (node (lf 10537312403) (lf 6493947543058389352456) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091735) (lf 7969786158045244817434) (lf 105015777091735) (lf 105015777091735)) (lf 15101272265) (lf 3547567)) (node (node (lf 1279039888305635348) (lf 8191246156226359771144) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575601) (lf 855785095276511268) (lf 12953575601) (lf 12953575601)) (lf 15772475619) (lf 123157383012448))) (node (node (node (lf 4630585349) (lf 1080992565509881962) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 7453178241490100633620) (lf 15503515811) (lf 15503515811)) (node (lf 113813212455107) (lf 7674755358550294872112) (lf 113813212455107) (lf 113813212455107)) (lf 2023603)) (node (node (lf 1302673) (lf 104464342564896) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 765694407004733462) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 999907975907491910) (lf 132505178579089) (lf 132505178579089)) (lf 3293463)) (node (node (lf 1237139) (lf 828752500516749320) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 7674755346455666966554) (lf 16711688377) (lf 16711688377)) (lf 122610245066955) (lf 3473755)) (node (node (lf 2080595991) (lf 7305577262904345001996) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 7305676356389798494246) (lf 15235326147) (lf 15235326147)) (lf 131407143526599) (lf 900825487650652224))) (node (node (node (lf 188423) (lf 1117012567240949824) (lf 188423) (lf 188423)) (node (lf 101166882275492) (lf 7305703368091958116372) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912724082829) (lf 972885284000301124) (lf 114912724082829) (lf 114912724082829)) (lf 16712122552)) (node (node (lf 3288473613) (lf 5903588682303826657288) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 7453367393773962166294) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14698569923) (lf 3227941)) (node (node (lf 12416360585) (lf 7010528434717234380808) (lf 12416360585) (lf 12416360585)) (node (lf 1581237) (lf 7969786161343779700768) (lf 1581237) (lf 1581237)) (lf 15101321423) (lf 3375473)) (node (node (lf 1318945) (lf 7969714092754625363980) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 7674755353052736733222) (lf 125907840311429) (lf 125907840311429)) (lf 199018785882154) (lf 16644735111))) (node (node (node (lf 1646729) (lf 136354475966560) (lf 1646729) (lf 1646729)) (node (lf 102816082649251) (lf 882786897804951572) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 130854232637544) (lf 7449862223) (lf 7449862223)) (lf 3227907)) (node (node (lf 14027202705) (lf 7231790284410349322248) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 7305631313796454940698) (lf 12282388643) (lf 12282388643)) (lf 16577716423) (lf 3260721)) (node (node (lf 85232590957989897477251082) (lf 936849886690279432) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200686117023) (lf 7969903254934091546656) (lf 140200686117023) (lf 140200686117023)) (lf 53332287299617) (lf 864776899690758172)) (node (node (lf 2617548835) (lf 7969786150348663422988) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 7305766430581369323562) (lf 1646665) (lf 1646665)) (lf 110621361578709332567638062) (lf 136355549077616)))) (node (node (node (node (lf 1597575) (lf 136351925567546) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 8191264172823892541452) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614661) (lf 101166881767472) (lf 114912455614661) (lf 114912455614661)) (lf 62129856913457)) (node (node (lf 7526974222789667537028) (lf 108860778528776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 8191048005539336503318) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 972885278631592004) (lf 62128917192777) (lf 62128917192777)) (lf 3244303)) (node (node (lf 12147990677) (lf 7453178234893030866952) (lf 12147990677) (lf 12147990677)) (node (lf 9076626847213796245654) (lf 972878684917268506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1777865) (lf 3227975)) (node (node (lf 10805813403) (lf 7969903241739952013320) (lf 10805813403) (lf 10805813403)) (node (lf 12953526449) (lf 855774096133701668) (lf 12953526449) (lf 12953526449)) (lf 15772442787) (lf 16644472971))) (node (node (node (lf 4630683653) (lf 1116994974383554614) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 7305631310497920057364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 8781560002974881234992) (lf 129206375243971) (lf 129206375243971)) (lf 135255098540210)) (node (node (lf 1433739) (lf 111061815083046) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 7969786155846221561878) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906966728) (lf 8191327257303536304202) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3244315)) (node (node (lf 10805764245) (lf 738665112659066888) (lf 10805764245) (lf 10805764245)) (node (lf 34638576050203) (lf 8781559990880253329434) (lf 34638576050203) (lf 34638576050203)) (lf 122060489179290) (lf 3342687)) (node (node (lf 6375596055) (lf 7305586270103599759372) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 7453277330577507614758) (lf 15235375299) (lf 15235375299)) (lf 135805189808295) (lf 136352327852096))) (node (node (node (lf 1237127) (lf 1117021363334103104) (lf 1237127) (lf 1237127)) (node (lf 101166882259080) (lf 855785094202769428) (lf 101166882259080) (lf 101166882259080)) (node (lf 114362968260748) (lf 972886383511928902) (lf 114362968260748) (lf 114362968260748)) (lf 210015244632158)) (node (node (lf 3288604689) (lf 6493884492663606050824) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 7969885235038023893014) (lf 12953460911) (lf 12953460911)) (lf 118761551708356) (lf 3260711)) (node (node (lf 14564139169) (lf 8781415865796572561416) (lf 14564139169) (lf 14564139169)) (node (lf 1482909) (lf 972878685319921696) (lf 1482909) (lf 1482909)) (lf 140202833862815) (lf 3187075)) (node (node (lf 10625756967207516225564) (lf 738667311682322444) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412670170696942895236) (lf 8191327237512327004198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130857656139946) (lf 136354475335776))) (node (node (node (lf 352267) (lf 136355549708400) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 8191246162823429537812) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966989007) (lf 7674737351848366751806) (lf 14966989007) (lf 14966989007)) (lf 3318163)) (node (node (lf 1812127763) (lf 7969660047360073564168) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 7453223280784909303834) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1108007568621060294) (lf 3359035)) (node (node (lf 120409073901723) (lf 7305766411889671651336) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833759) (lf 972865487422292000) (lf 140200551833759) (lf 140200551833759)) (lf 123710025179297) (lf 1053928084040663068)) (node (node (lf 11476967587) (lf 891813890684928012) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 7453367404769078444074) (lf 40136939708425) (lf 40136939708425)) (lf 132507192090799) (lf 136351522717724))))) (node (node (node (node (node (lf 155659) (lf 9371810766343270563868) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 7305766414088694906892) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 8781541985277836836906) (lf 48933166964745) (lf 48933166964745)) (lf 140203773485287)) (node (node (lf 1663115) (lf 136354878750822) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 8191264177221939052564) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 8191264200311683235902) (lf 14966972615) (lf 14966972615)) (lf 3227913)) (node (node (lf 10403111059) (lf 828744803935240200) (lf 10403111059) (lf 10403111059)) (node (lf 828761849185206420) (lf 7010528444612839030810) (lf 828761849185206420) (lf 828761849185206420)) (lf 1108007568218308758) (lf 3522875)) (node (node (lf 8043618171440365453450) (lf 7305793433487435923464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9371810785588483047582) (lf 7453250307880231714852) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123709957996704) (lf 837764098019508268))) (node (node (node (lf 1597587) (lf 15302557876) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 8781623033578455236620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936859236700815496) (lf 7453367408067613327408) (lf 936859236700815496) (lf 936859236700815496)) (lf 16175186128)) (node (node (lf 253969) (lf 114358605185036) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 7969732112650693017622) (lf 3288719403) (lf 3288719403)) (node (lf 132505178595533) (lf 8781560015069509140550) (lf 132505178595533) (lf 132505178595533)) (lf 3195157)) (node (node (lf 117110136283269) (lf 7305631303900850290696) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526455) (lf 8191210137324945391642) (lf 12953526455) (lf 12953526455)) (lf 16711885013) (lf 3342667)) (node (node (lf 10537312397) (lf 936823496263729160) (lf 10537312397) (lf 10537312397)) (node (lf 1597507) (lf 7969903257133114802212) (lf 1597507) (lf 1597507)) (lf 125909249589412) (lf 136351656796214))) (node (node (node (lf 11074117765) (lf 1117004870256787514) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 7969732111551181389844) (lf 11879637129) (lf 11879637129)) (node (lf 8634004080183119200394) (lf 909831590682116158) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114783975)) (node (node (lf 1433759) (lf 13557497930) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 101165136936982) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 999913473465630800) (lf 1745107) (lf 1745107)) (lf 3490077)) (node (node (lf 12416458903) (lf 7305658325498614562824) (lf 12416458903) (lf 12416458903)) (node (lf 12550758555) (lf 7453232291282698944544) (lf 12550758555) (lf 12550758555)) (lf 69825498701915) (lf 3359083)) (node (node (lf 14966595743) (lf 7305604284502109274124) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 7453340380972290916390) (lf 125907840311491) (lf 125907840311491)) (lf 1108016365720617126) (lf 136352864755784))) (node (node (node (lf 9740205138888510980100) (lf 136354744303688) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831861283) (lf 7305766418486741418004) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 999910180299456586) (lf 6376005711) (lf 6376005711)) (lf 140204243271902)) (node (node (lf 11879456909) (lf 7969624018563054534664) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 7969903249436533407766) (lf 16174817457) (lf 16174817457)) (lf 14967054535) (lf 3244331)) (node (node (lf 972878684649324680) (lf 7969786148149640167432) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 69823350956091) (lf 8191210140623480274976) (lf 69823350956091) (lf 69823350956091)) (lf 17114587343) (lf 3408255)) (node (node (lf 15100813471) (lf 7010528436916257636364) (lf 15100813471) (lf 15100813471)) (node (lf 98531217785703672605851654) (lf 7969786166841337839658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856929895) (lf 1053968765970890854)))) (node (node (node (node (lf 1106053) (lf 136351522848812) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 7453367388276404027404) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 909820590197129258) (lf 57730333745221) (lf 57730333745221)) (lf 9372026984762366017710)) (node (node (lf 80999653353768227677749252) (lf 1117021365884239974) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 972858890352525332) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750412365) (lf 7453376426261984362564) (lf 53331750412365) (lf 53331750412365)) (lf 3178765)) (node (node (lf 1220629) (lf 7969669054559328321544) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 8781415875692177211418) (lf 105015777091763) (lf 105015777091763)) (lf 14564368585) (lf 3375425)) (node (node (lf 18143888236557) (lf 7453376393276635529224) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 7969786163542802956324) (lf 175926223028256) (lf 175926223028256)) (lf 15772459235) (lf 1035922481624170540))) (node (node (node (lf 872488965) (lf 128658162745450) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 675621314945531924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 8191246178216592326704) (lf 58829979639883) (lf 58829979639883)) (lf 16174940336)) (node (node (lf 81605370723245044590002182) (lf 93468823470106) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 7305676347593705472022) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579145) (lf 8191327255104513048646) (lf 132505178579145) (lf 132505178579145)) (lf 3211543)) (node (node (lf 1252017190627065862) (lf 6125057697579801018376) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1515701) (lf 7674737332057157451802) (lf 1515701) (lf 1515701)) (lf 190221820583962) (lf 3178841)) (node (node (lf 2214846487) (lf 999873891047030792) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 8191327236412815376420) (lf 13356277955) (lf 13356277955)) (lf 61029942616103) (lf 1053944576715079738))) (node (node (node (lf 13221798021) (lf 1117021362931449914) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 7453250299084138692628) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 891820490707484740) (lf 1679437) (lf 1679437)) (lf 16577781943)) (node (node (lf 1187857) (lf 13556842570) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 8191210135125922136086) (lf 62126769446957) (lf 62126769446957)) (lf 1794259) (lf 3277089)) (node (node (lf 10805747849) (lf 8781397851398063046664) (lf 10805747849) (lf 10805747849)) (node (lf 1532085) (lf 7969759139746015428640) (lf 1532085) (lf 1532085)) (lf 15101321435) (lf 3285391)) (node (node (lf 12819095703) (lf 7010483400919983849484) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 7969885243834116915238) (lf 112713432342661) (lf 112713432342661)) (lf 61030076604459) (lf 119860995612762))) (node (node (node (lf 1122437) (lf 136354744336460) (lf 1122437) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 7305793440084505690132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 114361558171728) (lf 7449731147) (lf 7449731147)) (lf 3162371)) (node (node (lf 14026940553) (lf 5903624711100845686792) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 8191327228716233981974) (lf 12148170915) (lf 12148170915)) (lf 14564253847) (lf 3178801)) (node (node (lf 50031738724379) (lf 882806691161735176) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 7969885240535582031904) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 53332690018385) (lf 128652189450247)) (node (node (lf 15100813457) (lf 765688909446594572) (lf 15100813457) (lf 15100813457)) (node (lf 15503794375) (lf 891813892698193962) (lf 15503794375) (lf 15503794375)) (lf 69826572574799) (lf 136354878021734)))) (node (node (node (node (lf 1597573) (lf 136351657132086) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 891789699013197836) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852041) (lf 891813893100847152) (lf 48933703852041) (lf 48933703852041)) (lf 9372022478413690945710)) (node (node (lf 112709673787525) (lf 1144050660498456682) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234469) (lf 7305604289999667413014) (lf 11611234469) (lf 11611234469)) (node (lf 53331750395977) (lf 8781541999571487998020) (lf 53331750395977) (lf 53331750395977)) (lf 3293453)) (node (node (lf 12147925139) (lf 828747002958528520) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 855785094605422618) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16711950553) (lf 3342661)) (node (node (lf 1279039888305635340) (lf 891787499989942280) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389105) (lf 909828290805055524) (lf 106115691389105) (lf 106115691389105)) (lf 15504007363) (lf 126455917895782))) (node (node (node (lf 1409392645) (lf 136355146793066) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 7969687075554907602964) (lf 12282355879) (lf 12282355879)) (node (lf 120410416455883) (lf 7969903263730184568880) (lf 120410416455883) (lf 120410416455883)) (lf 1859795)) (node (node (lf 1433745) (lf 108862389141536) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 7010555464011580047382) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353737) (lf 1071965570348154950) (lf 132506252353737) (lf 132506252353737)) (lf 3326231)) (node (node (lf 1302679) (lf 7305649318299359805448) (lf 1302679) (lf 1302679)) (node (lf 16711688377) (lf 7969903251635556663322) (lf 16711688377) (lf 16711688377)) (lf 122610245001371) (lf 3244383)) (node (node (lf 4228112411) (lf 7453151215494289850380) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 7453250308979743342630) (lf 13624729795) (lf 13624729795)) (lf 131407143526567) (lf 981890281211904064))) (node (node (node (lf 319495) (lf 9371927879724791709760) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 7453277320681902964756) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 107764488405060) (lf 112713566560397) (lf 112713566560397)) (lf 136905708208312)) (node (node (lf 2214731785) (lf 6051162634893771505672) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 7969876227838769135638) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14698569875) (lf 3162407)) (node (node (lf 14563844233) (lf 7305676339897124077576) (lf 14563844233) (lf 14563844233)) (node (lf 1581229) (lf 855785095008075808) (lf 1581229) (lf 1581229)) (lf 17114603743) (lf 3482023)) (node (node (lf 53330676293661) (lf 7010501415318493364236) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 7969903258232626429990) (lf 125908377182341) (lf 125908377182341)) (lf 131407411962059) (lf 16644735115))) (node (node (node (lf 1138699) (lf 16644866260) (lf 1138699) (lf 1138699)) (node (lf 129205167022243) (lf 7453376399873705295892) (lf 129205167022243) (lf 129205167022243)) (node (lf 100949364644900102929465414) (lf 7453367415764194721854) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3252619)) (node (node (lf 1204243) (lf 7305577260705321746440) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 7453205266386399789082) (lf 12282388627) (lf 12282388627)) (lf 14966907031) (lf 3309873)) (node (node (lf 85232590957989897410068490) (lf 972878683709308936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866551) (lf 8191264183819008819232) (lf 140200551866551) (lf 140200551866551)) (lf 1585320401457315872) (lf 116558702632988)) (node (node (lf 2885984291) (lf 792710507210866700) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 7453340383171314171946) (lf 44535120453701) (lf 44535120453701)) (lf 132507192090855) (lf 136355549110384)))) (node (node (node (node (lf 1204363) (lf 1144016572014116922) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 909804097522712588) (lf 15369347237) (lf 15369347237)) (node (lf 110514274869385) (lf 7305766433879904206896) (lf 110514274869385) (lf 110514274869385)) (lf 62129856716849)) (node (node (lf 7527046280383705464964) (lf 111059801817096) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686285) (lf 7453205264187376533526) (lf 11879686285) (lf 11879686285)) (node (lf 53331750363153) (lf 8781623064364780814404) (lf 53331750363153) (lf 53331750363153)) (lf 3260687)) (node (node (lf 14295474325) (lf 7969687068957837836296) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 999900282681540634) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2040025) (lf 3260743)) (node (node (lf 10537361557) (lf 8191264170624869285896) (lf 10537361557) (lf 10537361557)) (node (lf 12953526433) (lf 7453367401470543560740) (lf 12953526433) (lf 12953526433)) (lf 8634112179769926238370) (lf 837769595577647158))) (node (node (node (lf 4630814725) (lf 1116998272918487094) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 7453205263087864905748) (lf 11879637157) (lf 11879637157)) (node (lf 129207314784459) (lf 8191327243009885143088) (lf 129207314784459) (lf 129207314784459)) (lf 17114800375)) (node (node (lf 1695883) (lf 96768432144426) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 855785094336987158) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 972888577166475338) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3277083)) (node (node (lf 10134659209) (lf 6272640657369000624136) (lf 10134659209) (lf 10134659209)) (node (lf 172627486793770) (lf 8191327230915257237530) (lf 172627486793770) (lf 172627486793770)) (lf 120410617757850) (lf 3408225)) (node (node (lf 6375858207) (lf 7453160222693544607756) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 8781442903887011250214) (lf 1613893) (lf 1613893)) (lf 1108016365720846534) (lf 136352327884864))) (node (node (node (lf 1368199) (lf 1117004871196311624) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 891813891221798932) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713499443340) (lf 999907981276201030) (lf 112713499443340) (lf 112713499443340)) (lf 210015244632126)) (node (node (lf 5436088337) (lf 828739306377019400) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 8191246163922941165590) (lf 16174686383) (lf 16174686383)) (lf 118761551708308) (lf 3309863)) (node (node (lf 14564139145) (lf 828759097586614280) (lf 14564139145) (lf 14564139145)) (node (lf 1417373) (lf 999900283084193824) (lf 1417373) (lf 1417373)) (lf 14967070927) (lf 3219847)) (node (node (lf 87046201075363972919820304) (lf 7305658327697637818380) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 43435608825923) (lf 972868785957175334) (lf 43435608825923) (lf 43435608825923)) (lf 130857655943338) (lf 136354475368544))) (node (node (node (lf 614411) (lf 136354744451162) (lf 614411) (lf 614411)) (node (lf 8633913990596238000266) (lf 891794097059708948) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040730831) (lf 7969885257028256448574) (lf 16040730831) (lf 16040730831)) (lf 3449251)) (node (node (lf 10134659219) (lf 8191020976244990836744) (lf 10134659219) (lf 10134659219)) (node (lf 12148170901) (lf 7969732114849716273178) (lf 12148170901) (lf 12148170901)) (lf 999917878626533526) (lf 3391803)) (node (node (lf 120409073868947) (lf 7453340364479616499720) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 7305658340891777351716) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123710025113761) (lf 136349911932956)) (node (node (lf 12013838499) (lf 909828289194442764) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 7969876238833885413418) (lf 48933703852103) (lf 48933703852103)) (lf 140203907735783) (lf 7084369465202851627036))))))
set_option maxRecDepth 524288 in
private def p21711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dc063809b0ad6062c0ef4ad581b205446a78a2a8cef03640578dd908e22b9456c8cd915aa00d4034841315d505de06c807b02ee000403243df85660f7c48e8b13153203640dd8d1287830f0433b8de31ad62ef45db894916062784155807d067a0364017828704da1bac39d8697011e063c0c88b4702a2292a6b5c30b1bca2a6233bc3c11ad60f0403d81b707be2ef45db894915562784155833d00a603f4143867704d90f7e0db807b00ae0acc1ef8be515760cf40fc80fd1be309bc33bc6770dcd0f7e159805700f60f7c19e81f91bd709bc37387590db6341a1efc2b3036e37ac55843c1978e30845918bf712fe2b2c5048057055201ec0fc80d9036a03f4017828704d6352437386e50dd616ac3ac875f0e7619d4343869b0de21a5c0068069015e0b5404983c107be37be2498c7718f633646414d6b96062c4c4e48b0b00ae0acc03c82871ad537b66bd826e9bd7256406c8d129bd315ac6f3c4cf0a7d35ee6bd86be9bcb01ec02b82b306162aec4868ab1137e036419e81f9005e09bc37387590d0e0192385c73b0e15378e5e18de186162b0a393c70d0e4d1ae63ae86b89bbf01e406a828b0072023a36fc7590daa084a33dc00d0cf61b7a6eec0f90259070e0e180cc9abf357c1374cd5810a33526edc057045937660708467015d1a7e34f80ae9b2f015c6cb4dd781ea11ec0664dd581ea374e23e80cc9ba307d411542dd85ba03326e7c2df0199373625b862e9b970c2c68347198e321a0a6e4c68300d9371e00180649b8b0ab46834dc38e361c963af87249b83021415b80cc8893021c224444d810e11326dfc4b10c5d36f60368d5703c134ce0db807b1a6536ee1858d129a6703f41858d329b7309bc00481709b6f00bc0494db59aaa1b9a6b8c053006607dc6b8826e8d471a8c0574db38dce1d646d8c6b11b5f014c0974da1816a02ec6d04dad86ca0762396cd550e5936ae14282d29b531a640574d0b9a1608b2099c6df0e761ad40994da788b20ebc26d83d89b3b014c6ce4d159a2a1b9a6d2cd550de5368e341875d0d5a04ba6d0c4590139367e029806c9b3b00cc0324d9b81ae0aa46894d3d80a600d4209806685af0e3416b4d1380a634f439d86df045600240018d129a7b014c34586b51a7936660c581da9b2f03f40da807d067a0c2c0b88d831b2b34dc35e4d21801a02bc69086729b271cec3754d91839e0c626c7c2bd0c2d363634d80ae9b170af43134d899aae07626c3c05301a2023c0338d859aaa1a4a6c1c0fd025909a619e82689b030aec1c24d7f80fa09a23b0c7670dff1d8437f4d7d9a6e1b326bdc74f0dd135e60478d778dd61cec34b4d758102039c14e8d4a9ae707c42c54d718dd6003433dc73b0cf51cce3b087329adf34dc37346a18d4202ba6b6c5190b091bbe37186ef05a535ae0fc8d479a8e341a6b4c36d0681359e0728d309acb11fc0664d6381c619c21c1c0b501760e0a6b0c26b1abf02bc69086e49abb1d743714d5b87160b5a6acc7590db5355e3668d558eb21a1a6a7c0571a9d077e2b681de9a6701546994d5386560e0233bc6770d6204ca6a8c6e51a760b526a7c03100c91a463af86909a9b03a46a5c0470135352603e805703f235046a3c26b0db235163af86e48e43015c6a046d7835a063c33ec0af01221a643ae868e8ce30204020809a800b1b5c36f86710cfa1a0c39080049a871a740574005800a01a238ec7590e3935060fc822c9a7f0eb41f44d3d80ca00040964d3b8ebe1bc269cc08708f2033269acd35015d34ce69980ae9a6f1d643584d358d621d6434e4d338d3e33bc09646f78cfa1bda002c00507cd34c604081a3070534be3ae86ac9a33015468c4d2d80aa00cc06b870f80ca02bc38786829a571d3c35f4d0f9a1e1b5a694c1b50259349e162831c9a4b1d7436b4d238ebe1aea38cc75d0e3134863af869a9a3f0e6c1c24d1d8d92076a68dc1d9015e1c3c36441858106061268cc0fd1a2f02bc34e8d158cee1ac409746b38d661d3c36e4d13825a0194688c6ad1a1f1d7434146a78ebe1a9a684c0851a1133ae0438cea9a1b19f436f47498ece1d843a44d0b8dbe02bc33e86a09a130b0413e4d0783f208aa387c75d0d310e0e022809a8313020c0c443818706031c1c043cb8bfe19a2103c3cb09b9081610282070c791bf638786818d021bf41a04d0582720c72681c16f0329340607981f299ff19143294cfd840200aa387c70f071d33ee2638513023e137a67cc63f0cd133de4b68953067a245a33fc67f0df20c3267ac025004e167a3b1c20b058609ea3aac2c104f1188e15f827a898b197431187630eca1d5225ec4bd01721312679c013004e0f62678c1fd052e09e2282c3b70a0926960438481076e113220ac415134a10044c94415882a269c20289908ddf1d743774415882a0ffc4cb4cef8e9e1aca676c0bf018a00aa100c1ff040218f2675c483089933a6321865299cf189c31782bd19cb122c0664ce38c6218dc2804ce1816603040f94cdf874203c41754505810e120422244ff8a0a18cc27f4cdd844616a266dc50109fe193466c4cd7810e0ec466b4cd988f6018420e83af07e5108e02d847b08460fca66bc45308f2111266ac2c304f9334e1018278897318ec319832b04720c72254c4a909720332668c10b0305333e26584cd005521b610182bf0479126624c849d10d9) (ReplayFast.packedGroup 6 0x9ea13ec08504f919c60428cd284ff021413f43f380c20fca04ec0810139026e040809a814302040504549810633420c1c083030506060418180830f020c0c344c58c82194a0bbc05f10d904ce1648d6480d301a4464406d8dde09aa034c1330ce201b426282ab0a9201a458189c916162bdc03c828703f21caa034c1b702ee015c034895913d62d3406c802f071a063c032cd8900c905de03d82ab176e25245a389e1067a03640c7802f050e05da2a4c0af027a0aac03e8549146a2c0c48e89c903f20a1c13586878dce1d643438c868a9301f409e82ab036e0cf42a481f904de1b9c3ac81471a0d17b647c819111c9152603e89e114960a1c07d819104da35ec0b8406d826601b4262cb13177a2f9403d81b7067a0acc0fc826f0dd61cec3608c19028e2d4c16b814114ad0b5e03d80fb031a05c2036c671026601b45858bb712b206dc0578b4d071a0b5c527814117e112562ba84171b790dc62cd802a85af03640c68d891a9d02be0a38bf080db19c40998c7b0dc601a448e8af70d3228d40a08b1a80d307e402b807d055601740db833d00d209bc37386e50eb21d7c34386db0d361b2c37887090a92050c0a08c6516b625cc06b838d03c20b5c0368d41015e0dc424a8571083617b42624549867a06dc02b807d055623e451f8a6101b20e340f082d7029a02bc0368d4106e21254542841b0bda152426246e3855625245818b4701b206dc19e838d1a62292c0a08bc28d330e340d880d903f2015c03e82ab0102353c34186870eba1d6434c86e30d9a1bcc057826b03c2076416b8283050a12540c58afd1a9a2cd2034c2ab00fa07e419e826f0dca1d7c34d86e70eb21b6c3438675036e015c07d86bf031a24a406c8031015e3504006806908c616ac1d383e107ea0fcc5b64d31831a1aec0ec4c7b80fa0aac338813318f607e40a3813d1a0e1d64373826f067a2c6a683c68712e62984643c0d91a9d31ee099814717851ac607280810542026a338c1330ce2052c60c467182661ac4338814b17e12f6628d8ce897031b7c3734671855601f40fc81450ce22e044e48af7050e1cae13586e50ebe1bc43954b8183f20aac0a589ff16b60354143818f17012f565ea818f031a26da5eac9d3032228fa5e3c24f13b12e0603e833d04de1bac39d86970d7e0004047472b85561caa338c67102962c6a338c1f900fa0aac19e826f0ce21afc07d814b155704fc530467181c6062c338828302962aaa56acb5b031a2982555c6e50ebe1bc41558b5b0e5703741c682d28d7f01f40db833d1bda05c2358cbb7160605145a3838d01ba0cf415586b117851aee03e86cf0d961d3c3af86e90d7636e2358c07d049e2e040fb82850dde09ba0efcd3b0dc905de6bc826c826705dc0998bc718422fdc5658c47164603f40da807b03be0a141278b9883bf07e4154805703bd0f065cc824f188d04ce0998b13177a2f9455d807b036e0cf407e8057056607e41858df082670aac1e086b102660aac03e81f90d7e2a644df833d04de1b9c3ac86d515860a1c0fc824f154a00e410946bf861607e403e805705561afc4e482871a8d1afe18581f900fa015c155833d1bd51ac61558bb716062aac4f0807d036e0cf407e828704da1bac39d86c102e2063c0c88b47029e292a1e0c2ab07821ac4099cb0b156206dc1858bf101fa015c0998057049e37445c346b185561ac454c830b03f201f402b8d070db61d64373826b050a2bf41278b1a8d6307e403e805705560cf413786e70dca1d643af86db0de21ac406e8dcb1586056c54f46b180ae0aac6838de30616056c1278a9f154a0e346d545ef836e015c1858d8287830f0458144a180aa34521e0caab01fa01540db8bb7067a038c15583c1031617ba1e0caab01fa01540db833d00fa0aac0b886bd0d7e1d643a786b10dd2360c1378de303ee093c5c04177878205dc5e38c2116462fdc4bf8acb01fa06d406c81f900f60aa402b869d14d21cac56a84a116c52b560728d310506077a395c69d14d201140da80d903f201ec15480570316068c5b186ad00da1cac0748c8308323222356c0fd036a1a0c3ae86ad1b5d1cae06c806d07ea1cac13586e50ebe1a6c36586f1015e076c16a84630ada124430c84c319051cae06c8065006a31dc03680810506027c227845919060f7c2018417190e31ec2738c848d3b03f433bc1b501b2015c6d18d4e894312846a4826b0b561b9c37287590ebe1a1c34d86f100ca01b405782d5006a0f8c6f744a181b20aa402b808105060a145cc80470136028c074844f19060f7c6438db10eb21a74057846518f6139c0978c850d5a105c3ae8dc887bf376423385730d321d74364872b03c20b3c25041df9a2a09aa0bbc3c102ee2ef45db894916062aac03e833d036e03f40ef8171031619dc5a38db301b2014c03e82ab04de0f7c00180e917aa01945ec86870c421d6437982d68cef062c02982ab01ca17be68a83df80fa0204137826d03ee0a0c6a58b8083bf0364029833d00fa0aac35e86bf0eb21d3c34386e903bd08b6029806483bf371c13741778782020402b82b307be378c1858a9915762434558807b036e036419e81f904de1b9c37286eb0eb21d7c39d86870db61a6c36586f10e121b0411680af0b56118c0bb852b0cee2ba456a8a9f071a0b5c1b882d30c3217bc32d8283050a2bb45528615008e)) (q (ReplayFast.packedGroup 6 0x2d345278c0b035a34760c685750e463472581c4671606074c6064b0388c611a406682c91821187e4418b03166a07e430f4d47850a093c57e461f81c2093c59d8afd0c42187a441c06300d921660ea85090aea162c44182cf10b101b634b80dd035a22f40fc8057054e01f4034806d1b2a02dc05a80e301d2266c0ac8dc9133a15d46eb86a10e46364c364826f1a8e07826ebc46708d2267c4d186651ba30ccc1c34dbd87120d341c34d9580d222f434b806d035a05540a0890d01fa01146a681f9054e334a6a6c283034e026a30fc2851aa101b60d681f9054e01b407180e911f2266c0c680fb1b7a187a036c06d113d2eb62a283df825e36540b94211835a1b9c3748d451a6e34ac3678d8d02e6076c0ec85450716267c1c08665134611cc097898f09ee2432036c08101ba06b40fc82a7008201b40a5821104d609bc14182850676026c04f818b049e291455280fb1a9e0c241c083df174a11645cf803d1173044c36ac86d0d490f7e141809f089e0a1406e8057054e01f41ef88b9175219945d6421181ba06b402b82a700fa1b9c3748d451a6e1b546ac8d2b0d9e363439084631a9a063407d81db02e615141088dd103a6093c5d44dd180b60334164812f15da16bc5754d4d9b1228aa108c1f9050a00ec10846d188c62a0c2338469150e2a2c0e98d4c8c3f02d405b80dd035a015c153807d1b920dfc1c4838b03b21b2436887230c3e372e23389a30cca267a6e4c309062a353c48646d1816a02dc15386d10d92356e37b8d5b1a1535c66b8837e9b8f17842c7859d044d22e602b82a700fa11a468b46978d2e22e26dac15113fd36be116802f13fd342e0fc8d251aba1a76115826f06120cec1bf46979b5e1a5c06c88bd03f20a9c34e815113fe0a1c0178d0a9a7703640fc82a70e7a09ac6a886e70b9234ea34ecdaf0d2e22f46da814702ba36c414389b70d3a26fa6d8c1f9054e1cf413585ab0dce35546d84db583f20a9c4ff8a61050e321c6da826a9b8b07e46694dbd867635ee0b88d7b04dd36be45c86971b5e22f26dcc201044d36de1d783f29b5f1ac46d74db388b22a0a6d8c0d9190e367c6d58a85082e101c5418cd914ed36be45d8b97117605440a38a450d3a2a926d5c0d9190e08b401a8a709177036415382851a291a1e343828511751a1e06c81f9054e34541358687148936a633283849b470e041bf86491ae30b24333475f997e16c465146f198d216c462c46978d2e035437889d311ca03540ad89fe8de31a5c05388bd0de224a43af81f9054e0a1413586e716b634dc0aa814b147e35c454f46f18de21ac412b4da18bea268a378c6b10de135e632486669ae303ec09746f182b6095234bc8bd0de222e40fc82a71af22394143826b0dce364c69b86971ae204f44868d9b836a362607e812e9ae323942f68d7111f1361e1648489019935e60ad88c69ae300dc04746f18de235c46bc89289b07069c6b14d7982aa2d6a6b8c14f02a225ca378c6f1117135ae257862e9aa30a9c6a8826a8ebf2d0c1278b5a80db01f41c5806d05060d646b146f1917a1bc44b988f901ca35ac14182850ebe24e26b5c0fb03f20a9c13586e71a6e051c48681b5025d352e33282c9070d1bc66a586f09a9f1bac35986e49a9b0b240664d4b850606946b146f180d222f40fc82a704d6351437882d502b6016c07281c5010231a4310861d18c604cc6354d49811e000c1354d4786760e2c1bf4d41811e34fe69986929a7735546cf4d339aaa08b2032c1ad031a00c40324d3181fa34b61168d298d0634bc3a24d1583ee00cc685c26b1b6a08b2683c03903ee33c60478d7704d5334e250826a99a334dc0974c7b876a0ecc31e4bc386fe0e041648b478c92155c3334a4b845a2786341886d9a5e04ba3b2c191063d1b7636e8cef02591ac602381a50d611d8e32883208ebf011c0d2809a863f03ec35f4317862e18d418f43df81c20f7a3aec1bd1a291d6e0dc8d18892b014c24a406d854e01b23acc0571a151b5e06986d68eaf01f46b8400580b200123aac1af1a591afe15786be84d301f41344753856634ca3a8c46d1a7d1d3e03c8d868e9706bc6ee474780c2375a3a2c1af1b5d1d0e0d78d9a8e8301e46db473d855a3522035c05300d5019e029806682e301ec0b8422b80ae08aa049c079012509ae03e826a82e701ec0b943e780b20f9a047c079011d10ce03f843287cb01641f243e980b20fa20bac07b02e908be02b822e825f0154097413180aa04c2096c055025910c603f8430812301e4048409580f20252137c07d04dd09b603e826c8df31d6c37c46758eb219d236ac7590da91aa63ac86a88e471d746d4466f8eba19ba38ac75d0e451c4e38a87128e0f1c54383473b8e861d02363c7430d8d11de3ab84768e731d5c3a547318eca1d1a386c70d0ea51cae38687448e531c3439e47178e1a1c5a384c73b0ea11bce3a787388da71d3c39846cf8e9e1b3a339c75f0ce519e63af86d288ef1ca423b400d8cf2003233ac675001919ce339800c8cdf19bc006406581ae014c03246ef80a606b406c8031031a0192375c0571b891b9607e80551a510b5e0d682d68dc701246d046db810a1d8a311c0850c451a6e04287548d3302146784445810e1112051c0810145027e040809e888f021c223444b810e112a11ec05f04790a06042828084f3021413c427b810a) (q (ReplayFast.packedGroup 6 0x22ec4d148cd85b2358a459c06914320a7c45942db85b60e8c4ff8d6312e5231603e8a09144222ee19e81b708d2357a459c99b1ac62862455c44f012122960688210910715fc0f9486d83a60dfa42cc8350d0608b400080030d7d20d619e82af0d72357438b800904dd1cb614f809a8e2f0cf40db81708df70aec0e98dd48ddf074c2b844a383ee128a30ac6150c261b7e2ca85e08db3143c26382068d5b17ec0664133839e017409946ab86121baa34bc1db01221a1e34886ca8cef31ec1ee45718592339224ac58f0bc10c366ab81da81c3330423a8cbc80d3231c03488c480db0a24683406980da01a445e82a901c2037424a8b0b139207e4143826b0dce35541868b0b03f20aa44e4828704d6093c57e8039170112562b888c1055207e4452802f092915c606e857113d625640c7824f0cee00e45c34677849e2e1c0fa828b011e1b7c3494621828226da30fc30906fd15c606e81d50c4215c430f88e5121a00dc0a088f88c4307e406e81d50552015c2b886210c3f05541548bd50c3e2f1c01b824f1489188607e81ad00f603744728287031e09ac6bd833b02bd187e1428d07007626da2b8c1f9055212544728bc703f20aa414284a3970209aa24ac0dd031e0a1c67840e1917a0aa403680e11616272457b81f9050e035413586e71aaa056c186c91d042300bc11640e180da1a5c4f58b4d02b6256406a80e1028e2ac2070c02f045a1a0c6978d9a80db01a4070806d177a2c4c5f28965061a2d4c1088c3501ae06b403d8495045a1a1435384a31576050452b80fb031a044a251c0fd1495125607482ad03f2015c0168035184e116404f828304d61cf43738d450b5635546c68cd91b3e0f8c615421181ae06b404084951576073c0a08a570062035c0d6807b055a0194116838b0d06084405b8d0a892b03f443686831b3e106461d430d96262f940a381511576295c018830c88cb33bc006430d80f606d4186839908ca30ea23bc9e100d5119607281c5055a0204232806b0d06349468587210186187a232c0e507ea104c20d8409184e30dc61584590b020f0e23d84be861b0e6407281c5010230d4108c0db055a015c11686831a161c8c0618c3880db0384034806d176e2c2c4ac8057055203641868a4f02822ac40da80fd02a22d343a18309042230246078141156203644f080451b3e34f41fa841b08122ff46058da7180108460a08ab1161606d403d808107860844232846908ce02dc05a8c01182230343328387071612542738c0a87871c8c3418d9f0832303a186cb0b01f600c41868b4d031a321c68e8684861b2c2c07d81470cee2ac2108cb0308ca0184600415f8dce084469b814d86121b92036c8b302be03a438b88bd00d201b40a68141008a03a46a681f9054e09ac69d86e710b22baa0a6c687008e06b406e80e9091a07e402b82a700fa0d8c4678d3b0506026c04f818b08b236ac1ac86830d1234bc69287230d9e08ac39081db0b6216bc41a830d11561bec0e7814d08ee342c2b882c91981057e0af88bd01c201a41e1891d166a128c59d43c382be03941e180cf117a0a9c070806900da06b4310814102b21aac25180cf016a02dc65f8d470db21252355c6ad15c9188635581ad019e02d405b82a7119a18840958883092a105c36cc38b0d16367a310c0e5019e0a9c03e8163145603f431084670eb51aae05a80b7054e1bbc643838b0d17342c3414621950e34a40678d9f0806139c53b44a3819e02d405b82a7083218846cf86831ab61a2a1e1c69715ed057e45e81f900ae038403483630e2e03740af891d166a1b6451a80450282056454c8b37035e105c2ba86ab1b3e0a0c344809b0d9e36620afc717117a01b40af8045008e1a1a0afc3c30282056445d8283013e113c06e815f15ca2bac5738d470c4215d46cf872d0945057e06e8c3d02be351e20c8417197d30f606e86ad997632e4356841b1b3d22ee0d680dd03f2015c153826b0d561b9c57288599a6e20d607e8744878706b406e81f900ae1a1c46686ab0506026c1ac835d1b8e015c0fc80dd035a2334355862f10b20f0c41a8883950a053451543c380ae07e406e81ad0d560f0c41ac6ef059e20d21e1c0dd07862a2238bc8bd01c21a5c48e8af7117605440a3815d15fa28d454c8db1008e00c464380f905061a1404d86a70df3062c08846d983f20a9c0188c8711761a0c3428afd1a4a35743538047045609ac137828301360d040c5870102221be407c830c8d570a9c03e826b1aa21b9c6a28d551b1a124c6cf43c38832057e3568d9e81c3038436c8bbd17ca30ec589815514ae03ec0ad8b53031a052c55d815f186e06b402080e311060a0c04f844f08b2309c207803d02261aac38b83c291070ab46e246d981c2038c02d808100d2220c5db8b0b02b62d340d680dd02aa057c0a58a4f18162ac40c680fb049e2e1c0fa803b181e30f460681d308fa03341648c110b5e0aa46ed86d91a3b1a9c0894c3d8ae2076c6be812e91070a9c45e81f91106056c57b8155029628d46a38a9901f209ac0d784a081c3038c02d808100d203845de8b1317ca30d402b82ad00f630e40ad815502be2d4c52b8c37035a037c68e4c3988ce30f40e98c38987b118c23480cd059230f230fc5af0b6230f46c38c2a81c3038c02d808100d2187c5db8b0b1812015c154807b01c22c0c0ad815502be) (ReplayFast.packedGroup 6 0x16bc3128a8a853b36741168d9f005a00d4018821101ce2e5c6ba829d013e069c5448a71083236ca108c3f5049608445cf8a4517560ebc20d8419174e2e9426d845907b10dae15d82ad073607143458d9d06d6118e3588b9686d736740e2839b01ce020415d869d1b3e118c06680610423092c5d084091755068e03688bd00d2151459181a30eb608441b58682842308444e4475b80da151403488bd0346272415681f907c61cb6135828915fa092c58d41a396461cb40d88af706d61a0c6ce822d15fa00c46ba81a314690dae15681f91a4a3574375836b04dd1cb6591872d15ee2c6c15681f90eb61d7434186891a4a357436786eb1b5a09ba3aecd9d04962bf23adc1f9031635d457e8d9d0d0a19e410ac03304291cb658d8b23055a36ec0a38a988dcb19242ab866a8c3727640c78b4288d311a44ff460b937e1d9451545458a8a06dc4644545917a01b415681f90a8a0f8c137833d11910f8e156807d00ae1b9c6a28d551ab236341168d9f0e42118c01a802f07ea0f8c2d58a0f1b6e28422a2c069117a01b446482ad03f201f402b833d10b209bc0c586e71a8a35d46aa8d591b1a36741168d9f0e42118c01a83f507c616ac5cf8db7174111a63b28a60818f092c5cc406d917a01a4063806d02e9119e305866681db11d42338b3d0c4a2cd2036c2ad03f201b405a80ed01ce03c407a88e51252266c0c781ad08d224344b98141062a23e419d80fb1af511a60d682bb055a07e403e805701fa35ec19d854506fe0e1418486e519de1a7c2348dca8a8b0e5c4b941d98576353c1848973072e0dfa036c2ad03f20764036848f921a25cc0afc141062a23e419d826f0dd234ac16b8147125101b64b982ad02be239416d8929031e01b4125893885b71aec0a885ec82bf0e5c07e81b505760ab40fc807d00ae123c49482db1af60cec0af826b05060bac6e4837f03a6267c3ad847508ce268c312899a85b70e5c24780fd036a0ab40fc82db0506334a247c1b50576071435d818b0d3a071404082bb08c60334007872c83b3076424782ad04a2186c2a247098b1e168a30dc18f16b5123e1288145091d1516036824d172d123e156837500da1aec2a243758322053c53041d9891e0dd40ec4315839e0aec1cb831506fd0dd6247837514ad18562fc85de86eb016c0e782bb0102033423182ad06ea06b40dc8b770ae21bec2438b7b16e62db42d987210dc21c342f9861b16f10dd602d81cf057602040668463072a1a720ecca5704a2020435f805b05760ab40fc807d00ae233c3ae8a9f106a074c57483751a861a8434f8d591b261c2436786eb04de09ac0ec81db06120cec141838b0ae60e041758c630cb6186431285f515d90dd60e98ae901920aec23a846715da318c312861506ea0a7c175475d84a2020435f805b05760ab40fc807d00ae2d6c41a80c903a6319c3ad875d08ea119c1358c6b18c60a0c31282eb06ea185241ac2ad00fa015c06684630d3a0e2c68d475d81fa1d7235fc1ad036a2a7a247c145091d1a7615681f900fa015c6a186a11ab2364c34e448f891e062c50e86bb838a0e6c15d82ad03f206d407e8d7b06760dfc1848d4e891f071415d815b15860ab40fc8057036a27fc02d807d0102358c066828308c63582063c8bd055a07e403e805700d2031c07680e701e203d448e897f12522394462899b067a063c35d8d7b04de20d40ed80011a8a1a3c6c6848f0121031e03480c702eb05d448e43c180ae1d2c35a8d0d0dd505d61288b1a818f22f403480c702ea0f0444f82ad00da09341288b968a8b093455243c181120ab40fc818f17aa24a45b1833d04de1b9c69b85ef027e2a7a0bac1f903a205d44bf87651b2e27820bac2ad00da05d41e041d181120ab40fc81d112fe17b419e826f0dce34dc2f7813d121907465258175855a07e419e826f0dce35640a282511bc61baa063c8bd055a07e403e805700d2031c46688c50d7e25fc4728929067a365c04086bb04de24340ed86e91a8a01746958d8d02ea118c2a2899f03a213dc066898f057a11cc4d146bf917a01a452581f90d7e365c07d8a1d04a22aaa50ec2511585233606388bd03f223344bf86bf1b2e03ec4f0c90d027a23e2466c0c7117a23345048d971439233606388bd00d2094446681a30387311c0fc86bf01f62982063c069117a031c0e189e11442295e12889fe944323140c582ad03f201f402b8d63050609ac6a28d8d1442292e1288c469443016c0408463019a07e4156818b1ac60a0c13586e71ab2010404e8d75144211641568251172e314401f84a2944328840e8825118ce119c6314a218dd609446f041c3818e062c45e82ad03f201f402b88cd12fe239419e81b7010209bc3738d451a6e36342f78463121a01740e148cd917a0ab40fc8069119a282419e826f0dce34dc2f78a1d828a26fa466c2ad03f2358c141826b0dce34dc0a28251188e17bc56140c7831622f403480c7119a278647288cf853e0b6a466c2ad03f223345048bd5067a09bc3738d370bde04fc4df48cd83162332462c1b7035a2d8a45dc6e7116734dc2f742db8316358c04d8929008a063447c40c780d20af406382ad03f201f402b82db03e622cc2bf88bb12fe268c4cf833d036e11d46af48bb80d20af406381f30afe05144668a09144228744df84750ea522ce03482bd00fa22cc46288cd12fe)))) (q (q (ReplayFast.packedGroup 6 0x44631e820100561644113410b83760c2c09640db899e153c29c40c7820207040cc8180815f06040c2810b0a7102ae3488d451a9102a606584c0814b0d4c04d406d8b3a0dc2035c5b50b7618f2034c5570b05001603488bd000a02a4052806d12b2035c06d80d1169a30244f580c7161601ac5c3824b17e101ae5278031010207d405582bb038a1d1c6008c0f081216c40358d0f1bb502ae0fa8bf7015602bc55840ab861617bc359822a80db01a403680a5800a029c05488bd00d202ac06b80db01a2029457b8b35139204440638a3482230204018811105760e6c0e287471a162cb4341806b08122cea088cb23019e2a640a38b1a819f0c2c07c86dd0dd5029600280ab01a2035c05488bd00d202944e98db5136e033c50481c507360aec0188d0b0d0601ac4ff8a1f0836057450d40cf83f20cf413786e71a6e17bc305814708d1029600280ab01b6035c05380a9117a01a40528111018e2dcc5ad814104962a7c5a180fd0066069c0674111814a001405580d7117a07e40548069018e2d8c19e826f0dce34dc2f78a9f02822d6a063c29f1acd029600280ab117a01a405280db01ae029c05480c7147e2dcc5ad803101f607e4067818b1af60cec18a88b9153d033e15d839716f2033c03584770d062a7c0e78d0a819f0204209840916d22db43718746818f036c05380a9018e298463182bb038a02a41cd8d0b006203ec35280630df207141cd82bb0102033c0f9858102ce0854252829f0141031e1cd82bb038a342c34180810496031c07d803100d604443a3815f02ba2e9c2038ba0834731ec1ec415f857607143a3815d038a0e6c15d81f906560dfc19d826f0eae1b9c6ac87210ebe0f8420d8ca48223051c0e2839b057607e45728d4f0612070c1bf40c7838a0aec5418a450e8e00cc53b806b080e057454240a5800a02ac06d80d7117a07e405280a900ae031c5b18a3f16e60cf407d803104de1b9c6aa8d590cea0e9c035872107ea0f842d5817516d9031e00280ab01b6029405488bd00d2057c0638a6101f600c462381f900ae0cf413786e71aaa356433a806b0e420e9c1fa83e10b5605d462c40c7828e02a406d815f014a044407d803103462b2c06380a7191206ac0248c77082611da0d5c1a50152033c04d82830945068e0fc8057067a09bc3738d551a6e356433a806b0bde1c841d383f507c216ac56c817588f60fca088ca69022228aa0afc1f919060cf413786e71a6e17bc572814718c502ae0348175000a22f403481a30156057c0d588e501a624a44b9814105b624320d5c251029e06aa0e8c4c709b9057e055889f053e360a055c1f9015202ac0af85ed11ca034c49486bb091d057e128815f035727fc0698b5a82bf09440a289ff06ea1aec56140ab814e02a40d588f903a208444b980a9014e074449480df133603ec0fc8d7b06760aec1cb815f121a0f0418483810cb6334405580a9019e1b9c3a6826b05060bac30c86251b4107464b981c501f6051c48681f903b2070e19d84a104dd06ae06780a90356094404082bb03f2070c0e7821516b6037c63181330e8e0a74141826b0e7a1b9c3748d591a561bac18482e106fe0cec16b81d0853b010415d809f094e0e5417541d1951616cc53b41c3814a02ac05380a9019e2d6c06f8c63049a2e5c56a8ac3057607e407e8d4f1af62984184833b0076070c373874d04d60a0c1ca838105d6196c30c86250bea31aa0e1c1f900ae356433a8721074e16ac21186f08357069414f8d628347068c45e8005015201a40e18973028206aa0e1c251188e07e4054833d04de1b9c6ac86eb027e37820d1c8bd00d2001405481a3038622f40fc8069000a02a40d1825112fe0c7c47c41ab83f225fc486833d0bde35bc13741a383562b540d58973031607440a281f9034627fc6b1828304d61b9c62388b3158506ae0d58251042323e40c689288357051c12881a392fe2434088c30b1a9d03b63018666800b001446040ad8c621952036c25117e1001645e806900da068c00280ad139200bc15681f9045a1a0c6ae872c815b001458d80e705760ab41cb824b15fa367405686830356342a056c2bb055a01f402b8d151b3a0a0c34182eb0e46342c07681d31671001608881b9035a06ac15d82ad03f2001405686bf13a62ddc017822d0d0634946ae86eb0e4209bc184833b071219945bd85b309ee2db2056c005042204440d582bb055a0e6c1b540058422044414e846301ce02040dc81ad015a06ac15d82ad0d7e2ddc02e82150ae21bec2438b7b16e62db42d98403000a1c8214ec1ad03560aec1568d9d0d06342c1cd8b5a842304440da81ab05760ab41cb8d0b0d0636741168d9f005a00d40178031042218844df411182220a74463436b9a161a0c6d7429d83f20ab41f1826f06760aec1cb8315053a092c0fc82ad07c609ac1c1807d00ae0dac34186890e46342c36781d31686186c552868b17510e0e0198289137e34c44e9436b9b3a08b401789d8853b0c541cb82bb055a0714685837f04961a0c1848d9d1a9e2a92088c36b0222231a10ac05d039e0332088c29d0d0634943758309055a1c840fc8d5d04d60a0c137833b0d0a19e4353805700fa1c8c073808105760e5c175837f049603041c18545006204440c682151685044607d8110842b07e410a4383834e0e0a345c1db01fa2eb22a2ca890da2) (ReplayFast.packedGroup 6 0x18402e890b035e03e402f8947018a030c06086f9056a0ab415982a91332255c4be89630cca0e5c2b583850a560d241ef891a8ea7016c030807f00f6263c48d85371419191624e86450ee61fd2322c4030802124424b849f091a0314060805f00b626bc4bd8a2b129a19142b58627141a1994490875313051916200840300b60ffc4d68159120228ac4d78a4b02ba1912525c1af0a5603e41ef812f12421abc29b872514962682504c64714111f4e2d987d2949f370c2184a4b875a10c2522c1b51a3128360608019141a060a51fc0c30182374251dc649144128d6030805b12e210044bd4a3180c2016c480840111ed0cb619686dc9457018402e805b12221004485464580c2016c4968401124d0ca632283290ca926be030805b135e32d420c8994935f100c20089ae943b0314060806100ba28742b54a2180c201742638502943b133c28147138e261daa507c2cd04ad06a60d48a0d86a60622504c06100be17fc2e3475b8c7e19523a7c03507fa1d3a39ec06100be1c362c685c48dc307d415a8dda8d8333b41f9469589120fca2f1c5950bc505c61d884448013192c3344003867a0a1c00181710002002437040038d8234ac6c9869504d2000c04746e1854e1d6a2f9c4d1077a18f2117c2ad045d0f7e0da80fd031a0f7a168c5b300fe173c0fc87591bb61cf437082d10e1a17ca4f2c19f0da1278628c858293b312142eb83bd088d230628687b711aa04f446047358e721cd24ebc63f0ca5274e2ff86470ccd273e26385238ca218f2103c523040d272632583730cd526fe26785390d66141a4dbc1c50e5926ce2c685a28d1716942d1804f0d15267e1b4838e9253012405146df810e021436f48af87de1712278c4f1133e1ec23bac087010a22ba278c99f1366021c04289290f22098c1c487d90eea05bc27849b3933e1f5a1e5c6470795268e14589e4933f0ccc32b46598c6e141a28dc51b0cb124e604380830a79231632086549183131c2ab86490a0122f62fb86289153088c2d248a3843e0a8a3dbc50d0a891e8e506828917391c06144828513e51b8e4eb8287171919fe0438081096211722a0c0870106154c29e4389810e020c1c444f186b21e021c4c4c90a7d0cde1318b0682871c0419988c509e2050c05d87010cae1e043d380bd066e0e242a0867f0fb10cde19b86570f02020404188c1162e04f445e4337866e1b8c3c0470189e2050c05d80bd06fe1c0437183390f011c0632b87810102020c45188b10fae1e740c8812511511b8e0a381410e0113c646284f10dc61dce28f8ce88dc71e9c1b287be89e30d8c46286e309d6147c278866b0f6d1b8e46288cf0f46050c3b9816f010e021437183570f221dd413189298fe622be24a87e28eeb021404188ae8e071ce438147738ee61e041b2851f0dc61dd23dbc7a706da1fe23d1c7d90f46147c1b28659066e1eda137c46b04dd23362c6863c8a83021c04184cf0ac21502464c087010a1852460c08101062302380c08101062324380467f825619fa464c8c9147606444e74701919a2bca33fc16f068219fc380491d89861172467c0870106379a0a4c02f00ce36143a041438176233c0a188c5017a0d7c1ac835d06fe0522467c0810106051c0a081a88293021c0408011010a19643d387bf0f220d945f689fb04c60a243f98dc71729050e0408083028605240d448c5919e231246ac5570b09233e19c87b0919b28c40c989c4919306340c789b2918f06444ea48c58f62195e321851f0cad230658b89fb0322297245ec9fb031e2d5a45cca63163a064450046a18412082c31e466f8d420d7c04e405780ae07d433748b388de0eb42d983e8915701fc2368722913f035406e88d4910703c442cc1c5019920d607881c701991da615b829103fa09e23a6cb6f18fe30b43b481c50e991da61d18399183d1d9602e87648a2f190c28b476580c213fa3afc4890ccd1d765708ae30b5e2aa2273c4e70772199c2da83f28eb70a1c0478d771afd1d5e0da80fd02e1145e28b86528e9b0aec1bf474781a200bc18f857f097e062c455473b807a044a396c08505820332390c0d904591c661d586730d091c2e388838e8df3015468b46bd836a334435e817083bf0a9c16981df1afd1ace24086b2826306bc69a81308de3143428a83d88dd71cec3b446e3866a196236ec6450ca91b4608081808d7f0f342d146bb89921372359c3b707e51a86074809e8d170ec41ec46878c621692310c6390b4d186e26484de8c17088c18345f5827217b632885068b77194418d457185ce18a21d9c6370b4a168c02783b307b1157e10c802a8a8b131c26f44a385da0c1a250c3d30b4d123e3288139063511de2c785da88d310fc29c44638b22168a211c6510272144c28043e78b2600aa1f1c2c107090f862c9859100550f062648538874f05e41cdc4cf0a750e5630280cc87070b2430843758b1e16920cbc1d7032d0dc603f846f0e450dbe04080e501990dae024809c862b112422683b108c106fe0df81b5062906fe0df8a95037a2c9a0dfc1bb036e06fc54e431f81e6220a18ac1b9036e2b3a137c3ad081209ba16dc1c701e6374a14ec2ab071a1a84385836e84df0f9c135c71900cd08561fe840718510846020809c83b30af4312847f0c21070e2af81ab899e14e20d3c1c9020e06020ccc6490cd1057e047868703b5)) (q (ReplayFast.packedGroup 6 0x2cc06284c1003a003c1ec80790afe017402d8051122224b40d780d307f218944d882b508e616cc00543f980b615fc49680d3018200644b4811f0a9e060c66b87d287d3018402d899707f22632005c6f9000e002c1f4430380c2016c4c9877f00b602cc1fa80c509821b5c473801d001e0f6c4d683030afe016c49580d300ba243c0d780c10f2e0a0c1a889e5123e063c0af8039043e24ea3cbc05f00b6252c03089930b6215fc49587dd0cfa18942e187968fbb017c02d894b00c2264c2d880c300360b3431487dd050e256c13c827b068e0d4c2fb891f031e1dea3eec7530f191b5e059800f0cdd0efe0a9806100b60efc36b877f13251b5e1df806100b61b5c4c3840f132d1b5e02d83f9080a26321dfc57509d2054c3b2857f01820064007801b08a611641818333077e092c33e87dd02520f4c113829706a2279436b47dd8186006c1af819f06a609e436bc05b113e030c060805f00ba0cac1bf89150fa6243c4a5892b11ce247c4ad890513010efe274857502a61d94227845308b20ccc258857f0186030405987dd077e279433e82eb0526030c060805f00b60144195837f122a1fb44a5892b133a239c49d891f0dae260248ac06100be017402d890b128e249c471891b12ae25f4482c18f1b2d1fb602f805b00a210144a6892d134223a449e892113061b5e15986d68cfb018402d867c877f030c059835105d60efa3eec05f00b6283a36bc07f08d61b5a3e9c05f00ba016c2028911129a24b44d08921055206bc03f846b1a3119f64b48963080a259a1dfc06100be017402d805112c62504491890512ca23740d7807f08d6034c0988961068a0d0c48a8951055a34620a9c57509d2016c0a983bf0af605644bc43bf89d2054c1df87dd00b6100433e43bf82a613a4030805b02b225c20a9c57509d2054c1fe8413081a0efc03087d30af632d23e9c06102b21f4a0a9c57509d201840a9857b02b21fb462d88ff881231ba3f6c06108061fd20a9c7ed02b2054c5af47ed80c21fb40ac8c5e8fdb0fd42018409198e143465080d7003a003c1ec844f08b205643228b1f0ad6280a2bac0350ae91f7602d815912f51ee64bd83fb12dd1dfe4c583fb13591cf62098cb08afb15f420b8419196115f6654841b195513a6030805b09d223dc2be8a790e1f106453f457d89d200d402d806111ee29f453f841b14f615ec2bac7730fb913a601a83f5018a02cc02f805d09d2100c1fe8409080e2a3c5468a7514ca29345178a910af61db426184bf089e114c22c8a89137611ac3dc802f01a21f6c2d9870f152515ae0c7857489d31dcc02d88ff006a1f7402e805b09d214640b144e98afa15fc47e83ff11f500d62b680350ad6292c02d88fd00be23c447f806111ee1dcc1fa801d001e144c274890107f616c447a83dd0e7a1fb2003c71f0e3a33bc6a18007025d15ae2b68773018a0304030805d0a121f5427f8a3b0ad61dfc30d4a4b8ee61dfa4c4c3fb13111dfe3bf87d4945716342d246d780721b5a50ec6370c62140a4e8c05b04ad19f60ac897487bf0acc6dd40358cfa00d43b983df02b21f543268a2087bf19f401a839700c227441ef841b143a05640a88b6e943b056406b841308360fd43b980c5016601846498ca9097e113c22c8a15005e08b434286910122062c00c800f0efe0cbc094477f824a1e6a1efc3f50ee6031406080b300c200646558cb5097e0f7c28484110faa325451d84d9023e0544229856b0efe2dc429f81d703020d343de49d18cfa00d41fe8409080e27440ac8c9c93a3101c204867d006a05644e8815116f92746203877307ea00d433e8159081203140598397198612fc22c8a2501a2114c65f846b00fe017c5ef8cc900ba274402887ed0b6604c46668c8d0cca28743288a3e93a30564578467d806a0e5c1fa8773018a02cc02f867d07fa10242038a8d149a2a4453a84c3097e114c22c844f151226ec03f846b005e03443dc89d1152616cc3f649d1951e0174517805f149a1c3e3128a5b05521c3c0ae8a428e1f01440d7870e8f730eb423580c5018216ac504856b0a56293c1f4467d806a0e5c1fa8773018a02cc0308a7914fa29fc26184bf0836104c2278a7b14de114c22c8a77136a00bc06885c71502189452a80c100c20574199832b147a1ef46a5838d14cd171e03f806114fe0174514805f149201442f282b50b5e11bc2e1857102ba1ee451e81d7035e19f22e1c5c70c62170a01ac061006a271e52f840914c900d601a815300c226be4d7841b080e318201ac05d00b600d40b449af98ba10246394995932a104c1fe8c60932b313c2048c568fa7316c1fe8c52806b0e5c1fa8513006a102463783f5018a02cc261840907fa017c02d801d001e315c1ee8753178a096c31287d318e900d606280b300c2017462d8ac116b212fc06b8645163203f43a28cef0d1208b4017803513fa1164627464581820064007819f13ca0d3c094439780c2016c322839712e21fd620c8c608aeb00bc69f8090893f127c57a819113a1127e0c9818d138d0e5e1cb8645093e15d420c841700c201745708cb114fe057401880f91a5a2dc23a9c64d0e7915d61cb8419082e19141ef413186160acc09843df80c2056465843978c8a1dcc030805b072e14242ba87d5124e05442a243978c8a016c03089950ea6124424f899302b2057447b892700b6) (q (ReplayFast.packedGroup 6 0x44a0a9c0c1003206741a28180815f016c030805d121606bc07c805f128e030c0608051015e076c36686cb1a6e348c3a5810b061225f41c9837f06760d1416b891a815f018402d819311c60304059806100b60064007818b031a19f404d400b8c6e1382000c00b0002018402d80af0f7225c2057c00b02a6018402d80af02b223da1dfc2870512258c1258936861b19342e240af82a6000400580ae853b10044c4421587ee2632057c0af00b60fec0ac88f4815f016c0ac8900801702bc209800b0002054c030899500c2056453f4213861a08b2098cc9108323252057c0610002002c627815302b229ba005c00100c226540a9800107fa10240ac8a74800f152c39486b68003054c1fa80c501660074007821500020f6426d800b080610240038a8c8017016c1fa801d001e0f6426d80c5016628c447d80078de212fa000c00702a60564227800b042a11c400381530a86030c06080b300be01441df83ff081e06f414e8409151a293422984590962160454489bb148601fc0688213000204c451c8a5b14da0d141ce82eb06be02ba14ec1bd0ada113c23880c50186017c02d805111f623c414e890108a6116425885810b6223e446988ef0ea20eb4069871b0e3e1c7439286f31a8610cc2a682b50b9a196c3098902881f016c02e88eb081228ba1ffc3bf001608541fa83ff08120ffc2278471018a02cc02f805d00a22a345268a2f08a6116426181bd151226ec03f83ad081e22cc54986250002296a207c0d100fe017c52680c300a2006c38d871d0e4a1a446a184330e820ab42e6828304f6294a1ffc05b089e11c402f805111f623c422988f9075a24042d887510e361c94218852b0a5a283447643bf842a016c201840112010a7603c807f11a6115c47c421580c2016c10a829d14f21c3c47b43038d461ca42a5429d800e05640a94215800e054c00583f5042a05640308581003a003c51e829d0a420f62168c35303050a7602d806111ee017451480d7037a15b42a180c1089e114c22c84b114ee26d403f846d005e084c519829d015e062c34b429d80b6018447b80d700ba28a402f8a49018602cc028833b069a0d441a282eb14ce2954185829c842b0fd4030800702a6002c06280b300ba12fc2298159145229dc0de846d0a26018406280b3097e056422c89b508a629dc00e800f07ba016c03088f701a200bc03c805d1452017c52480c5016612fc22784c300a21d4c0008a550c4a29fc54085af0b8e1f6a003c3f50016018400e800f042a0b441ec8453000e297c322806118b2150c58c853d0a5a1f3a003c21507ea0b4402d800b000e23cc02d801d001e0f642298973089e25ec1d6805b00be250c23880510b621d4438d8725086214b43228916800f002c238821507ea007400782d107b211642298153018a02cc02f805d00a210246348ac7178a281403f81bd01a21464261800700023072003c05f178a0174563801d001e0f642298c6900a2189463a82b5000e22ca168c05b02a6018426d89c711e5085602d821505a223fc4ba42d1842a100c51a421580b601844b887f518b5084e06b856a82a7002c2a187648003036415487230df21a0c000822c806b00d4649841b192900d6208873c801700d4274857502a6002c10984030812101c10a8cc3080e10240308303135e030c06080b300be01741ce824b17622df45ef8af10066035c0d7822d0d061a2469286cf03b60b441758625199a16cc37042d186a20a7c4f28a25031e2d0210ac00b0426101c20184e90aea054c10a8c6d02a2162a10ac4e90aea054c0058213080e0ff406180c100be0174181858505a22dac62a8ad71792085406b81af0e860aa46dd830918f228fc1c9837f0cca0d141a18c9f16562ffc23985b300f607e43ac42d189d215d40a9800b0426101c18185850812030c060806100be01744d78b7d17be2bc462080d7035e1d0c1548dbb0612323451f839306fe154c332834319ae333460a8cbf08e60b42181c57f02a231c2109c153001601842be857502a6002c18180c100c2017c02e857f077e317456e8bcf16de035c0d78cb1042630b415487431b760c2463f83931a9618a42e18cb30b5e18743f4421380c20e741258ba30066018402f8bcf018602cc11686830d0a349433c821305d6189465985af0dc1084e0fa828304250efe0a9800b00c226bc005841b082215d40a983030afe018402e8b7115c2325406b81af06560ffc6408a3f077e154c66b8ca487ff01740308ae1035e035c02f83df17a10efe02f806117a2030c060839306fe352c1a18cb7180a11bc2e7869c86070184657841b1969067e0dd8dba8017054c030805b001610544cb806100b610544d6806100b610541ff89a6801715d40a9876500ba016c2bf81690aea13a40a987650afe00d41fa80c5018202cc030805f00b6007400c800f077e1304181800b080a103c4a38927130e1b5c1ec83db11c6067c31285c3133216bc3e5811f0ef602340c7878d0cfb246c1fcc3510301067e02d80610afe249c02f894700ba242c06080190c5219f41f48333043e0fe448d819f03020d1c1a28957065625f4143830b0f050fe6069805b00c2017448581af00be251c06180c1031e076c36686cb1a6e348c2f7875712fa0cec6d443e980be2742005c00b00b61b5c474400b80be016c4a6830300c2016c1f4899707ea) (ReplayFast.packedGroup 6 0x10cc0fa89530b9a24d413d82830522024c06a895e813f019402d800100ba00f4483401d806e01e407c81af014e034c349868f1a6e19d439182290259003e000810f07ea0314059801d001e12fc3db83d8812302cc00784590cdd019601a83f5018a02cc03084030812019406880d7132a26bc6378a0516c211642c084be80cb0004018822d006a1024201800100620fd406280c30166018402f805d00a2006c34186850e2a1a444ca89af178a2b1c63780df0b0203e425f844f08a611646348a0508d60eb4219809303361734141827b17e500f607c812e806b018401e8035132a027c01e800100c200d4032803107ea031406080b30032318420c8c5b0b0212fc227845913fa034411686850d2202440c5819119c22c64052c34d0301027e01e8061135e00d6032803d0002018404f8131006a30b420d8c30806b04c401a8065000200f408980610166003c052866f0af9044e0ae80f901b2043c1fa80c5018202cc030805f00a215f40cf81a10226106c5e88ca50552321c34186851a5e1a440858c8107321d1c0ce8cb48227036406280c10166018402f8051179e044c65182a9190e0e6434186850d221d1c0ce8cae83430074007845319ae186c1ec419f942e106c50a419d837a22aa0aec06100ba2b7420d8ae082630574032403580ca00f4030815d0069044e06c806100be017456e8bcf18fe033e154819e815f04c420684131955027e030810f07ea0074007809f02ba00d41ec83db09be18dc12585a4813f0e8c04f82cd03aa018406180c10166017c02e801902ba15f408981f3063e12c466f829306a20cac0c0837f015e06fc20d8bd115c230140678c8082270d7c0c580610746027c16681d50186030402f805d003606741a9832b04f20dfc057841b17a22b846028b331b2e3202057c06100be017456e8a150e9a2f3c068808e813f018404f815d014b15f422c8034813f02cc007809d06be027a047c1bb07bd01960328061116d019604780650a32162a032c08f01be029401e800101ae00c406180c100c2017c02e8051045a1a0c69786b9015e2f3456d8b2f0e9606343ab80650bde0c2419d838b06fe31f2057c295065e1e52052c03d00c202bc0528a130832285a06fc001021e017402d8160814b00040c980af014a06bc01e80d700620304030805f0032037c14a8bcd022606041a38345180631f41568dba8227017c0308bcd035e035c06180c100360d4c1af835904f2300c1568dbb1a26187c63e40df835e035c10940a58002018402e8ac115b626f414a80a4815f03040598019001e06841fc809a814b030c030805d0036064c3bc835306be09e43c58aaf050e0a2455c824b1545023e1fa80c501860304059806100be017400c801b011e06bc0d681b103662b0454b8ac915be28341c983450a6e0e140c08ad90cca154c1af8ae3098609e42ef8aaf0b9e28243ae87e4811f02941fa80c50166023c25f844f007a000406b803100c2017411686830d0a34bc34880a7022626f2052c0c501660fd404784c3097e00f400080d700620184061805d001e006c22c8455045a1a0c3428d2f015e0a84052827901be2b4c089c0f90e89037e018806100be0174028841317a22b846528c0501f20d22057c0d700c2030c0598051001e006c1f482e30c4a029413c80af01be044c1b88c8f08263292089cc97082632da06fc2b5055a301a057c06100be01745548bcb176a2dfc5e9807f056211bc3aa408f807a000406b8031011e34cc366408f8ada00f400080d70182018402f805d0032076c0c58193011e277c24f89bd03020d141a38a07019e27a2047c18b0166003c04e845908aa02cc0c5800f0136063406b80310182018402f805d00a2006414c82a106a206045968afb16122ca45808a970756367407c819b0d0900f6030805b0002030c059800f12e2023c493803d01be264405780d301ba238c4b1839d053e19bc25882ea815f15b405740df8ada037c057403d80b6018402e890b000225c40478927035e03e40978d370d9a1ad437b86af07ea00f44c880df052a076c0c581930226238a14ac573072d044e06f805b00c2017448581af01f204bc35a86f719de017c4a380b300a2003c04d82830226255c16a8295093a124c4b1876d05521a7a089c0df00b6018402e890b035e03e40978d370d9a1abc6a2805f128e030400c807d055a07e437c8d7f09220cec0ed8181031a246a01ec05b00c2249c06280b3097e130c30c8113077e00dc01e88e308b2261a1dfc44f0d22016c030805d121603e402f894700a2029c4718459130e115416a898f12ae0d261d5819a85ab02cc007809b0506017c030805b128e0a544b182a901ba0b52053c193014d044e22786a70d22016c030805d1216249c07c818b0226238c22c873b130d066e03e81f90ce5044e01b80a781a60242047c06100b6023c0ae8992811f016c030805d0a12043c060801907f6023c47180a71236060c0cd8162814f016c030810f07f6023c47185090166003c053809b022615143e7816f06a21eaa089c5450eed029e02d806100ba023c4718509021e06940b1408f80b6018402e890b01f2023c48d81b50daa0fda047c03700b6018402e890b01f2017c4a380c10032060c0c4818b02261a943548d2f0d26042c097897d014e0d2404783bf12ad0fee284861b0ee61f521fbc0370322))))) (q (q (q (ReplayFast.packedGroup 6 0x137a1cac60307290af615e883489d3148427445538aa6161a398c58d11511c8e03a81390a3a059a1efc91f164a2c141ef8a9a8def0d7437b47218102021c22f471f8106021c29f43218636090419043978d060e5a38ec083010e02ec6f489388e3704e42ba87158c7616ea2bbc3d50aed1c3e2c883c90b45000e06a80028e0316a42d2859107b11bee1eb85768df318e4318831a8def33ec41446f1863a0c6c11b83848dc70cac33846e18a86161236dc1d307091b5e1d786828dab193c2e240ab8156363230fc6510c3d0a36131828c8da3153c1cd45d5885a17522fbc5f70bb918ae5f089a3170502e605c862a85230a445f189e705162e12353c0870d4d1b163418523899e148a064c58f145617dc3b485dc816b02d406446bd83fa09fa35cc1cb03111aa667985a28d4f0ec401546a5855a111234ec3bb08891a6631b85a68d2f0b2430b4693962a0e3457c4487890e0fca1c7c367071d19e609a81628cbb197433c468f8e62174a1cbc651072d1a1617782f100551a0e17a8682886b017c0618434817302dc05c86168d070bdc015467d982a323419e8b408cf321141b6883e8ceb194426982f70c7919ce3288d048ce304e418b466f92ee0314500466d9896306c1c68b5c8cbb0da41b3883c8ba3040c082863c886b01740608385062d0c5622e8315086a33aa2e0c64d0b8112ce2ab89d2894b12cc25280cc8a63174439a85308b2f193431e80df8b2e037a32dc217044200aa329c5ff13a618a437d86268c8b190c28886528c470cc43ad40c9819212fa268c4d10829112624184488c3f134431e461d8906111a306c64d115d16ce695800c8b3304e43b143e9885a0fa22bbc2250b51149e09e8cda898b020404380b1017e247224fc4c708290bee17c82fb00550de61d88446868b0be42c9863c832b090432a41798b261634360411182f206540888379106d0ace0eb857682f305e40ca849f105d081e23c849082f30444264853b02f219241a24179840e06540888179086e0acc41744938a26186a159c4c907a60d444d984e108c2011404d80b701ce185c3154207856604420cac207022206541bcc493089a0eec1d8852709b9081e08884c9032a081c2198378840f04440ca82070a221312103c111032a132410386b306f10fde2d9862686f314441fb4195832a0de441844e38c9e166431e42b38a26109a0cac34d1062127c4188111099214ec0b6817908560f4c27089b3021e20843fe883306a2183441681950d8a1ce427185d110761794159460f8b2608642d2460d8962161c6b384608437164c10d85a48bdf193431e420d846a1664106404f8992013c02584e0822304441bc88268bab17c427187490cbd172631a85c48b8f0bcc1a543a788f20e9a2afc04f07b913f62f8865c874f12c42244379855a124c226434982fa0de429d86330cd50d161a2866a856719b43338633068a14ea088c111074e1fea088c827010e0d4427e847306920acc21d83e70abe114c2d186370c7218c411281108abf0acc1f3818b0c5e35d42af846087cf16a42d283d507cd16fe6c5862e8b67363c317434986a60d222bec237062d0d261e684af08c2168c6b18639069201842be455f87aa157a260c58d0c9e13022bec3cd08c2168c2d486370c62011c08845758ca204e428045738962161a28fc51f098915ae31d834a8a670ba46e744fd893e209a274c1f10b09127e156849e89cf193446644e38be21742261c485019907260e4827a898308e42e244ad877a167a24fc447092711e4242862689230ab4223439388f20e4a239c4d702fe14ea238c479088d115e1bb864b0cd510ce1db8481088d109e229847909ba132c264844c883304f427f44158c9218f2063c0c70b09104e00087c4881f00043da440d83960e121ffc4d100550fee258858287f30da432f43f78c8613f21f4c5d50e6a14ca156c3bd07d1072615b82ac820f0724083818287d30ec42d143bf895a160a1d1c5f308990e762c686410b7d0e6601582fb072f134c31e4393890a18b21b8c36710990d2625783cd084d0d0e0e080cc863f087c2d442d5843e169215ac2c30c550ace00087c0832b075c0ca42ad858618a2101c203057e0a02154c63f0cd50a760e081f280070aac001429589da139a0afc0d302bd0a4638086e284d3035c0ed419d8c720672096c48d025908be204829c845b0aec441422b81fa1af2114c2af04d1084e1b48660838f071c18f4035858200d2108c2bf0ce107ee28781d0837b0b0c066417982f2042a0d9c54f0a2a160a0d0c3730011067e28e84fe833b0d2c1a886da833718ec18e419381d202820c8c1f9045d05762b0839a82a7012c094413198d231d42e78bf2801f003c4638af8825f1724443412d880602ba062c02f0189044e0fa82b30455038e07182108217132429d40f9839a1b4206fc5990055032e1018622818b03446a040a78b3610f42ed409f80621c82049c1fb0479024630680cb0c1d0196024809a80a301ec07e81b51a4100d61a18698803b138c31e40018002006e19c832f0f35003e0c9818d1395000602d8065000228d44ba400180b6019401a87b90002016c02e8065120e03e402f8943006a014404888df006e003c227845312e611ac1d6801d124a006c357810b013e25b40da8153122d006e03c805f00b6250c061805100361c9434886730336) (ReplayFast.packedGroup 6 0x9341ce82630f62171c3d486970ff21de42f888cd0b6226620cec8d3003a0cb4045819505c61e443fd87f30fde16942d486370e3e1f6413287cd085a0674131830d0f6109961e987d6833b021c0428959048e1eca0cac32d017a02c4175817386b61e72056cbb30b622fba045c01d0982234a00ec8d3003a022c056824d145502b62c682d5032a0d340568a2b047e05ca0cac58d032a0b5427841958b1a02f405d837f05aa02b605e80b105d628ac1e5824b032a1e9c3df88a90ff1022e00e88d30ff602f40408085004208f404580ad113e0a442e482a9033a092c19d8265073a15ec14487850f0e16843c4457b926e16c4497439d92ae16c449f433b8b9202143d687a50f761f9c3c7826306ca2552154c0ad05221724469801d01161fec05f80bd0c2e0aa42bd839c861b0d3c3ce419d91a6007404580bd004208f43ad87ef128616c44b840ad91a6007404587fb017e02f405d835705aa0b8c318861106a20dfc33482a906761eea045c08b06ae0b54128863106a20c32045c0bd004208f41268251011602b41a787a70f621fbc2e484f1033a1efa045c89f0b4a18e4318808b061b195405e80bb06fe008411e87a70f7e1ec43f7819d86ca1e2a045c0bd01760214041834b01160e1a00ec01d033a0a461a782678ee61e72132c8e30b6223620cec0bd0176236a0b9c0bd01761c343238dbc81171d6c3ce403f81020214441803f11ae0a1446e403f850e0a24499401d91a61fec043808100ee0214041889f052200743b887a70fe61efc2d7819d02861ec4186836512322554470897f12c22424132826304ce035423583ad036a03f401f869f1a4210b4695808b02e506763fd8081010a0d440ce8791145609044a988df050e257a2d7c0bd00421fbc11e85ae8b430c341b285b1128900764698291003a065405e8021047a16842d7c89d0b62226a2d0c7ad069e1e62154c0bd11a61fec05f8617004208f415485ae867702f405f86170fd61fc43d287e70bd20da44c2401d91a60a4419d801d061a06542bdc8d30ff622dc15487e6861b02140418957108a246a154c5b10f3d06562c686410b8a0654515401d99f20aa43ad89d70c7e0cec3fd80bf017a02c400f8021015a0bf418682410e1a1844317857b003a16843908bd9097d0c3605e802104ae08f42db801c85231dcc05e8021052208f41218a2a8523227c3d382910fde163418642918f7e021404188eb05220d943d8834b0c721692475c2230f39228e0408085114523a65df85b118650a4604080850f16093c14848db86fe0d5c2e4c0bd01761722469c7730fc51726278837e85230a8c1488790833b170c0428083069606742e4462b848618aa3d9c087010a30042d88bb68f53021404183770b8d1e7e05e8021047a02fc05d8085010624fc48988d30c2e231c31c8dbd128a227c1a5833d0f521e7c1b487b291a702f4010823d010e252404288cd129e16b42ef87e6918f021c04285e0916f050c05e8021047a02fc04285cd0c2e22dc46388cd0b621e943f8836d0f59233649f85cf129d231e4aa85cf130922de05e8021047a021c4bf890d12921de418587a49167063c0ed48af810a254a455c89f0f7d22a61b4896c913f0d5c1a684f09107236c498828b12a1211619e897c8b5f26642d78946873b1fec0428957010e263c4cc85cf0fe60e743f3483d895e0f3423085a91aea35aa417c23905c60cac12a400b87a6002c25047578a7e1d5c29c4551886e154429c47fb810a021c24a45158ac235e222cc51500d10dae22c836a837706ec01e47f583ce15642c247ed8ace03b23f4c6050c511c8e1958722857b0af431346018c021cd23f2c6010c511f760f7858a8a6310b429846958a0e140428786948fb72f14563830b18990eee1dd853508991f5629f80f90a711f4e06c8d9c8147011405147cf87a613721cbc39700550af624582bc8f9719242b4866a8f8b014c02a805912151f0602980d9054e1a7a3b1c7631b391ee626387b58ca204e428147ab82821512211c4c708451e5e3db850d009a13723cac36d067d17de2ca85f68f1b021416187348f1731142d88bc08f070344033477f81221844245866a85030b0c14047138e26267a3bdc58301e616123bcc779179616b45ed47798b6216bc6534777937228dc0c78a408deb0b2430946cf8d9e1bd23b6c6a104f11a6e350869a8ec73694169475d840a0f7a202c75d080e1014490475d923e10245a04759805e019a1bcc47906f11d5e0e681808eab01f403d89c283bf07dc14281de8ea710fc29f4751858e024a3a6c3310cad02b61988223015a16923a5c32f0446183c66e85a5060e0ed4026811700551c9e31b853b0a7e0ef430e46c38c92199c2b0844589061112351c63b0c6a14021c9c3930bf6176a340c2e7145618bc31485a508fe163c30b82c7066609520cbc19706ca1a0436141ab8ac206aa04ac1c1030100fe1d6846b00b201fc0da86a31b1a1c9c6a28691086235fc0b78094801b0eac01f800c8e93071468f42bf810a0afc06643e588d60eb41f2427d84fa09e410585da88ab03a423c8455013a005c22247478b1e17723a2c5f90c511d0e2fc85dc871f084c389838e8e831dcc3cd473d86560c5a37fc3fd19310d0637f83408cf717e423b411383ea19ec089473b80f629121ecc04d07b11ce62ae85868e6b03cc6b246038a42)) (q (ReplayFast.packedGroup 6 0xffe0e281f3016e0dfa082c10507fd0986197812509be18ec26584cd04c10cfe2e98703067d123e080818288fb04040e0818288b30394022c045013909fe2fc8198825f219c097888a814f00a413c827f0586029a226c59d073910762fc866888370b7c3f444038bfa1ab2192c2ed064a048418340438096010c0b343f985da0c94339435988c211741d8844c850f021c02f82c709850a1614389f713ba0a144f740a586b202921e1c4c70f9d0eee2898544875b089435385a2873b10fc2f0430b88b6117c145c0e901350a26164885882270c2c0894287850e2fa41448b90850f0a2c1438b888717163c2d3414d829a08f21bcc53b08990dc6331863c867716e42de863c866f01f41578d428663120c1dd432988a60de218dc0cd072a03b423e862c85d70ba431780ef04b90b862638694859f0dc442d42b189da139431e409381260972154c6830b7502ae677800c80ef01dc15885cf08de1dbc05542918d5e3514114414981a20522147c04502510a360f3858884df079c2c2410982120602133c18f02bd09962fe862884c3196c18342158806085212fc4c70bdd0936515823d04ad091e327823905da3412107c2e31145068646386370e3d0676131808701020214041808d13d6270c216816f0f5d003e007877682e70f4c39040518e26084a00ec17303421f340ce83890fb201443ef801d010e020401180110106083c12387c7092e131c2898cfb0a8a13743c083db0ff61fcc2168b351972286420d818f1336053c5b9424782e606743f181fb87a207ea107c0b1078610740fd41a1833a05cc26385130a8a1f3c0928830833b05cc3eb4195817e1c720b9c01d0046007c00880210a3e2f6436040af84820a8a028c51700a202bc0b98791033a0c3433f87cd010a17dc3f987b104c606543ec842d09661ec43df80bd0176021c04287f9070a0d9c5fb419d8f2219fc3e680850bee1fcc040808306b21e04046834d0f62098c4e1816f0fb2065604186d0815f02bc3c88357032902be0ca834d0f6202bc1b186e5041e1fe41ac87810fee02fc05e8081010a020c2e682630bd2184c58789f1031e07c45a840af832a0d643c08085015e0d343d88051010606740d0854106e6181c3ec87f302de0cda0cec195069a1ec40ce820f8eea1fca0cec7f70ff202fc05e80850b9a098c2f486131185065605e80bb032a06741868384833b02bc3d487b1003a014436f87f3033a2d1c3f185b505a906763df87f7017a02c4042879105d60b3c13188be832b014405786df0f7e021404185c70f621b943f987f7017e02f43fc86130bd20d9c46540af8eea1fdc028801d017a02c4011801f00220fbc3f1817905aa1e4444f87bf05d60b3c05788c10fad02be3df87f30f4e1fdc05f80bd01761fe430983870bd20da461240518f3a1fbc00e80bf00460044010801f0d8202f40588085069e1ec41aa87bf06b61e4402887f705d60b3c3f187fb0fe6184413185e717d501463f184b7017e1fec22c83f6803b083c19688ab041e0cb43f1801d04ce0144107838b065a091c3ef834f0f620c8c1ad87910fde018c05d80b1010a1fec11187f304ba0d7413182cd032a1e040f980af0c32075c0ce84091695091e133834f003a0144107838b065a1ec4191835b0f221fbc03187e30ff6088c3f9825d06ba098c16681950f0202bc33f808d0f9908fe19182ed091d083e133874d065e02f41338051004208f400e806304b2088c3f1405184ce014419888c480a316ac133834f003a018c04080850f62083c3d3805106b613c43c885c90f7e0d9412387f304c608fc4f34247810e02142f1423f805e0344043808517ee09bc5fa4051803a018c133820f069e0d6c0a187a70f62014c05e80b1010e0204042808309e21e442e487bf06ca08fc3fb82eb059e2c445f18c1f13e6308455b826104be11ac1d680d1005e014211fc5e5010a17dc2ff87f30ff2098c3ca876107f1083e1a787b1064608e41ad85c30daa096c12c87910bca1654166820f0fe60a34131868f0dd9067601785cb0f061cac34640af8102021414789e90dda16b434740ad881202ba01fc51119fd007600e832d007d022e26283cd0e4100fe469819d1146022c00e87fb010a1fcc3f78791047e1efc01f82470f62098c19580ac848f022c3f788d30ff61fcc0ce801d017e021404185c70f521a5c3fc85f1048e23a416787f6807f08fc3df88d3033a228c3c8808b0fde1fec3f980bf017a0204042803f0c221fdc2f382cf17d627e44b5828904862e4a01fc8d3033a228c3c887fb0fe6022c00e82470f62098c126803f048222ba126c081010a09243154247817e021404185c70f521a5c314423f91a6067445187910ff61fcc00e8085069a0c9c3d8826312a6234c0ce88a30f221fec3f9801d069a1ec4131808b0fde02fc05e8081010a08fc12182470c221fdc2f38beb13e20a2c5c54247864e1a042d2864b06e618e41d28145063508fe469819d11461e443fd87f3003a0d343d88263064e022c05f80bd047e15c430b8373074a051418b423f81161fbc46987fb0fe602fc05e80850c221fdc2f3823f180d0676045801d11a61fec05f80bd010a0674194834d05ce0b843f987ef0f6218443fb879104c6179c4ae8c07048e08fe2d88bba833b0674469801d065a022c0ca82e30f221fbc3fd87f3017e021c0428083047e) (q (ReplayFast.packedGroup 6 0x2962017c8e7053e259a016c57f00d614642b68283005a03140c781ad069a057c3668037005e34dc6cd817782ee05040aa890e82ef28b40a588fc818b15fc2b68519011205b40bb8d9b1542052c0a0892b001e03120bbc08902da1abc0bb869102aa0944127800f16aa377c5a2402d805a06ba07cc6511a4e0aa2016c35b06be0a0c09a8b5d031e06b40af802d006e04a4531406b8a32024c1af835b06a20d5c14187b7099a074407c857f046201ac3d5813f163a2d74500818f0cdd01ae28c81d119ae13342bf87b701f22304138856d00d6055458e851903a215b413887b7099a23042bf8cd700d605541188a010f6e055428c84cd0afe15b40d7cac51b3634dc366834d16b901de1b687fe80d708c426381af00d61394165838100ee05dc6cd890f1542063c06241779a6e33bc3668689069a2294495407784021f144ea89c11436239c5058a151b36035c2358d37011e0cdc4f1817713d901ae08c84c700c213d466c83af03f218f403585970b2a021400e8b7d182a32fc5128ccd031e06b4069807683f305a408c830f043a0dac10286a103f10876010808505fa0c440fcc21d1382282c4f681f913c50876100821d121e2a840178266843b366c69b86cd069a2d945a781f9169106be0b4823101f204642638a9b15f22cdc4e5891f035e034c017821d09ea33641d7806104d60c3c14a802105fa0c441ef42958eba0daa135c4c7168200742cb421d923e2cc4202826a840306dc0da8acc822701ec0c680fb15422d945ba8b4516d62d2402a83ab0076044a0efca4714a2077c52c41ff898e336c26e41818cd601a41a488d482130754370409386a20d6c3b980931052031e28680c70f6d024e1ab835106be1dcc1ad81090ca20604012883b105a197401283810a561ff4410881703ae149c04988b482130d5c1a8835b06be1dcc08480251075042626781090a76379c3b9835706a20d7c1ad8181104207fc2848741105a08043fe88170a86149a100c2cb09ee186c26784dd009a0ec438f86830d8a158c0128401082a167436c82950de107fe267853b0a861dcc1a8835f06b620741b38661105a15043fe41818ee605ee1ad882882130d441af810901f21dcc1ad8493105104261af8351034e133c280851d06be0d440d389bf099e05ec29c8507076e018438f810903020874341832b06750606267846906be0d440d389bf02f608e429c850709020d5c012882f06560c5c37a818083970f8c151410986be0d440d389bf02f608e426785390a0e14042198595056204240e5873c830308e433986390b8105ee267853906be0d440d38507076e14043b9835b030205ec18984330a3a26fc2ca82b105fa005410081ff071620c2189c35106be133c0d385010a3a0d7c1a881a7137e133c0c0817b0a72141c1db80610ee61c7c1ad883107ce163410d83ac8303133c29c835f06a2069c28385010ee60d6c08481810c7a0fb42348313137e163441843ed8866165428e86b286270fbc210831319e90f361b38365100500962b0815d0c9219ac0128410877b18e43784313879a13141508460852b194430e84330be60c4c28140258ca2133c2b0851502ba19ac1f6837b06fa105c29c8485034e0ef44ec85d7030217b401282950b6a167c41e8610882f133c2b0815d0c92069c280433b86760c72101c3e304060c5a20ac4cf0776100416587d5029e1aca0a4c417029110460e584c08803133c38f83bb0e820daa187c30f07010fb6267856102ba19243358415039604221cdc9bf09d6069c1cd40c78da2153c06343db8bf214520ffc63900c20f6c35381ff0b490f2e2b3875e86d70464091802a869b06b42d6434981e611fa10ac401042901f603e87c083db07b41e54003836e000a17ac02f0f050b2e28987b885770aec3a442bf80be0afa14ec6490fd901e603c875484e3131c3cb423181d20daa0f6ca090ca505e62c8817883cb15941a4414f85ea138a052c0070079024e04983bb0a26054462540938a86144c26384df0a02190c04983c30af620c2049c543099a0eec0a7811919f6048c0a885130a86131c26f8423012607b40f280a509ba150c04984c70a02338c27f876519b60d3414e889f0c920ebc326802b04620fb430783da846303341d085bf01220b2c138823085970244118821104b508c611882ca853b141446381bd8bb6178424481bc814b0794052810a8127150c26385010c9a1044085829d016e03c4049825a882311642a184ff08fa14140df8b1712da2afc62389fb1b1211b406886b719de1ca4344854b0eb215bc2088c4919b6310a26fc513098e04f426f45b1898e33ec29c81828b5f012c67e45ad81a622ca2d5c2b91069168629b8cea833718cc0cd457b824a0eea2a2c773106d150637582b28a4f075c02843bf8a520efa266c5210999144635d8329078111fe23f828889e71b941448b46899b1edc26384cd09b913c6440816f101913be27788910be22252277c5e90bd6223a276c8931132179c44b44e58c9a140a140c2a306a20a0215ec2bd0c5d13362c185270b090e761ce86370ea5132e03685e0898b0f342d444c3809a19da072c0e5014101260248676898335c433541df81ba0e3419e81de87cb01ec0fb85b30e2d0de624086b309e613dc31e859506f109ae13583e4896712cc27b84ef187d12ce61684eb185d07e60fc88bb0451) (ReplayFast.packedGroup 6 0x360d8802e800f14643fa40058a3200342c28005000e051c60d8519001a16140038147028a04f40b6829f050622e433740078032001428c800d04de1d943bd816d00d615b4049835f06b613fc67181bf006e001c16c851909fe11ec3b2856d019a004400f801d025233245478af1197e14b423680a48033001428c800d04de1d942c2877b0ada024c1a88357005a368c27f8ce30aea11ec01b89b70bc2001c15d8b4709720762003cc3f186e001c55e40058a32003413787650b0a1dec0b6806b0ada024c1a88357003200b427f8ce3004e11ec01b8cbd15ce26dc0dc8d9b18161ad435b8d0d0e52368c1848031070a0b141648bd7000a038466081910be21532018c47b09e6007465f402d8272050c0998b470701009e3b284ff08f626dc013803115de06e4236802d0de601f401d40318eca13fc23d89b7004e0a9c671842b0bc2024c1af8283036a366c35786b719de3514394802d006200cc03e89ab02b631c2019c46f085e332c136834902de1df2018c03108de332c3e883488063366c357872519de06d4153873b00fa03544d58a2301c608c42278c9b075610c2013cc131566001e0dc80068033146400685850ada024c1af82830032115414c82a1004e06dc018803300b2014c6098007156501665d78aa7000f14b423680071b35014e0fb82290dce355469b87d31b3600ee487815b158900ce6058ba715ce07dc1488d9a8063051c0a28c65055606dc4bb805301b231c403d852d08da0c0a013cc8b190a2fe40dc852d08da152c39b86f31a6e01f46cd8981028a2b3200cc519001a09bc3b285850ef615b40498019191606e40138acd09fe338c6cd80370d6e3214394802d8a5a11b42a54027828e312a00cc6e50a32003413785850ef605b4049835f06a20d5c00c80d5004e1c6c0168031158a04f463888b90a5a015c402403185561cec2368c70805b1464013800d0b0a05b40498283006204f40a28c6519ae00b44bb8c5511721d3c62e402d8a3200343b2816d012613ec0168639077214141df8378805b09bc3bd802c80631464006826f0eca1dec04984ff19c600b601b8c64804f035415581b70a32003413787650b0a1dec2b68093028e056c27f8ce308f600b40188027006600de69c83b70a0a26941df82730bba18240ba403395ce26740478bd680632bbc4d580cf17b900b616682bf015d009e03d852d08da0c0c39d8053121d00661558a23140205440a3815b114227044738d9b01b233bc39d868908da11d46438a1b144e0a1c4f1400d8a3200b40068a010a3201ac2bf800d16ba06b42aa85570ab2150c2b6809306be0d6c1a883570506020422a829905420a7c11880e90032016c02080cd054a009c147816502720e04336802f14b212cc6118be7171e30a407d803b031a01641d483e4804f0a940d6802701ee04d40b2810301f20e04336802f157a0154033402f81ba0b4c36781e0803305a40b58135051d0036016857f0aaa155c2ac807b00d614642b6809306be0d6c0068053005e00644ea8a4108aa0a64150829f051e08c45ba8b4f168a2d5407b8b6b03ee00cc38c87d2803315b428c85590aae15542bf802d001a00bc0d680d7006200644e08d9b0d6a34dc6778d0d0d9a1a240f0803713ea0a6c6ce89da806f0d441ab87d3071a276c505829704820e044f686ab13c500662bf800d00c614642ab802d0ada15642aa802f0062058c029806b01260d7c1ad835106ae0a0c040845505320a8414f828f046203a400c80f7019a0a9403380371aa6014c03d8acd190a2fe45cd8c791b360eac0fb803308c9019e03d8be7171e30dc6148abd03ee02ac6cd403781ae06b41c681e10ec61b345538d371b3500c61a88357027205041c088a114d60a64150829f03bd00be031809306be0d441ab810f01f600c40b1805d027213dc0a18381006e063406b802f0d9a1b2c6aa8d2300ce0b5c02b8a0b18fe08c41fe8c7880af0f3403b8806806f01ec5b78b65036e2754029835f08aa0a64150829f046203a406682a516ea2d3c5a28b5516d60eac23581f701b23482017c1ad031a09a2006c02d0afe14642b6803700ae00346778d9b005d015e2b685190afe00b401b80fb0aae01ec049835106ae1b3436586c91a6e348c6cd80c5031a015c09c814b0702239c4c082990e2e256a02bc35f121e270422a82a104622b9c5538ad7075600ec02b8249155900362b685190afe00b401b800d005f03140d6818d03b60374017814b13820a7c55e40c59256052c550400d8dd203ec087802d0afe155c2ac807b0a3215b4049835f06a20d5c02a812b036a058c06280fd08aa0a8414f8231065609241c08113045605dc5ba8b45001a2daa0bbc1db03ba03741e68c2281fb05b41a883570506275400781db01ba27d414989ed0452360450540c5836a043c0b6856d018a275400781db01ba27d4149829b13da07dc4ed40c5821e04ac0b181b50ada0d7c1a8835708aa0a64150829f04620cac1248381022603145a281f9171d03160fb81f5177100de04981771b3634dc67786cd006e03140aa88e705320a844ad81f7127503164508299054229440fb8a46806f00dc0bb81b501fa015403d81af02aa290406281f981ba076a0d7c35f11ce11541508231133a24ec006898a818b01ec0b6835f001e11541508231150a291c0068a72806f00bc0aa88a1053e)))) (q (q (ReplayFast.packedGroup 6 0x16c3a140678c661a740338466812700042c7843f0bc209dc049805707aa1c22049c43f0b1e17841a3875280db025c22e4061876614e202fc00100d9017600082170cb6166c02c405b8b36111200dc5f90ae10006000801b066a195c00dc0010666017c02d82590fc2088c3cd400d84460dd2000c01b00c2017400080c101661474049800d03e604743c9405d80020304059805d00b614940068169023e07ca030c05b00ba0004294816903d214a4030805d00b6067c0e384288127017402d851d02d1000620986dd0a36030c060875b070e024c3ad806100be00043d087c906d2026432a86410f161f0a04cc05f00ba1f6a049c40f17b21ef2047c4c90a9101fe03f89a70dfe32aa044c5db0bc20b0c3b6407f825a08544cb407d868a0e6203dc5d109b216ba03cc6490032140a03bc37d0f9501ce28c828c80e3020c1a1406b831e000a034ca2b07b9019e29a84830d39019605d834f0709018e30f839680b318f402bc4d709aa00aa02ac23304a5014e168834a80a308446848318808b04441e0401f803e338a021c4ef09d90106258803d8c5e1174073803b88ba019422d403380e6094a017c2e3043e0dd401e8628800b1dcc049835b06be0d443fe882b103a05bc0198041005e0d6c4198093000a0d7c1ab882106a220743fe882d03ae20ac0b78033008620e402285450f3a1e6c39f87670af213f4246883b0c920a7401d83630cd21f2c2f283950a62209404c835880770d6c1ab835106be024c0028033008620e40178833104220743fe882d03ae20ac0b780450a8a1d9c27e883b053a192439f8579091a0acc388879d0f360a0c1c882cd0c5a17943028531104a00ec1ac80890132065c18d837d102d00ee01d87cb03e60dbc0758185138a052448c4045905a01141a087110e7e1d9c1c88579059a123431685e50bf2197c41d404586c60d9c13f883a80871ff4410882d03ae010c39f8579093a126c41188250db220a2021c81d0ffa20ac0b780418e6614ba019c35b06ae00142a18093105620b42a3883b0c9219ac1b1835f0ffa20840eb80330e1500f61af821f063e18bc10d803880670d6c1a8881d06be1ff40b78340805f0d6c28f8351103a00bc049882b02de0d5c4108005105a075c01986fc80772bcc5b381cd030900ce40e88210f3a1e6c1b28817105200c6263814f000d00be1ad835f0a3e1ff2007c4c70a26003a00cc649075e0f2c1f9400f89ba0b2c21183af090d001e26383bb0a260b2c1b583af09b900161ad8517006200cc00c800f06ae0d440028509000e009c28b809306be0d6c41d882b0ffa05bc6b487050e0e1b1c3b5802f0212084a01cc2310501003e1a88517001d00de2aa858480670d6c0038517102d00c608787b71051009e32485570cd623540e284c0801b017402d8166800f003432880050a1215b4049835f06a20d5c0038139030a00c43db88c103a2288426682cb075e15540198cd907e6162c1fa86d9083e009c0f781510a1601141c280cd062e1cbc3698021010a00746978689006e273417a8920806f0534568833d156900ce01882cb000a14240e883af0f6e04643288a21118209c42638351000e0d5c0a7802b017a0e1411c86e280630cb40bd402f9056340c3fe400d800a142467f83510f620cac002850906b60d441ab8007105204e432882711182074451083bd0019007e2438a1c80330d6c1ab85171041003616586d7139d00161a883570a32001c0028069001a007c00c4027817a04e428c82710f6e07441658151075e009a00fc1390ca2017c03080c30a060e1431d85988033003400c832b000e146400285830b1601a42aa81ef001a0d5c1a8809306be0614018801f027219440b3802f0066140c38a82c5033500ce05e8139065a0c241a8809306be06141ab8033002e0edc1d783eb07e20ee40de845b0406027411b82d9062e0a8c164821f0c5a04bc5ef8b4115e2353c60a403382720d441ab802d008601c4020848704760c5c15d81ca805f07bc28c802e806304e432881ef0a3209c43db81d114420b2c0a883af005a00be1c280cd010a007433e402d817a009e34180f8803f0d5c1a88151086a0d7c1ad801f05760e141f182c50ce60bdc14781530545007e0a8813906be0d6c37c86710cea0afc094828f02a600442d582a2803300341968351001f0d6c40e400d800a0d44049835f06b60d5c28b8007178614642c581d50b06150c0348185001a206c40a8051103d00360ea8519001a003c1b28b25071e13c2007c00d0a3220641b38801108605bc592400d907e146400681510f6e214a006cb1d1896015c1b6816f10ad00161a8809306be001c0c28519000a2c74195835101260d7c0038185000a1464006829f13960a6c57f80390ada0d5c1418bc3164a006457c81b102be034c007814102aa09141ef4019800a14641a8809306be001c0c2800d05262c3459282af053e01e44e580f506ae071c0a8814702b61d9459f8a37153613fc67181bf123e06ec02a803701a234dc00c8b36801b0d44049835f000e061428c8005001a0cac58e400d8a320d44049835f000e06140028b150ada0d5c5e18b2505562c74006869303de071c0a8814702b61d9459f84ff19c606fc51b8a9b123e00dc01e805501b22cdc69b807f003311b46a1400d85060aac0068af902a2051c0ad8a371536247c04f8d110375) (q (ReplayFast.packedGroup 6 0x15e0068223033e06bc31d86350c720bbc17883c707aa0224099404d820a0274032400d86ba0d3c026832f001a01d4176805700ba02640a981f90ce5026603a82ed0a46133c32883550446077c11b872703ea069c2dd405d865e0034086807480af01d41768523099e128c10b822300ae054c256875680af01d446784a30442085c32882ed06aa070c02e82370276015c2dd404d865e01d4196832f001a01d404c8355021a013204cc32f001a01d432882ed04460c1c04bc1df046608dc0ff405b836e230a026c177059e2232006c35b06aa0094006805b0c4606740df829d0c920cbc11181db19ba169402683b505d6106c3078639025e03640558097034603441be81c6801b0cbc3ad809910ee003419783550446035417684a3004a0674339814b022e08cc0c040d5801a02641aa81d081330264006832f037e06742638223024a0c1c06a84e0801b0cbc2bd800d0eb621da0e8c84110f621e44298849036e21f42f38365067d01962fc8065083906fe4378889109a202c43f81bf02de0fa2052c529014906fe0df8888833b1fcc3c087b10f221f340ce87d883230d940e84133805602f42e48132820b3354684866881a300ac08180ff0a0101964368666805b045c191813907f200b411980648117088c19184a3022e0fe4119802b19da064404540978792041202ac35d0ca20bb4004829d00ee02640a983a30156043c0af845d08b6358c04b83c50056034402a40498ca20bb41aa8009053a01dc01283a3040201240af8011014d08062578d6b05d200ea0ffc11700c907e6119823700cb19441768355029608fc09c80650db6018c081802b0772141a02bc06500ae07d20e1c221042e0bb41aa865103860c7418c859b0276019406841f781fa1772086c2ed06aa08fc1fc813903ee08dc08b84d3021a0d3c20641df85da0c746c881de814f008c04380b10e4200ec25783dc80bf017c053802a83ef052c1768355047e0fe4032823300be018a0fac40d0db614ea084c02b08860422019c033015507ce2cf89ce83bf0bb418c835509460d3c6c081de83c3192c1bd82370631077e18e813f04a5072e1e285f30615026620b850f0131016e2fc864907b6016c33341798bf22d1a0bbc88910de221c44685d510fd055e197807481bf21a442f842d10c501d606f807502ae088c515817682af037c2bd81ca824303f40a740df8ee615ec0ef8305022e048406f813f02ae07742d281791439037e18280df03ba05de307817683bb15ec43b40df8af60c14090811705fe07743988259046a1934261872101bd07762bd81dd03bf076c43b41dd8af60c14090870110ed076e11185a50c720c1a0eac4611ac601fa0e8c7a317f5072e28d8876838f10940bb40d587ae03520dfc84d04c6204a0dbc87b036e2122053c0a7037d05de12e817704b106ee3c882630f61035e24c81ba81130e2c06b80888387231c03141bf887a17820dec441038501fe22d86b300fd06ee435885f09362192056c38b01ae125203fc0ad00fd06e61e984bc836f098c40841b5892e21c20d8c10f0c5d06be1118621033d06b628981d0833f0cbc305414f821e18b2057c14f015d03561e480d4833733ac088412f8ad204ba0bbc2b9047905ce1e985a8801712840b981770015007e2c6801e833314340ff40738ab201ca0b2c59102c9009e28c802680cb02f403241978646091a0c8c6e507062d1a0c7c5691af106360be853e8313044429e40e18cb2168a06cc7cb01b2066205ac0b501c1037611185a50c7203720c3c559099902b6056822f130e102c4c84149823e0eea06fc0df029106161bb8052817702ec1d240a5814a156c05b4181805603e430f400986f61814004417b8c1e08940154175813e05d20bbc5910b2604120bac11f0c0500e610d85a906ea00e20b8c27b056e0ad20b6c5fb02e105a630e811082cf00ac07c8165878e168a066c01d0b520f1c06641638a260f0a00fc591003d057e25a84a7015504b6325837d0259056e03b829d02ab043c05584b50c5d054e67a867482a314846b9409589aa135c22380950a79041609381048093116c024845c829f36fc0738314829b043c314412b897618ba08dc4c902990406080818681f707bc07d4105823600aa052c529020a0294095414d809e36e20a5c2210649052608185ee80b717e402d841c826b21843228866820b157413740678a42041202dc06700b504ce3bf866882571f7405540b78256199a04cc561013102a605b80a8825f159c055412d8aba19aa07ac6b90f960622050c2e501e901ee07380a08003000403d4071800201c202cc00100b1015e0008056825700040c040638002018a03ec00100f9001e0008006806300040184129800216ba08fc00106d500b6000802c823b00041a4411380020af2087c0010a65042600084ca820b000413041038002041206fc00101bd03f6000840281f7000414440f980020f8207bc001073103d600082dc81d7000430040e380021e32070c0010e690376000874a81b300041ca40d780021a9a06ac0010d09034e00084a481a3000432d40cf80020bea066c00107cd03160008dc08187000439640c1800208b205dc00105b502ce00086ee815f000467340ab80020332052c001095100ae000802a813f0004667409d8582107204cc6490736105a033c2c104fa019c34d405b8c2a) (ReplayFast.packedGroup 6 0x145c013862900161e7408740278a2e160c0f3800b004e1e7407540278026145c2c18023044a183c00586250ea2096c0a28027003a028a013c517004e20a2011c39f00260c0400b83fb0b0612dc01581e903ce051c00280590d46338c0cc805f0d52014a009c5170016008c00989e08047008c0098a2b002e00e401481128073004c31340238aae1a1c335866701da1e7407d401383ce07bc0f485810afe004c34384ab1456005c3358667016e030c0ec80390102008a009c017096215fc2c084b7002600ae288802a805b16442d3402b840e0182009c1e90056079c25884b700fe060c00987008057005c0f781e703e212c42558a2b014a07a401580bd0b0200ec1d38825107620ac2a2842d0be220a4468802d07ae0f24071811d0132016201dc57f095612c40c480950a7500ae3ce80aa805302f405f86168047007406a4017802e12c431782e3004603c400b83a10b1e12c43fd800b0b4615dc313805b078e018c01e8361038a070401440238b1e005c25887fb0ae6008c00582e30b4615dc31382e705d20f1c3b9806301661bdc0e6803d06c200a62ec8098804736fc00bc7fb0046005c23b85fb0c4a01cc08740178046005c3fd80290da205f40de810e80531a9425580968047005c2c78393004604ac352858f0ff61b440be834703ed008e6e6858f0ff611dc09580fd030e18bc2d183b30ab2146409b8cda802f163c2d1858f0b4a008c00b81790b1e00ac2a780c7099e00a2015c58f00560b5404940238b1e0dd46e685a3009a1da40154017819222f200acc4d16422d845f98c1d00d62812008c35300220d3c1a88023087e005402a8091008e005c02780448047010401d801106a20d3c01180170b4210dc02f80c50236209a02fc1fd039100ee1a8802300220d3c00b803d0076046c3218830808b00ec2af845a808300441a8834f0046005c0888045007a00ee257855f00be117a011c023127211cc03a402386a2004410c81c9099e059400882250e3e033c03a817f0a7e0d2c21b81d3021e02240aa401186a2004402a85a50b5215dc31b86390c62164c0e4871f004605fc239853f069610dc19481d3036100460348011002b10fc0d0839d089a177c056817d0bfa03f40af806c80230d4400a83530076106c0f2803d02be00441c480a6807700541a883530082065405c82e905be00ec0af817d1bcd02e61a8806906a60d3c00a8041032a18a431780b90196057c1638255067220c2065c17d0ad6063205cc4b501660b2429e817d02bd01be07380b8802b01a41a78087086e10ec0888537018a01bc00a82f9041a026406981d30299031608880870c6a0d2c0e9810f018a034c314406f869e044421b808700de158c062c155021e1f92037c4ad069e0444198843b010e18f40678537086e021c0ae856307ee043c25a8629050e01bc12b406986a2035c21f81c904ea082c104808501ba0cc4034856502be0dc4313406986a2035c21f843b01ba072410580cb086e039431783f70c1a082c10480150ac60314073825f00d21182072c35101ae10fc06e81c904ea02142b1815e81bb0d3c08840d7868e379a014c5390b461a2c229855108d20fda00bc029002e089a06ac2850f21034e24586650d2d034620c8588819b002c41440bb8df6009a056c17f02110296005883281471f6c3d340a180161512019c0a10065027e63484511409019e1938066813b002c1b04099819e0d2a023c1fd095e026404883cf008e118204cc4af0d7e163c0b840978bf6189a049c1fd04f21da413286bc812307f40058226811f06ec3f9408b82621fca044c2c90c51009e2908175013e009a03fc08f091e180a032cd6301ca019203ac60f0aee059a033c00905ce0dcc4e480bb0c5d0196051816a80c703f4313405f808e0a2a02ec0d7110a06d4435405b83c607ac0d2845d010e10e40904059800a0d8202bc08d085a287a02ac7fb012501462a78586809b12dc0d94049801201dc055402d8d321372015c58f0bc205b43a3401f803e1692013c3c909b900962fc8746804703e402c4021908e10b4425400d90a2217421688548017002c0cb81568017055c196834f06ba0034005815706b60bb4011857b0042009401382170442054c053802a804f055c3288323012e128a012c1570646003411185a50aee076c2c8802c8047002c0ab835b05da0c8c010809100861944028857b00b50086005810d02ad002e1ad800d004a0cbc01382ed03c2008c03b829d009a002c024832f004a009c011800b0fae0372005c00d05da078403b829d009a192c4e78127060a072c005859f00420152026c5f91192057c0a74023865e009c17681e1001a009425181db042e088403b804d02a600ac01181f3014d01362fc88c902be189a013c00d004a0d54324804d0af6009c08b887706aa088c06e80cd010217243d387910f6206443df4027865e076c0ee402586b60cbc2bd802507f20844013811700ae21da015c0630056017c25683b50615015e1fc823302960bb40068223015a022c2c884d0804f08fc1be813902960fe4176800d0af619241aa84a30e46067c12181350cee1c840b0807f00ba3402012c355004a015c080857b06aa009c1aa88491082214c404887310ea0d940b781d711620ffc45640578af6015c43b405d80ce04b40a582ed03c2192c006819f014a034c09a867703a9))) (q (ReplayFast.packedGroup 5 0x6c005879d001d006e0fd803f0025005e1e881b88007101c00140158a56112a006c479001900060008680801f00c400740098012229a000c7730002004a008c10b0021004e005883080231dcc00840038ee600a2000c0cd002a058c14e84910356005400981630c8a0a7424881fb000202c400e87c70fb21fcc3ef87cd097e10b424b8cba800307ec001864903da000400c860f0836005c174862f01de093200cc3c9005900060b1864903da004c20d870f02f6005c17486290c5e02d40778513000219e200bc29d01b204bc05581cf05c2199a000c70f023e164c2d180010b4900562c785a3003619ec15685f9004a163c3fd864904fe000c0c786c305820dfc1ea827701ed0046005882a801b109c2234009904a1ff4046880e800f0ab40084003804e192c14e8077005607b408780190c521d1400185a30b52005c31c813b005e0c82001c02b00460a7403b810f0c5e03cc07487450c1e019c00480270c9600140e4800305e6115c63d8561000e00d2001c02b053a009c0f68019059604e4013829d005607b400c8077021e1d14004862f040e06ac307802301d200140e480f301de18a4033832d076633cc2fa809d00f203d4332818b0352056400a80030042037c0068cf70812305c622838d16b1000e5f88c47183227fc0018b1a806b002c67983d9035206141b0402f81a60382004c02b0012056a015c20f0f521fec00e8085065a0cac0478bf2804f2f64013800b0f39009e01580270b5100ae10c872300560ddc1b9864b0016012c081851d0f6a0fac094811500b100ae01586390c9604e4190402b8b46009e0058bd907a220a2011c29d00910046008816880330fcc00c8462802300440cd4013804e036c1568012802f16a42d1859102f5004e0118013002e187423885868053002c4114027804e004c6b64027804e145c307800b017620a2013c0230a2e1bdc00b802f004e18bc0c984490051009e00b80230a2e1bdc01785550ab21124087807b0051008e00984b10046154c39c85730cfe005c05740238a2e1bdc0118a2b0962005c013806f000a15dc04d40278046004c2588573002e28ac22e848307ed008e00985730962005c01180510629008e2588d750c5d004e28c85170026008c2bf81130c5e0204043801d0cfe092c3e6809f18dd008e28b801707f6160c25b82070056008c013811d0dee004c3588517002e0014014c01d0f221e043f987cd00ae1f62013c58307f6005c1038023002600d425585170c52030400e824b0115008e1fd877b002e160c25b84ab0056008c0f481f1004e002c307802f03920d842e38071020e15f2010c021109d009e0f385830956) (q (ReplayFast.packedGroup 3 0x400d85a909b6007a000c00106a60dd400080030b260012001c001035a0f2409b8123027e0494289817301fe006c32284c70012020c067807d093e139c27c84fb0b62001c223800d090a010c068805d195a26a40018cc4801319140508001035a0f2409f81250a2605cc00d84c7000a0d141a884f909f624a40088015001220943fe842d011a286c472800314210026322880e800b06b41e48645061a0522000c173003200140078143027a006c263800b028233ec2898137023e0d84000800902a213a401b80a909f2081401940098c8a06b400b800b19f6144c002806500360174004401b83f61914009400f807e) (ReplayFast.packedGroup 0 0x3b9800b1052191400983bb035a0f243228119024a00043ce817a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21711 : (runProg 6 (evenMask 217) (s21711,get4 s21711 0) p21711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h107 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s21711 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4964 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z6997 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,Z7667,Z1824,Z1824⟩,Z2858⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5837 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z7157,Z1075,Z1075⟩,⟨(R u71 Z2016 71),(R Z7780 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3341⟩,⟨⟨(R u65 Z418 65),(R Z6746 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1325 94),Z7325,(R u94 Z1325 94),(R u94 Z1325 94)⟩,(R u107 Z2238 107),Z3593⟩,⟨⟨Z646,Z6852,Z646,Z646⟩,⟨Z1601,Z7495,Z1601,Z1601⟩,Z2498,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5350 u26 26) u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),Z7026,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1849,Z7699,Z1849,Z1849⟩,Z2897⟩,⟨⟨Z297,(R u58 Z6029 58),Z297,Z297⟩,⟨(R u94 Z1119 94),Z7198,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2054,(R Z7815 u116 116),Z2054,Z2054⟩,Z3388⟩,⟨⟨(R u76 Z480 76),(R Z6777 u116 116),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1393,(R (R Z7360 u28 28) u116 116),Z1393,Z1393⟩,(R u76 Z2281 76),Z3649⟩,⟨⟨(R u94 Z686 94),(R Z6872 u116 116),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u94 Z1646 94),Z7546,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2596,Z4322⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5471 u42 42) u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),Z7078,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1911,(R Z7728 u116 116),Z1911,Z1911⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z327 71),(R u58 Z6469 58),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z7250 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2079,Z7839,Z2079,Z2079⟩,Z3447⟩,⟨⟨(R u76 Z575 76),Z6807,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z7393 u116 116),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R Z2347 u125 125),Z3762⟩,⟨⟨(R u71 Z733 71),Z6913,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1713,(R Z7588 u28 28),Z1713,Z1713⟩,(R Z2661 u116 116),(R Z4474 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5666 u42 42) u50 50),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1028,(R Z7131 u28 28),Z1028,Z1028⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7752 u28 28) u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z344 7),Z6722,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),(R Z7276 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2187 u110 110) u122 122),Z3506⟩,⟨⟨(R u76 Z593 76),Z6830,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u94 Z1547 94),(R (R Z7451 u28 28) u116 116),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u107 Z2439 107),Z3875⟩,⟨⟨(R Z783 u12 12),Z6965,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1768,(R Z7633 u28 28),Z1768,Z1768⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4686 u50 50) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5019 u42 42) u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z7003,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z7673,Z1828,Z1828⟩,Z2864⟩,⟨⟨Z247,(R (R Z5858 u50 50) u60 60),Z247,Z247⟩,⟨Z1082,(R Z7161 u116 116),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z7785 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3355⟩,⟨⟨(R u65 Z430 65),Z6755,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z7336,Z1341,Z1341⟩,Z2242,Z3608⟩,⟨⟨Z651,Z6858,Z651,Z651⟩,⟨Z1605,(R Z7510 u116 116),Z1605,Z1605⟩,(R Z2505 u128 128),Z4204⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z7046,Z928,Z928⟩,⟨(R Z1869 u116 116),Z7708,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z305 7),(R u58 Z6133 58),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z7220,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,Z7823,Z2061,Z2061⟩,Z3415⟩,⟨⟨Z491,Z6787,Z491,Z491⟩,⟨Z1427,Z7370,Z1427,Z1427⟩,(R u76 Z2286 76),Z3684⟩,⟨⟨(R Z700 u110 110),Z6877,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),Z7554,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4372⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5549 u42 42) u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),Z7100,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1921,(R Z7736 u28 28),Z1921,Z1921⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 Z331 71),(R u58 Z6577 58),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z7258,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R Z7849 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3469⟩,⟨⟨(R u76 Z579 76),Z6812,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1487,Z7419,Z1487,Z1487⟩,Z2409,Z3803⟩,⟨⟨(R u71 Z742 71),Z6926,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z7608,Z1746,Z1746⟩,Z2672,Z4510⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5703 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1044,Z7139,Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R (R Z7757 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z6729 u116 116),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),Z7280,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u107 Z2221 107),Z3522⟩,⟨⟨(R u76 Z597 76),(R Z6837 u116 116),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1560,Z7462,Z1560,Z1560⟩,(R u107 Z2446 107),Z3885⟩,⟨⟨(R u76 Z797 76),Z6975,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1791 u43 43),(R Z7641 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2827,Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5275 u42 42) u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z7016,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1833,Z7677,Z1833,Z1833⟩,Z2874⟩,⟨⟨Z269,(R Z5866 u60 60),Z269,Z269⟩,⟨Z1103,(R Z7170 u116 116),Z1103,Z1103⟩,⟨Z2035,Z7798,Z2035,Z2035⟩,Z3373⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z6762 u116 116),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1369,Z7344,Z1369,Z1369⟩,(R u107 Z2271 107),Z3615⟩,⟨⟨Z657,Z6864,Z657,Z657⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7520 u116 116),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u121 Z2541 121),(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z944 84),Z7059,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1893,(R Z7716 u116 116),Z1893,Z1893⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z318 71),(R u58 Z6257 58),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z7232,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,(R Z7828 u116 116),Z2070,Z2070⟩,Z3425⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z6794,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u84 Z1435 84),Z7379,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2319 u46 46) u61 61),Z3729⟩,⟨⟨(R u7 Z713 7),(R Z6883 u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R Z7562 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2623,(R Z4416 u60 60)⟩⟩,⟨⟨⟨Z88,(R Z5606 u60 60),Z88,Z88⟩,⟨(R u84 Z1013 84),Z7114,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,(R Z7742 u28 28),Z1928,Z1928⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z335 7),(R u58 Z6669 58),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1198,(R Z7263 u116 116),Z1198,Z1198⟩,(R u121 (R u107 Z2123 107) 121),Z3473⟩,⟨⟨(R u76 Z584 76),Z6818,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7433,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2429,Z3824⟩,⟨⟨(R u71 Z749 71),Z6939,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,(R Z7616 u116 116),Z1752,Z1752⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z4560 u42 42)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5750 u60 60),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1050,Z7146,Z1050,Z1050⟩,⟨(R u7 Z1995 7),(R Z7763 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3318⟩,⟨⟨(R u71 Z368 71),Z6735,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),(R Z7288 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u107 Z2225 107),Z3546⟩,⟨⟨Z620,(R Z6841 u28 28),Z620,Z620⟩,⟨Z1577,(R Z7472 u116 116),Z1577,Z1577⟩,Z2461,(R Z3966 u60 60)⟩,⟨⟨(R u76 Z803 76),Z6981,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u107 Z1805 107),(R Z7646 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2836,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5326 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),Z7022,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1837,(R Z7691 u28 28),Z1837,Z1837⟩,Z2878⟩,⟨⟨Z289,(R Z5872 u60 60),Z289,Z289⟩,⟨(R u94 Z1110 94),Z7182,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2042,(R Z7810 u116 116),Z2042,Z2042⟩,Z3382⟩,⟨⟨(R u76 Z470 76),Z6770,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1389,(R Z7355 u28 28),Z1389,Z1389⟩,(R u107 (R u76 Z2275 76) 107),Z3642⟩,⟨⟨Z679,Z6868,Z679,Z679⟩,⟨Z1638,Z7533,Z1638,Z1638⟩,(R u121 Z2548 121),(R Z4296 u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5415 u26 26) u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R Z7066 u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1900,Z7720,Z1900,Z1900⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z322 71),(R u58 Z6325 58),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z7241,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2074,Z7833,Z2074,Z2074⟩,Z3441⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z6800,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z7385,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R (R Z2342 u110 110) u125 125),Z3754⟩,⟨⟨(R u7 Z720 7),Z6897,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z7574,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2655,Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5634,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z7124,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1963,(R Z7748 u28 28),Z1963,Z1963⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z340 7),Z6718,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z7272,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2171,Z3500⟩,⟨⟨(R u76 Z588 76),Z6823,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z7446 u28 28),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R u107 Z2434 107),Z3854⟩,⟨⟨(R Z779 u12 12),Z6953,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1760,(R Z7621 u116 116),Z1760,Z1760⟩,Z2761,(R Z4644 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5781 u42 42) u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,Z7153,Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z7772,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3323⟩,⟨⟨(R u1 Z389 1),Z6742,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z7303,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u107 Z2234 107),Z3575⟩,⟨⟨Z635,(R Z6845 u28 28),Z635,Z635⟩,⟨Z1595,(R Z7477 u116 116),Z1595,Z1595⟩,(R (R Z2478 u46 46) u64 64),Z4094⟩,⟨⟨(R u1 Z823 1),Z6991,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z7656,Z1820,Z1820⟩,Z2853,(R Z4732 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4965,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z6998 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z7668,Z1825,Z1825⟩,Z2859⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5847,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z7158,Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z7782,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3351⟩,⟨⟨(R u65 Z421 65),Z6747,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1326 94),Z7326,(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R u107 Z2239 107),Z3594⟩,⟨⟨Z647,(R Z6854 u116 116),Z647,Z647⟩,⟨Z1602,(R Z7502 u28 28),Z1602,Z1602⟩,(R (R Z2501 u110 110) u128 128),Z4194⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5361 u26 26) u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),Z7031,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1851,Z7701,Z1851,Z1851⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z298,(R u58 Z6065 58),Z298,Z298⟩,⟨(R Z1125 u118 118),Z7208,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2056,Z7819,Z2056,Z2056⟩,Z3390⟩,⟨⟨(R u76 Z481 76),Z6782,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1422 84),Z7364,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2282,Z3661⟩,⟨⟨Z689,Z6873,Z689,Z689⟩,⟨Z1649,Z7548,Z1649,Z1649⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4340⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5486 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R Z7080 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1914,(R Z7733 u28 28),Z1914,Z1914⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z328 71),(R u58 Z6489 58),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z7251 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2081,(R Z7844 u116 116),Z2081,Z2081⟩,Z3451⟩,⟨⟨(R u76 Z576 76),(R Z6808 u28 28),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u94 Z1475 94),Z7405,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2401,Z3763⟩,⟨⟨(R u71 Z736 71),Z6920,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1738 u42 42) u50 50),(R Z7591 u28 28),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,(R Z2662 u116 116),Z4494⟩⟩,⟨⟨⟨Z141,(R Z5685 u60 60),Z141,Z141⟩,⟨Z1032,(R Z7133 u28 28),Z1032,Z1032⟩,⟨Z1977,(R Z7754 u28 28),Z1977,Z1977⟩,Z3254⟩,⟨⟨(R u71 Z361 71),Z6724,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1221 84),Z7277,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u107 Z2216 107),Z3517⟩,⟨⟨(R u76 Z594 76),Z6832,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1553,Z7455,Z1553,Z1553⟩,(R u107 Z2440 107),Z3880⟩,⟨⟨Z788,Z6967,Z788,Z788⟩,⟨Z1771,Z7634,Z1771,Z1771⟩,(R Z2771 u125 125),(R (R Z4688 u50 50) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5045 u50 50) u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z7005,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,Z7674,Z1830,Z1830⟩,Z2865⟩,⟨⟨Z265,(R (R Z5860 u50 50) u60 60),Z265,Z265⟩,⟨Z1088,Z7162,Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z7791,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3357⟩,⟨⟨(R u65 Z431 65),Z6757,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z7337,Z1358,Z1358⟩,(R (R (R Z2264 u12 12) u42 42) u43 43),Z3611⟩,⟨⟨Z652,Z6859,Z652,Z652⟩,⟨Z1606,Z7511,Z1606,Z1606⟩,(R (R Z2506 u110 110) u128 128),Z4226⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5395 u26 26) u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),Z7047,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,Z7712,Z1871,Z1871⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u7 Z306 7),(R u58 Z6209 58),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z7221,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2064,(R Z7825 u116 116),Z2064,Z2064⟩,Z3420⟩,⟨⟨Z493,Z6789,Z493,Z493⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7373,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2295,Z3689⟩,⟨⟨Z705,Z6878,Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z7555 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2613,(R Z4382 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5564 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),Z7101,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1922,(R Z7737 u28 28),Z1922,Z1922⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z332 71),(R u58 Z6597 58),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,Z7259,Z1177,Z1177⟩,⟨(R u121 Z2117 121),Z7850,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3470⟩,⟨⟨(R u76 Z580 76),Z6814,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1499 u125 125),Z7427,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2423 u43 43),Z3806⟩,⟨⟨(R u71 Z745 71),Z6928,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z7612,Z1749,Z1749⟩,(R (R (R Z2692 u20 20) u50 50) u60 60),Z4534⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5705 u60 60),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1046,Z7141,Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z7758 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z365 71),Z6731,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,(R Z7281 u116 116),Z1232,Z1232⟩,(R u107 Z2222 107),Z3524⟩,⟨⟨(R u76 Z598 76),Z6838,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1565,Z7464,Z1565,Z1565⟩,Z2451,Z3886⟩,⟨⟨Z799,Z6976,Z799,Z799⟩,⟨(R u107 Z1793 107),Z7642,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2830,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5301 u50 50) u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z7017,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1834,Z7682,Z1834,Z1834⟩,Z2875⟩,⟨⟨Z270,(R Z5868 u60 60),Z270,Z270⟩,⟨(R u94 Z1104 94),(R Z7172 u116 116),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2036,Z7799,Z2036,Z2036⟩,Z3375⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z6766,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1370,Z7347,Z1370,Z1370⟩,(R u107 (R u76 Z2272 76) 107),Z3619⟩,⟨⟨Z663,Z6865,Z663,Z663⟩,⟨(R u94 Z1633 94),Z7521,(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R u121 Z2542 121),(R (R Z4274 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5410 u26 26) u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z7061,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1894,Z7717,Z1894,Z1894⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z319 71),(R u58 Z6269 58),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z7234,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z7829,Z2071,Z2071⟩,Z3427⟩,⟨⟨(R Z519 u43 43),Z6795,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z7381 u116 116),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R (R Z2320 u41 41) u46 46) u61 61),Z3735⟩,⟨⟨(R u7 Z714 7),Z6892,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z7568 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2632,Z4420⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5615 u42 42) u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),(R Z7116 u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1951,(R Z7743 u28 28),Z1951,Z1951⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z336 7),Z6713,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),Z7265,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 (R u107 Z2125 107) 121),Z3489⟩,⟨⟨(R u76 Z585 76),(R Z6819 u28 28),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7438,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2430,Z3825⟩,⟨⟨(R u71 Z751 71),Z6940,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z7617,Z1755,Z1755⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z4570 u42 42)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5766 u42 42) u60 60),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1053,Z7148,Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R (R Z7764 u28 28) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319⟩,⟨⟨(R u71 Z369 71),(R Z6738 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),Z7298,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u107 Z2230 107),Z3547⟩,⟨⟨Z621,(R Z6842 u28 28),Z621,Z621⟩,⟨Z1586,Z7474,Z1586,Z1586⟩,Z2463,Z4064⟩,⟨⟨Z808,Z6983,Z808,Z808⟩,⟨Z1814,(R (R Z7650 u28 28) u116 116),Z1814,Z1814⟩,Z2848,(R Z4716 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5327 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z7023,Z897,Z897⟩,⟨Z1838,(R Z7693 u28 28),Z1838,Z1838⟩,Z2884⟩,⟨⟨Z294,(R u58 Z5977 58),Z294,Z294⟩,⟨(R u94 Z1113 94),Z7184,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2044,Z7812,Z2044,Z2044⟩,Z3384⟩,⟨⟨Z476,Z6772,Z476,Z476⟩,⟨Z1390,(R Z7356 u28 28),Z1390,Z1390⟩,(R u107 Z2276 107),Z3644⟩,⟨⟨Z680,Z6869,Z680,Z680⟩,⟨Z1640,Z7535,Z1640,Z1640⟩,(R u121 Z2550 121),(R (R Z4306 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5417 u26 26) u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,Z7073,Z961,Z961⟩,⟨Z1902,(R Z7721 u116 116),Z1902,Z1902⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z324 71),(R u58 Z6377 58),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z7242,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2076,(R Z7835 u116 116),Z2076,Z2076⟩,Z3443⟩,⟨⟨(R u107 Z535 107),Z6802,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1447,(R Z7386 u116 116),Z1447,Z1447⟩,(R (R Z2344 u110 110) u125 125),Z3756⟩,⟨⟨(R u7 Z722 7),(R Z6899 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z7577,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2656,Z4452⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5641 u50 50) u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z7126 u116 116),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7749 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3211⟩,⟨⟨(R u7 Z341 7),Z6719,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z7273,Z1210,Z1210⟩,Z2177,Z3501⟩,⟨⟨(R u76 Z589 76),Z6825,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z7447 u28 28),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2435,Z3861⟩,⟨⟨(R Z780 u12 12),Z6955,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1761,Z7622,Z1761,Z1761⟩,(R (R Z2766 u118 118) u125 125),Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5784 u42 42) u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,Z7154,Z1072,Z1072⟩,⟨(R u71 Z2010 71),Z7776,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3325⟩,⟨⟨(R u1 Z392 1),Z6743,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z7313,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 Z2235 107),Z3577⟩,⟨⟨Z638,(R (R Z6846 u28 28) u116 116),Z638,Z638⟩,⟨Z1597,Z7478,Z1597,Z1597⟩,Z2485,Z4102⟩,⟨⟨(R u65 Z840 65),(R Z6992 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R Z7658 u116 116),Z1821,Z1821⟩,Z2854,(R (R Z4942 u26 26) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4971,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z6999 u28 28) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,(R Z7671 u116 116),Z1826,Z1826⟩,Z2860⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5850 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z7159,Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z7783,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3352⟩,⟨⟨(R u65 Z422 65),Z6753,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1331 94),Z7328,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u107 Z2240 107),Z3595⟩,⟨⟨Z649,Z6855,Z649,Z649⟩,⟨Z1603,Z7503,Z1603,Z1603⟩,(R (R Z2503 u110 110) u128 128),Z4196⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5371 u26 26) u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z7032 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1859,Z7704,Z1859,Z1859⟩,Z2914⟩,⟨⟨(R u7 Z302 7),(R u58 Z6077 58),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,Z7209,Z1129,Z1129⟩,⟨Z2058,(R Z7821 u116 116),Z2058,Z2058⟩,Z3412⟩,⟨⟨(R u76 Z482 76),(R Z6783 u28 28),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u76 Z1423 76),Z7366,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u76 Z2283 76),Z3663⟩,⟨⟨(R u94 Z692 94),Z6874,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1657 u128 128),Z7552,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4352⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5519 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),Z7089,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1919,(R Z7734 u28 28),Z1919,Z1919⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z329 71),(R u58 Z6509 58),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z7253 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2082,Z7845,Z2082,Z2082⟩,Z3455⟩,⟨⟨(R u76 Z577 76),Z6809,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u94 Z1476 94),Z7407,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2403,Z3800⟩,⟨⟨(R u71 Z739 71),Z6923,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,(R (R Z7595 u28 28) u116 116),Z1743,Z1743⟩,(R Z2663 u116 116),(R Z4506 u60 60)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5691 u60 60),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1038,(R (R Z7135 u28 28) u116 116),Z1038,Z1038⟩,⟨(R u7 Z1984 7),(R Z7755 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3257⟩,⟨⟨(R u71 Z362 71),Z6725,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),Z7278,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u107 Z2217 107),Z3519⟩,⟨⟨(R u76 Z595 76),Z6833,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1554,Z7457,Z1554,Z1554⟩,Z2443,Z3881⟩,⟨⟨(R u76 Z790 76),(R Z6972 u28 28),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1787 u43 43),Z7637,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2825,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5056 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R Z7007 u116 116),Z859,Z859⟩,⟨Z1831,Z7675,Z1831,Z1831⟩,Z2872⟩,⟨⟨Z267,(R (R Z5862 u50 50) u60 60),Z267,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7165 u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,(R Z7792 u116 116),Z2030,Z2030⟩,Z3359⟩,⟨⟨Z436,Z6758,Z436,Z436⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z7339,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R u107 Z2269 107),Z3613⟩,⟨⟨Z653,(R Z6861 u116 116),Z653,Z653⟩,⟨Z1614,Z7513,Z1614,Z1614⟩,(R u121 Z2535 121),Z4234⟩⟩,⟨⟨⟨Z35,(R (R Z5401 u26 26) u60 60),Z35,Z35⟩,⟨(R Z940 u20 20),Z7049,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,Z7714,Z1879,Z1879⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z315 7),(R u58 Z6233 58),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z7223,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z7826,Z2067,Z2067⟩,Z3422⟩,⟨⟨(R Z514 u12 12),(R Z6791 u116 116),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1429 84),Z7377,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2310,Z3691⟩,⟨⟨(R u7 Z707 7),(R Z6879 u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z7556,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2619,Z4404⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5575 u50 50) u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R Z7105 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1923,(R (R Z7739 u28 28) u116 116),Z1923,Z1923⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z333 71),(R u58 Z6653 58),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,Z7261,Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z7851 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3471⟩,⟨⟨(R u76 Z582 76),(R Z6816 u116 116),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7428,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R Z2426 u43 43),Z3821⟩,⟨⟨(R u71 Z746 71),(R Z6930 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,Z7613,Z1750,Z1750⟩,Z2719,(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5736 u60 60),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1047,(R Z7143 u116 116),Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R Z7759 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z366 71),Z6732,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),Z7282,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u107 Z2223 107),Z3527⟩,⟨⟨Z599,(R Z6839 u28 28),Z599,Z599⟩,⟨Z1566,Z7468,Z1566,Z1566⟩,Z2454,Z3947⟩,⟨⟨(R u76 Z801 76),Z6978,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u107 Z1796 107),(R Z7643 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2831,(R Z4702 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5313 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),Z7018,(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1835,(R Z7683 u116 116),Z1835,Z1835⟩,Z2876⟩,⟨⟨Z271,(R Z5869 u60 60),Z271,Z271⟩,⟨Z1105,Z7179,Z1105,Z1105⟩,⟨Z2038,(R Z7801 u116 116),Z2038,Z2038⟩,Z3376⟩,⟨⟨(R u76 Z467 76),Z6768,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1373,Z7349,Z1373,Z1373⟩,(R u107 Z2273 107),Z3620⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6866,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1634 94),(R Z7522 u28 28),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u121 Z2544 121),(R Z4286 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5412 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z7062,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1898,Z7718,Z1898,Z1898⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z320 71),(R u58 Z6313 58),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z7236 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,(R Z7830 u116 116),Z2072,Z2072⟩,Z3428⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z6796 u28 28),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u84 Z1438 84),Z7383,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2332,Z3738⟩,⟨⟨(R u7 Z716 7),Z6894,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z7571,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2651,Z4422⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5630 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z7121,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1954,(R Z7744 u28 28),Z1954,Z1954⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z337 7),Z6716,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),Z7266,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2126 121),Z3491⟩,⟨⟨(R u76 Z586 76),Z6820,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z7440,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R u107 Z2432 107),Z3826⟩,⟨⟨Z758,Z6942,Z758,Z758⟩,⟨Z1757,Z7618,Z1757,Z1757⟩,(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R Z4582 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5772 u42 42) u60 60),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1060,(R Z7150 u116 116),Z1060,Z1060⟩,⟨(R u7 Z1997 7),(R (R Z7768 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321⟩,⟨⟨(R u71 Z370 71),Z6740,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z7300,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2232 107),Z3548⟩,⟨⟨Z623,(R Z6843 u28 28),Z623,Z623⟩,⟨Z1589,Z7475,Z1589,Z1589⟩,Z2472,Z4072⟩,⟨⟨(R u1 Z814 1),Z6988,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z7653,Z1818,Z1818⟩,Z2849,(R Z4722 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5338 u26 26) u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),Z7024,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1845,(R (R Z7695 u28 28) u116 116),Z1845,Z1845⟩,Z2885⟩,⟨⟨Z295,(R u58 Z6001 58),Z295,Z295⟩,⟨Z1114,Z7185,Z1114,Z1114⟩,⟨Z2047,(R Z7813 u116 116),Z2047,Z2047⟩,Z3385⟩,⟨⟨(R u76 Z478 76),Z6773,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1391,(R Z7358 u28 28),Z1391,Z1391⟩,(R u107 (R u76 Z2277 76) 107),Z3645⟩,⟨⟨(R u94 Z681 94),Z6870,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u94 Z1643 94),(R Z7537 u116 116),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u121 Z2551 121),(R (R Z4308 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5429 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z7075,Z969,Z969⟩,⟨Z1903,Z7722,Z1903,Z1903⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z325 71),(R u58 Z6425 58),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z7244,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2077,Z7837,Z2077,Z2077⟩,Z3445⟩,⟨⟨(R u76 Z573 76),(R Z6804 u116 116),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1461,Z7387,Z1461,Z1461⟩,(R (R Z2345 u110 110) u125 125),Z3757⟩,⟨⟨(R u7 Z723 7),Z6910,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z7582,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2659,(R Z4462 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5648 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z7128 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7750 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z342 7),Z6720,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),Z7274,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2183 u110 110) u122 122),Z3503⟩,⟨⟨(R u76 Z591 76),Z6828,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z7449 u28 28),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2437,Z3866⟩,⟨⟨(R Z781 u12 12),(R Z6957 u116 116),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1762,Z7627,Z1762,Z1762⟩,(R (R Z2767 u118 118) u125 125),(R Z4666 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5786 u42 42) u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,Z7155,Z1073,Z1073⟩,⟨(R u71 Z2012 71),Z7777,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3326⟩,⟨⟨(R u1 Z398 1),Z6744,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,Z7314,Z1282,Z1282⟩,(R u107 Z2236 107),Z3589⟩,⟨⟨Z641,Z6849,Z641,Z641⟩,⟨Z1598,(R Z7484 u116 116),Z1598,Z1598⟩,Z2487,Z4108⟩,⟨⟨(R u65 Z843 65),(R Z6994 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z7661,Z1822,Z1822⟩,Z2855,(R (R Z4950 u26 26) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4990,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z7002,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z7672,Z1827,Z1827⟩,Z2862⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5855 u50 50) u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z7160,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z7784,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3353⟩,⟨⟨(R u65 Z424 65),(R Z6754 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1338 u122 122),Z7334,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u107 Z2241 107),Z3596⟩,⟨⟨Z650,Z6856,Z650,Z650⟩,⟨Z1604,Z7506,Z1604,Z1604⟩,(R (R Z2504 u110 110) u128 128),Z4200⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,Z7033,Z915,Z915⟩,⟨(R Z1867 u116 116),Z7706,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z304 7),(R u58 Z6081 58),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z7211,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2059,Z7822,Z2059,Z2059⟩,Z3413⟩,⟨⟨Z486,Z6786,Z486,Z486⟩,⟨(R u84 Z1425 84),Z7367,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u76 Z2284 76),Z3670⟩,⟨⟨(R u94 Z695 94),(R Z6876 u116 116),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1659,Z7553,Z1659,Z1659⟩,(R (R Z2611 u118 118) u122 122),(R Z4364 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5540 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),Z7091,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1920,(R Z7735 u28 28),Z1920,Z1920⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z330 71),(R u58 (R Z6545 u28 28) 58),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z7255 u28 28) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7846 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3456⟩,⟨⟨(R u76 Z578 76),Z6811,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u94 Z1481 94),Z7417,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2404,Z3801⟩,⟨⟨(R u71 Z740 71),Z6925,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z7599,Z1744,Z1744⟩,(R Z2664 u116 116),(R Z4508 u60 60)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5696 u50 50) u60 60),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1041,Z7138,Z1041,Z1041⟩,⟨(R u7 Z1986 7),(R Z7756 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z363 71),Z6727,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),Z7279,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u107 Z2220 107),Z3521⟩,⟨⟨(R u76 Z596 76),Z6835,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1557,Z7458,Z1557,Z1557⟩,(R u107 Z2444 107),Z3882⟩,⟨⟨(R u76 Z791 76),Z6973,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1788,Z7639,Z1788,Z1788⟩,Z2826,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5206 u26 26) u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z7010,Z864,Z864⟩,⟨Z1832,(R Z7676 u116 116),Z1832,Z1832⟩,Z2873⟩,⟨⟨Z268,(R Z5864 u60 60),Z268,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7168 u116 116),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2032,Z7797,Z2032,Z2032⟩,Z3372⟩,⟨⟨Z440,Z6760,Z440,Z440⟩,⟨Z1368,Z7342,Z1368,Z1368⟩,(R u107 Z2270 107),Z3614⟩,⟨⟨Z654,Z6863,Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7518,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2538 121),Z4236⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5404 u26 26) u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z7051 u116 116),Z943,Z943⟩,⟨Z1885,Z7715,Z1885,Z1885⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z317 7),(R u58 Z6245 58),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z7231,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2068,Z7827,Z2068,Z2068⟩,Z3424⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z6793,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7378,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),Z3725⟩,⟨⟨(R u7 Z710 7),(R Z6881 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z7561,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2620,Z4408⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5582 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),Z7112,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,(R Z7741 u28 28),Z1924,Z1924⟩,(R u121 Z3059 121)⟩,⟨⟨Z334,(R (R u58 Z6665 58) u116 116),Z334,Z334⟩,⟨Z1197,Z7262,Z1197,Z1197⟩,(R u121 (R u107 Z2121 107) 121),Z3472⟩,⟨⟨(R u76 Z583 76),Z6817,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7430,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u107 Z2428 107),Z3823⟩,⟨⟨(R u71 Z748 71),Z6937,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,Z7614,Z1751,Z1751⟩,Z2735,(R Z4558 u42 42)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z5741 u50 50) u60 60),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1049,Z7145,Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R (R Z7761 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3317⟩,⟨⟨(R u71 Z367 71),Z6733,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),Z7287,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u107 Z2224 107),Z3545⟩,⟨⟨Z609,(R Z6840 u28 28),Z609,Z609⟩,⟨Z1574,Z7470,Z1574,Z1574⟩,Z2459,Z3958⟩,⟨⟨(R u76 Z802 76),(R Z6980 u116 116),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u107 Z1799 107),(R Z7645 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2833,(R Z4704 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5325 u26 26) u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R Z7020 u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1836,(R Z7690 u28 28),Z1836,Z1836⟩,Z2877⟩,⟨⟨Z286,(R Z5871 u60 60),Z286,Z286⟩,⟨(R u94 Z1107 94),Z7181,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2041,Z7802,Z2041,Z2041⟩,Z3378⟩,⟨⟨(R u76 Z469 76),(R Z6769 u28 28),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1388,(R Z7353 u28 28),Z1388,Z1388⟩,(R u107 Z2274 107),Z3641⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6867 u116 116),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1637,(R Z7525 u28 28),Z1637,Z1637⟩,(R u121 Z2547 121),(R Z4294 u26 26)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5413 u26 26) u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),Z7064,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1899,Z7719,Z1899,Z1899⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),(R u58 Z6321 58),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z7239,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2073,(R Z7832 u116 116),Z2073,Z2073⟩,Z3430⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z6799,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u76 Z1439 76),Z7384,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2336,Z3753⟩,⟨⟨(R u7 Z719 7),Z6895,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z7572,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2652,Z4440⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5631,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z7122,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1957,(R (R Z7746 u28 28) u116 116),Z1957,Z1957⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u7 Z339 7),Z6717,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),Z7268,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u121 Z2128 121),Z3498⟩,⟨⟨(R u76 Z587 76),Z6822,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z7444 u28 28),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R u107 Z2433 107),Z3830⟩,⟨⟨Z774,Z6950,Z774,Z774⟩,⟨Z1758,Z7619,Z1758,Z1758⟩,Z2757,(R (R Z4584 u42 42) u60 60)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5777 u42 42) u50 50) u60 60),Z194,Z194⟩,⟨Z1067,Z7152,Z1067,Z1067⟩,⟨Z1998,Z7770,Z1998,Z1998⟩,Z3322⟩,⟨⟨Z387,Z6741,Z387,Z387⟩,⟨(R u121 Z1277 121),Z7301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2233 107),Z3550⟩,⟨⟨Z625,(R Z6844 u28 28),Z625,Z625⟩,⟨Z1592,Z7476,Z1592,Z1592⟩,(R (R Z2477 u46 46) u64 64),(R Z4082 u42 42)⟩,⟨⟨(R u1 Z817 1),(R Z6990 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z7654,Z1819,Z1819⟩,Z2852,(R Z4724 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5339 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R Z7025 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1848,Z7698,Z1848,Z1848⟩,Z2888⟩,⟨⟨Z296,(R u58 Z6005 58),Z296,Z296⟩,⟨(R u94 Z1116 94),Z7196,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2048,Z7814,Z2048,Z2048⟩,Z3386⟩,⟨⟨(R u76 Z479 76),Z6775,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1392,(R Z7359 u28 28),Z1392,Z1392⟩,(R u107 (R u76 Z2278 76) 107),Z3647⟩,⟨⟨(R u94 Z684 94),Z6871,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u94 Z1644 94),Z7540,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2556,Z4316⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5441 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),Z7076,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1905,Z7727,Z1905,Z1905⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z326 71),(R u58 Z6449 58),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z7248 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,(R Z7838 u116 116),Z2078,Z2078⟩,Z3446⟩,⟨⟨(R u76 Z574 76),Z6806,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z7392,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R (R Z2346 u110 110) u125 125),Z3759⟩,⟨⟨(R u7 Z725 7),Z6911,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z7587,Z1712,Z1712⟩,(R Z2660 u116 116),(R Z4464 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5661 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R Z7130 u28 28),Z1025,Z1025⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7751 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z6721 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1215 84),Z7275,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2185 u110 110) u122 122),Z3505⟩,⟨⟨(R u76 Z592 76),(R Z6829 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z7450 u28 28),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u107 Z2438 107),Z3868⟩,⟨⟨Z782,Z6964,Z782,Z782⟩,⟨Z1766,(R Z7628 u116 116),Z1766,Z1766⟩,(R (R Z2769 u118 118) u125 125),(R Z4668 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5826 u50 50) u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,(R Z7156 u116 116),Z1074,Z1074⟩,⟨(R u71 Z2013 71),Z7778,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3333⟩,⟨⟨(R u65 Z415 65),Z6745,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1320 94),Z7316,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u107 Z2237 107),Z3591⟩,⟨⟨Z644,Z6850,Z644,Z644⟩,⟨Z1600,Z7494,Z1600,Z1600⟩,Z2489,(R Z4114 u60 60)⟩,⟨⟨(R u65 Z845 65),(R Z6995 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z7663,Z1823,Z1823⟩,Z2856,Z4953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21711 ok21711)
