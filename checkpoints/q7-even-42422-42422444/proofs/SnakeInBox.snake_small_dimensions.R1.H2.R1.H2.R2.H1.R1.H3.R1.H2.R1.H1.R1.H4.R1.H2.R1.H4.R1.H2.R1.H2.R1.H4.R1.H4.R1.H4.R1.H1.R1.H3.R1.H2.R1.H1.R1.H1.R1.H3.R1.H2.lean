import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s21474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8456634408) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 1130534362850115672) (lf 1450033) (lf 1450033)) (lf 48934106488855) (lf 3391797)) (node (node (lf 94568470126724) (lf 102263037968442) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653868811560468630) (lf 675621314274443284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 105785658223678075989245982) (lf 3449251)) (node (node (lf 85232590957989897477251082) (lf 136347898544240) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 7969876242132420296752) (lf 14161633475) (lf 14161633475)) (lf 69826438324327) (lf 12214681654)) (node (node (lf 99517413499013) (lf 137999044821018) (lf 99517413499013) (lf 99517413499013)) (lf 99739700883462732043010058) (lf 3187075) (lf 16643981424))) (node (node (node (lf 106663500726404) (lf 1026915281496997932) (lf 106663500726404) (lf 106663500726404)) (node (lf 3959857203) (lf 6493929528659879837704) (lf 3959857203) (lf 3959857203)) (lf 53332287348809) (lf 3178821)) (node (node (lf 3288604689) (lf 963880278936961096) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814629418) (lf 972858889681436692) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1035953273856082082) (lf 100066027552796)) (node (node (lf 88521223348365) (lf 137997836861448) (lf 88521223348365) (lf 88521223348365)) (lf 125908377182341) (lf 2023603) (lf 12885934144)) (node (node (lf 15503646887) (lf 1130514568150859812) (lf 15503646887) (lf 15503646887)) (lf 130305886871693) (lf 3244301) (lf 981870489130188828))) (node (node (node (lf 11074183301) (lf 7084387493895012302902) (lf 11074183301) (lf 11074183301)) (node (lf 1387137825643986964) (lf 7453277314084833198088) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 136904298930389) (lf 3391829)) (node (node (lf 10182836931262867980292) (lf 1035945569556414550) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11732696719620923932702) (lf 855768597904474138) (lf 11732696719620923932702) (lf 11732696719620923932702)) (lf 13208400238163494748198) (lf 15033172008)) (node (node (lf 6375858207) (lf 1130485979774369812) (lf 6375858207) (lf 6375858207)) (lf 127008023044291) (lf 7986667575) (lf 125358553464916)) (node (node (lf 58827831877675) (lf 1130511270018580522) (lf 58827831877675) (lf 58827831877675)) (lf 15034056904) (lf 3293463) (lf 837769590141796392))) (node (node (node (lf 13422895236) (lf 100064014762038) (lf 13422895236) (lf 13422895236)) (node (lf 101717107957927) (lf 7231790286609372577804) (lf 101717107957927) (lf 101717107957927)) (lf 15101305045) (lf 3457381)) (node (node (lf 10256777044239291965446) (lf 1035951068054077536) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115624272048) (lf 7969786164642314584102) (lf 106115624272048) (lf 106115624272048)) (lf 16711983305) (lf 117659824472116)) (node (node (lf 11208532131) (lf 1130507970141470742) (lf 11208532131) (lf 11208532131)) (lf 1646791) (lf 137455329968348) (lf 14630764634)) (node (node (lf 792728653582860428) (lf 138001058086968) (lf 792728653582860428) (lf 792728653582860428)) (lf 1744981) (lf 3260711) (lf 109959619084328)))) (node (node (node (node (lf 286731) (lf 819749698637578284) (lf 286731) (lf 286731)) (node (lf 62126769446957) (lf 5903588682303826657288) (lf 62126769446957) (lf 62126769446957)) (lf 119311441649815) (lf 3359031)) (node (node (lf 918828892453707908) (lf 981890278997311552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737953542185) (lf 6272631656766815633428) (lf 35737953542185) (lf 35737953542185)) (lf 123709890961569) (lf 3383707)) (node (node (lf 119859250954395) (lf 1130488177992351752) (lf 119859250954395) (lf 119859250954395)) (node (lf 55530505183301) (lf 7969876246530466807864) (lf 55530505183301) (lf 55530505183301)) (lf 13503521126143666995278) (lf 112162668904506)) (node (node (lf 1026919682631049378) (lf 1130496975696117792) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 119860459299010) (lf 3318163) (lf 85769020833820))) (node (node (node (lf 2483101701) (lf 94565517049900) (lf 2483101701) (lf 2483101701)) (node (lf 12148170915) (lf 7231862342004387381256) (lf 12148170915) (lf 12148170915)) (lf 66526963769429) (lf 3211591)) (node (node (lf 1812127763) (lf 981894678385999944) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998078618) (lf 6493992586751244533782) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1603336999258325028) (lf 119857237147676)) (node (node (lf 990879889489084556) (lf 1130485979237498892) (lf 990879889489084556) (lf 990879889489084556)) (lf 8412670170696942895236) (lf 1859795) (lf 123158724870216)) (node (node (lf 31339370061863) (lf 1103483074916057126) (lf 31339370061863) (lf 31339370061863)) (lf 14832738445) (lf 3211535) (lf 1116978477548830748))) (node (node (node (lf 73735) (lf 8486340043499488362550) (lf 73735) (lf 73735)) (node (lf 101716973625493) (lf 7969822176946659196936) (lf 101716973625493) (lf 101716973625493)) (lf 1117015867454570696) (lf 3178841)) (node (node (lf 99516339626117) (lf 1035947768177016922) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953575611) (lf 7969741127546529169444) (lf 12953575611) (lf 12953575611)) (lf 16577847527) (lf 16643981352)) (node (node (lf 10625756950164884652048) (lf 1130496974890811412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 126458200129735) (lf 16577781975) (lf 136353669906516)) (node (node (lf 102266125508770) (lf 138000118562858) (lf 102266125508770) (lf 102266125508770)) (lf 5839167571) (lf 3244315) (lf 100062672109608))) (node (node (node (lf 106507) (lf 9150449853951027707962) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 666609716973174796) (lf 101717107859607) (lf 101717107859607)) (lf 14832803997) (lf 3408231)) (node (node (lf 14362534034) (lf 1035953267077333092) (lf 14362534034) (lf 14362534034)) (node (lf 106115221553312) (lf 7305739406784581795878) (lf 106115221553312) (lf 106115221553312)) (lf 16644882632) (lf 126455917625396)) (node (node (lf 12013854883) (lf 1130534358420930582) (lf 12013854883) (lf 12013854883)) (lf 13490512009) (lf 69826438225983) (lf 15033303136)) (node (node (lf 1062946280693858444) (lf 1130514569895690302) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1531270608053633044) (lf 3457321) (lf 117656200593448)))) (node (node (node (node (lf 548899) (lf 837764097147093036) (lf 548899) (lf 548899)) (node (lf 62125695639569) (lf 6493920521460625080328) (lf 62125695639569) (lf 62125695639569)) (lf 972895731106496662) (lf 3391803)) (node (node (lf 647179) (lf 105560633327680) (lf 647179) (lf 647179)) (node (lf 136901614297269) (lf 738671709057744916) (lf 136901614297269) (lf 136901614297269)) (lf 6913040483) (lf 8456044555)) (node (node (lf 18143888236565) (lf 1130496974085505032) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 8781623057767711047736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584210993) (lf 126456320278586)) (node (node (lf 1368103) (lf 1130514567882424352) (lf 1368103) (lf 1368103)) (lf 1679437) (lf 3178761) (lf 8043618171436002656284))) (node (node (node (lf 4630683653) (lf 94566456623148) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 6789149491433807593480) (lf 12282388627) (lf 12282388627)) (lf 12691900407449987498068) (lf 3342663)) (node (node (lf 14161191059) (lf 1035937873914544200) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 7305703369191469744150) (lf 35738356244535) (lf 35738356244535)) (lf 15906676933) (lf 10469900316)) (node (node (lf 2214846487) (lf 1130494775330652172) (lf 2214846487) (lf 2214846487)) (lf 56630151028807) (lf 2040053) (lf 13422805064)) (node (node (lf 26940786647049) (lf 1130512369261789222) (lf 26940786647049) (lf 26940786647049)) (lf 5302214727) (lf 3326223) (lf 900814488306286632))) (node (node (node (lf 1122313) (lf 7527136373262611120182) (lf 1122313) (lf 1122313)) (node (lf 1098979476296204436) (lf 5682263784414951669772) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1126020867820241098) (lf 3162463)) (node (node (lf 954848892909928580) (lf 119855224012890) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356228145) (lf 7305793448880598712356) (lf 35738356228145) (lf 35738356228145)) (lf 15503777959) (lf 117659287601196)) (node (node (lf 12886220956) (lf 1130534358286712852) (lf 12886220956) (lf 12886220956)) (lf 40136939708425) (lf 16712130745) (lf 125358687682646)) (node (node (lf 24741897609229) (lf 1130511270421233712) (lf 24741897609229) (lf 24741897609229)) (lf 14698586323) (lf 3490077) (lf 102261695397928))) (node (node (node (lf 1155085) (lf 8043735281518988918842) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 7969732107153134878732) (lf 105015642742935) (lf 105015642742935)) (lf 53332690001999) (lf 3285391)) (node (node (lf 1269787) (lf 1117018060370149476) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 8781478932684030279718) (lf 5033746499) (lf 5033746499)) (lf 15906676909) (lf 12080627764)) (node (node (lf 1351717) (lf 1130496975293464602) (lf 1351717) (lf 1351717)) (lf 14564270277) (lf 1040449) (lf 136354743648356)) (node (node (lf 1958065) (lf 138001863393348) (lf 1958065) (lf 1958065)) (lf 9003002018649834406084) (lf 3244331) (lf 125351842578472)))) (node (node (node (node (lf 1597573) (lf 864785694911365164) (lf 1597573) (lf 1597573)) (node (lf 12953460909) (lf 666607517949919240) (lf 12953460909) (lf 12953460909)) (lf 1777753) (lf 3277119)) (node (node (lf 2214731789) (lf 105561572900928) (lf 2214731789) (lf 2214731789)) (node (lf 136351858475188) (lf 6494019607249497178132) (lf 136351858475188) (lf 136351858475188)) (lf 15369789635) (lf 119855223881735)) (node (node (lf 1279039888305586188) (lf 1130511267736879112) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 117111747322053) (lf 2056437) (lf 109964048269376)) (node (node (lf 10847144904496058220550) (lf 1130496975964553252) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 15906480331) (lf 3293449) (lf 7896161312436369653788))) (node (node (node (lf 13221568645) (lf 1026919679543509044) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 8781397851398063046664) (lf 31339638464533) (lf 31339638464533)) (lf 123709622509769) (lf 3244363)) (node (node (lf 12013756563) (lf 9150593983432754987092) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148511) (lf 7305631313796454940698) (lf 34638576148511) (lf 34638576148511)) (lf 1892455) (lf 12080021544)) (node (node (lf 4228112411) (lf 1130512367516958732) (lf 4228112411) (lf 4228112411)) (lf 98531217821735768226848774) (lf 8523800663) (lf 13691125836)) (node (node (lf 10920724715757726105608) (lf 1130534359494672422) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 7449731143) (lf 3162391) (lf 94565516541992))) (node (node (node (lf 79791760605864921497911300) (lf 954863184077553718) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772698647) (lf 6272559594774731063308) (lf 31339772698647) (lf 31339772698647)) (lf 15101305051) (lf 3318163)) (node (node (lf 1237015) (lf 1026943867859796064) (lf 1237015) (lf 1237015)) (node (lf 106115691389105) (lf 6789167522324991524902) (lf 106115691389105) (lf 106115691389105)) (lf 9076870067985174806694) (lf 11543642156)) (node (node (lf 1335331) (lf 1130494776001740822) (lf 1335331) (lf 1335331)) (lf 13490512069) (lf 2056379) (lf 136353804124246)) (node (node (lf 97318390243469) (lf 138000521216048) (lf 97318390243469) (lf 97318390243469)) (lf 14430134467) (lf 3277089) (lf 1116998268757737512))) (node (node (node (lf 81000834017446539126980612) (lf 1035930175990972474) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 7969786150348663422988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 69825364451359) (lf 3482023)) (node (node (lf 50031738740763) (lf 126452293828710) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 7453313364872084783152) (lf 15235326147) (lf 15235326147)) (lf 69826572574827) (lf 116560447045686)) (node (node (lf 55528894308389) (lf 1130511268944838682) (lf 55528894308389) (lf 55528894308389)) (lf 1663051) (lf 925793) (lf 15436071014)) (node (node (lf 1564839) (lf 1130534361642156102) (lf 1564839) (lf 1564839)) (lf 9003002018649834291348) (lf 3211569) (lf 126452293746728))))) (node (node (node (node (node (lf 286725) (lf 810742499382820908) (lf 286725) (lf 286725)) (node (lf 35737416605737) (lf 138004682096734) (lf 35737416605737) (lf 35737416605737)) (lf 52232641372183) (lf 3473717)) (node (node (lf 112160656171140) (lf 1116994970223247418) (lf 112160656171140) (lf 112160656171140)) (node (lf 1515577) (lf 7305604288900155785236) (lf 1515577) (lf 1515577)) (lf 1843297) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 1130480481410842632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 7969885249331675054128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61030076833871) (lf 12214730806)) (node (node (lf 125906229502117) (lf 1130534358689366042) (lf 125906229502117) (lf 125906229502117)) (lf 99740291179273090748661770) (lf 3195139) (lf 1032304))) (node (node (node (lf 1089541) (lf 1035922479409578028) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 7305586267904576503816) (lf 3959873587) (lf 3959873587)) (lf 66526963769431) (lf 3195205)) (node (node (lf 1204243) (lf 9150548940839411433544) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 7010456384819777716246) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1876069) (lf 109961632350236)) (node (node (lf 121506840682637) (lf 1130534357481406472) (lf 121506840682637) (lf 121506840682637)) (lf 8412670172896167502018) (lf 2056419) (lf 112163608428616)) (node (node (lf 126456052375714) (lf 1130534359360454692) (lf 126456052375714) (lf 126456052375714)) (lf 14832738501) (lf 3260685) (lf 1035913683316555804))) (node (node (node (lf 13221666949) (lf 7379535399074901999670) (lf 13221666949) (lf 13221666949)) (node (lf 1387139475112755220) (lf 7969786148149640167432) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 136904298930377) (lf 3424597)) (node (node (lf 10182981046450943836164) (lf 1035945570495938646) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11732696719620923899934) (lf 6789149504627947126816) (lf 11732696719620923899934) (lf 11732696719620923899934)) (lf 16040911075) (lf 15301640232)) (node (node (lf 1318945) (lf 1130488178797658132) (lf 1318945) (lf 1318945)) (lf 117661167575234) (lf 16712130791) (lf 126458065109076)) (node (node (lf 10994520700901422022666) (lf 1130512369530224682) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 1671368) (lf 3326231) (lf 864791188308672552))) (node (node (node (lf 13422895236) (lf 1116992771602710582) (lf 13422895236) (lf 13422895236)) (node (lf 101717107957911) (lf 7305577262904345001996) (lf 101717107957911) (lf 101717107957911)) (lf 15101305037) (lf 3506533)) (node (node (lf 84023517546408279781031942) (lf 1117015860944175200) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115624272032) (lf 8781442903887011250214) (lf 106115624272032) (lf 106115624272032)) (lf 16644882660) (lf 119858847760436)) (node (node (lf 11476967587) (lf 1130512368188047382) (lf 11476967587) (lf 11476967587)) (lf 13490512009) (lf 8523735135) (lf 125359358771296)) (node (node (lf 1062946280693907620) (lf 1130534360702631992) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 48933972254741) (lf 3309863) (lf 116555749425192)))) (node (node (node (node (lf 548875) (lf 7084387488397454164012) (lf 548875) (lf 548875)) (node (lf 62125695672337) (lf 5682263782215928414216) (lf 62125695672337) (lf 62125695672337)) (lf 135804250415255) (lf 3424567)) (node (node (lf 253969) (lf 981890280339488832) (lf 253969) (lf 253969)) (node (lf 66524279119913) (lf 6493992585651732906004) (lf 66524279119913) (lf 66524279119913)) (lf 15101304993) (lf 327691)) (node (node (lf 981886983818403986) (lf 1130491476527284232) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042054213) (lf 8781532985775163473976) (lf 55531042054213) (lf 55531042054213)) (lf 13503584177088541540430) (lf 116560715481146)) (node (node (lf 1026915284114751620) (lf 1130500274231050272) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13691871426) (lf 3350935) (lf 7527046286976412385308))) (node (node (node (lf 4630585349) (lf 1116987273641803820) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 7305649318299359805448) (lf 12148170899) (lf 12148170899)) (lf 66526426865737) (lf 3227975)) (node (node (lf 10134659219) (lf 9150593976835685220424) (lf 10134659219) (lf 10134659219)) (node (lf 1126002723126591642) (lf 6494001593950499291158) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 195719848296484) (lf 125354795368476)) (node (node (lf 990878240020267148) (lf 1130488178260787212) (lf 990878240020267148) (lf 990878240020267148)) (lf 8412670172895966150788) (lf 1859763) (lf 125357748158536)) (node (node (lf 26940786663433) (lf 1130504672680280102) (lf 26940786663433) (lf 26940786663433)) (lf 15906480269) (lf 3244303) (lf 1116978477951549468))) (node (node (node (lf 188423) (lf 837769593363054646) (lf 188423) (lf 188423)) (node (lf 1098979476296319140) (lf 8781478916191355863048) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1117015867454554312) (lf 3227993)) (node (node (lf 117110136348821) (lf 1035947768579670106) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953575607) (lf 7969759141945038684196) (lf 12953575607) (lf 12953575607)) (lf 16040911047) (lf 1032232)) (node (node (lf 87046201075363972919820304) (lf 1130500273425743892) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 126458200121538) (lf 16577781943) (lf 14228111444)) (node (node (lf 1417261) (lf 1130534359763107882) (lf 1417261) (lf 1417261)) (lf 6107603027) (lf 3277083) (lf 864793387331960872))) (node (node (node (lf 221195) (lf 864793391492759610) (lf 221195) (lf 221195)) (node (lf 135802102669479) (lf 8781316788803793485836) (lf 135802102669479) (lf 135802102669479)) (lf 14832738461) (lf 3424615)) (node (node (lf 117659959222418) (lf 125351842627684) (lf 117659959222418) (lf 117659959222418)) (node (lf 1597507) (lf 7453313359374526644262) (lf 1597507) (lf 1597507)) (lf 16644866248) (lf 12080463924)) (node (node (lf 15235080355) (lf 1130491477735243802) (lf 15235080355) (lf 15235080355)) (lf 14564270277) (lf 1040505) (lf 136354475212896)) (node (node (lf 1450155) (lf 138001460740158) (lf 1450155) (lf 1450155)) (lf 117112149942421) (lf 3522857) (lf 1035947767908483112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486367059599694495788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11215908654132547092496) (lf 7231790284410349322248) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1108004270019068054) (lf 3440955)) (node (node (lf 647199) (lf 1116998268758081600) (lf 647199) (lf 647199)) (node (lf 136902151184567) (lf 6494001592850987663380) (lf 136902151184567) (lf 136902151184567)) (lf 7181475939) (lf 837764092583575559)) (node (node (lf 18143888236557) (lf 1130500272620437512) (lf 18143888236557) (lf 18143888236557)) (lf 117111478853827) (lf 202317723713584) (lf 12483117114)) (node (node (lf 56628540153895) (lf 137999447474208) (lf 56628540153895) (lf 56628540153895)) (lf 42336231399437) (lf 3211529) (lf 8043645193033766928412))) (node (node (node (lf 9463472261) (lf 1116987274044571692) (lf 9463472261) (lf 9463472261)) (node (lf 12550824099) (lf 7305658325498614562824) (lf 12550824099) (lf 12550824099)) (lf 12691900403601495457864) (lf 3408201)) (node (node (lf 10403111059) (lf 109959619362888) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244511) (lf 792716004097916950) (lf 35738356244511) (lf 35738356244511)) (lf 15906676901) (lf 136349911810076)) (node (node (lf 4228128799) (lf 1130496974353940492) (lf 4228128799) (lf 4228128799)) (lf 56630687899719) (lf 2007269) (lf 116561923440716)) (node (node (lf 31338833158153) (lf 1130514568285077542) (lf 31338833158153) (lf 31338833158153)) (lf 6375989323) (lf 3178773) (lf 981879282806915112))) (node (node (node (lf 40134926016521) (lf 8043645207327418089526) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 5903624713299868942348) (lf 1499191) (lf 1499191)) (lf 1126020867820241050) (lf 3211615)) (node (node (lf 954862087519248530) (lf 1117012562409291866) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35738356162593) (lf 7969876235535350530084) (lf 35738356162593) (lf 35738356162593)) (lf 127008828350631) (lf 125355869110316)) (node (node (lf 15033704604) (lf 1130488178931875862) (lf 15033704604) (lf 15033704604)) (lf 48933166964745) (lf 16711884985) (lf 126458199326806)) (node (node (lf 26941055082509) (lf 1130512369932877872) (lf 26941055082509) (lf 26941055082509)) (lf 14295916739) (lf 3178785) (lf 102263037575208))) (node (node (node (lf 42334217805837) (lf 8486484160886587736122) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322663) (lf 6789149493632830849036) (lf 135802505322663) (lf 135802505322663)) (lf 69825498701911) (lf 3309935)) (node (node (lf 32437673631771) (lf 126451354255462) (lf 32437673631771) (lf 32437673631771)) (node (lf 13356277955) (lf 7969885243834116915238) (lf 13356277955) (lf 13356277955)) (lf 15906480301) (lf 102266795671606)) (node (node (lf 29139809902627) (lf 1130500273828397082) (lf 29139809902627) (lf 29139809902627)) (lf 1777865) (lf 991345) (lf 15301853284)) (node (node (lf 1400999) (lf 1130534361507938372) (lf 1400999) (lf 1400999)) (lf 9003002018649834406036) (lf 3309867) (lf 125352782102568)))) (node (node (node (node (lf 1335443) (lf 8412697176895033917484) (lf 1335443) (lf 1335443)) (node (lf 12886352044) (lf 8781316786604770230280) (lf 12886352044) (lf 12886352044)) (lf 53332287348821) (lf 3309887)) (node (node (lf 3288473613) (lf 1116998269160849472) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261814) (lf 7305793440084505690132) (lf 136352328261814) (lf 136352328261814)) (lf 15369789603) (lf 126452293746699)) (node (node (lf 88521223397525) (lf 1130512367248523272) (lf 88521223397525) (lf 88521223397525)) (lf 117111478853765) (lf 2007251) (lf 125357211287616)) (node (node (lf 10847144912192706764806) (lf 1130500274499485732) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 13758980237) (lf 3326217) (lf 8043735265026314502172))) (node (node (node (lf 10000375941) (lf 98963563561012) (lf 10000375941) (lf 10000375941)) (node (lf 1387139475112869924) (lf 6494019600652427411464) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 136904298930391) (lf 3260747)) (node (node (lf 14161240211) (lf 1035944470044786772) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705591) (lf 6789149501329412243482) (lf 69823216705591) (lf 69823216705591)) (lf 61029808136231) (lf 12482723880)) (node (node (lf 6375596059) (lf 1130514566540247052) (lf 6375596059) (lf 6375596059)) (lf 98531217821735768159698950) (lf 8523800631) (lf 117661971955796)) (node (node (lf 10920724719606218129416) (lf 1130500274902138922) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 7449862223) (lf 3211543) (lf 1116987273641295912))) (node (node (node (lf 9740205152082650513412) (lf 981884781439172662) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 34638307581975) (lf 6493920523659648335884) (lf 34638307581975) (lf 34638307581975)) (lf 14832853205) (lf 3342687)) (node (node (lf 10256632915856606773254) (lf 9150612004428334268512) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389089) (lf 6789194543922755797030) (lf 106115691389089) (lf 106115691389089)) (lf 16711999717) (lf 11543756844)) (node (node (lf 2617548835) (lf 1130496975025029142) (lf 2617548835) (lf 2617548835)) (lf 13490512069) (lf 2056429) (lf 14362329174)) (node (node (lf 130304007577765) (lf 1130534360165761072) (lf 130304007577765) (lf 130304007577765)) (lf 14430134419) (lf 3162407) (lf 105561572507688))) (node (node (node (lf 81000834017453136398098442) (lf 1035930176393625658) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9076653869361651925142) (lf 6051207677487115059220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 105784551419033653416149022) (lf 3359091)) (node (node (lf 50031738707987) (lf 1117019159881777254) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624729795) (lf 7969822198936891752496) (lf 13624729795) (lf 13624729795)) (lf 62129856929871) (lf 117659958689846)) (node (node (lf 55528894341157) (lf 1130512368456482842) (lf 55528894341157) (lf 55528894341157)) (lf 58829979623499) (lf 925761) (lf 917610)) (node (node (lf 1958055) (lf 1130522267282505802) (lf 1958055) (lf 1958055)) (lf 1761367) (lf 3244337) (lf 7517061160))))) (node (node (node (node (node (lf 548869) (lf 6863008545114027376684) (lf 548869) (lf 548869)) (node (lf 26941055115281) (lf 5460866824533992112136) (lf 26941055115281) (lf 26941055115281)) (lf 119311441748167) (lf 3506485)) (node (node (lf 112161729912964) (lf 102263038017594) (lf 112161729912964) (lf 112161729912964)) (node (lf 31339772813353) (lf 7305631310497920057364) (lf 31339772813353) (lf 31339772813353)) (lf 53332690018337) (lf 3219847)) (node (node (lf 102265051635858) (lf 1130484879457419272) (lf 102265051635858) (lf 102265051635858)) (node (lf 1613893) (lf 891809489551409200) (lf 1613893) (lf 1613893)) (lf 69826438324303) (lf 12214845494)) (node (node (lf 125906229436549) (lf 1130493677161185312) (lf 125906229436549) (lf 125906229436549)) (lf 99740291233317385855918090) (lf 3219847) (lf 16644030584))) (node (node (node (lf 872488965) (lf 1035922479812231212) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 5903651732698609958920) (lf 12282405043) (lf 12282405043)) (lf 66526426882121) (lf 3342661)) (node (node (lf 1543675923) (lf 963880279876485192) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 693636812295585814) (lf 105015911276699) (lf 105015911276699)) (lf 195719848542276) (lf 116558702215196)) (node (node (lf 121506572181645) (lf 1103463281961631756) (lf 121506572181645) (lf 121506572181645)) (lf 7822338331541218279556) (lf 2056403) (lf 116561655005256)) (node (node (lf 26940786663461) (lf 1130496976098770982) (lf 26940786663461) (lf 26940786663461)) (lf 15906480325) (lf 3293453) (lf 85769424027676))) (node (node (node (lf 13221798021) (lf 7527109351664846848054) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 8781442887394336833544) (lf 101716973740197) (lf 101716973740197)) (lf 1008925627905638600) (lf 3490133)) (node (node (lf 99516339626131) (lf 1117010363385987158) (lf 99516339626131) (lf 99516339626131)) (node (lf 11732696719070832541726) (lf 6789149506826970382372) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 15504007367) (lf 868392)) (node (node (lf 53330676293661) (lf 1130491477332590612) (lf 53330676293661) (lf 53330676293661)) (lf 126457260597442) (lf 16712130775) (lf 14227947604)) (node (node (lf 10994736873683535806474) (lf 1130514568553513002) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1835212) (lf 3162395) (lf 918834384642424872))) (node (node (node (lf 13422895236) (lf 8043645209526441345082) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091751) (lf 7453151215494289850380) (lf 105015777091751) (lf 105015777091751)) (lf 15101304989) (lf 3539301)) (node (node (lf 118209782145171) (lf 123153758945376) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115624206496) (lf 7010591501604692099110) (lf 106115624206496) (lf 106115624206496)) (lf 15436906696) (lf 123157382692916)) (node (node (lf 12013838499) (lf 1130514567211335702) (lf 12013838499) (lf 12013838499)) (lf 14564270279) (lf 8523735103) (lf 126458870415456)) (node (node (lf 1062946280693907596) (lf 1130511271360757822) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1531272257522516036) (lf 3326247) (lf 116556688949288)))) (node (node (node (node (lf 286739) (lf 8043618180232095678508) (lf 286739) (lf 286739)) (node (lf 35737416572945) (lf 6051198663690790535176) (lf 35737416572945) (lf 35737416572945)) (lf 118211661586583) (lf 3522871)) (node (node (lf 647185) (lf 1035933474525855808) (lf 647185) (lf 647185)) (node (lf 66524816023593) (lf 7305649324896429572116) (lf 66524816023593) (lf 66524816023593)) (lf 15101272225) (lf 13422362635)) (node (node (lf 119859250946194) (lf 1130493675550572552) (lf 119859250946194) (lf 119859250946194)) (node (lf 55531042086981) (lf 7969885253729721565240) (lf 55531042086981) (lf 55531042086981)) (lf 13503584176538450182222) (lf 117660227125306)) (node (node (lf 1026919682161262724) (lf 1130507970812559392) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 14631403723) (lf 3482023) (lf 819740901202378780))) (node (node (node (lf 1409392645) (lf 94566456573996) (lf 1409392645) (lf 1409392645)) (node (lf 12550856883) (lf 7969732104954111623176) (lf 12550856883) (lf 12550856883)) (lf 66526963769417) (lf 3260743)) (node (node (lf 10403094675) (lf 1035937872572366920) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 6789149499130388987926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15369789637) (lf 126454307012636)) (node (node (lf 990879889489035404) (lf 1130491476795719692) (lf 990879889489035404) (lf 990879889489035404)) (lf 8412670172896167501956) (lf 1728691) (lf 13422690376)) (node (node (lf 31338833174537) (lf 1130507971215212582) (lf 31338833174537) (lf 31338833174537)) (lf 130305886822541) (lf 3260687) (lf 837764092583575592))) (node (node (node (lf 319495) (lf 9150422830154240180278) (lf 319495) (lf 319495)) (node (lf 1098979476296319124) (lf 7969885227341442498568) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1794139) (lf 3277145)) (node (node (lf 117110136283269) (lf 1035947769519194202) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565935583414) (lf 7305703376888051138596) (lf 105565935583414) (lf 105565935583414)) (lf 16577781959) (lf 98967589650476)) (node (node (lf 10625756967207516225552) (lf 1130507970007253012) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1646665) (lf 16577650871) (lf 119861129461846)) (node (node (lf 26941055131685) (lf 1130504673351368752) (lf 26941055131685) (lf 26941055131685)) (lf 6107619411) (lf 3293467) (lf 981886979388424232))) (node (node (node (lf 352267) (lf 900822187169611834) (lf 352267) (lf 352267)) (node (lf 105015642841255) (lf 7305604284502109274124) (lf 105015642841255) (lf 105015642841255)) (lf 53332690034775) (lf 3457383)) (node (node (lf 14362787991) (lf 1117018059967430756) (lf 14362787991) (lf 14362787991)) (node (lf 4765294659) (lf 7969822193439333613606) (lf 4765294659) (lf 4765294659)) (lf 61030076604459) (lf 12080513076)) (node (node (lf 12013887651) (lf 1130493676758532122) (lf 12013887651) (lf 12013887651)) (lf 1646789) (lf 1040497) (lf 15033417824)) (node (node (lf 1450151) (lf 1130534361105285182) (lf 1450151) (lf 1450151)) (lf 119311307415701) (lf 3162411) (lf 119853881704488)))) (node (node (node (node (lf 1204357) (lf 864785693569187884) (lf 1204357) (lf 1204357)) (node (lf 11216124826914660876304) (lf 7305577260705321746440) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1108004270018969750) (lf 3162431)) (node (node (lf 9961593097067841011718) (lf 105561572851776) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 136902151184565) (lf 6789149498030877360148) (lf 136902151184565) (lf 136902151184565)) (lf 7181492323) (lf 105560230330375)) (node (node (lf 15944730714125) (lf 1130504670667014152) (lf 15944730714125) (lf 15944730714125)) (lf 117111747289283) (lf 811091) (lf 12483166266)) (node (node (lf 56628540137507) (lf 1130534359092019232) (lf 56628540137507) (lf 56628540137507)) (lf 13758980293) (lf 3227913) (lf 864776898818342940))) (node (node (node (lf 10000343173) (lf 819754095744565300) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 7453232278088559411208) (lf 12550824083) (lf 12550824083)) (lf 12691900407449987498056) (lf 3162443)) (node (node (lf 12013723795) (lf 109959619412040) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 8781478923887937257494) (lf 69823350956091) (lf 69823350956091)) (lf 15369543845) (lf 10470015004)) (node (node (lf 6375612447) (lf 1130500272888872972) (lf 6375612447) (lf 6375612447)) (lf 98530627489893313900199942) (lf 2007253) (lf 117661435084876)) (node (node (lf 31339370061833) (lf 1130522264866586662) (lf 31339370061833) (lf 31339370061833)) (lf 7449731147) (lf 3195157) (lf 1035922479140667432))) (node (node (node (lf 9740061023700435124228) (lf 9150449851752004452406) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 34638441930791) (lf 6051198665889813790732) (lf 34638441930791) (lf 34638441930791)) (lf 1126020867820175514) (lf 3277151)) (node (node (lf 7822230220957683957892) (lf 119855224062042) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592305) (lf 7969885242734605287460) (lf 4362592305) (lf 4362592305)) (lf 131407143297191) (lf 126455380754476)) (node (node (lf 15033958561) (lf 1130491477466808342) (lf 15033958561) (lf 15033958561)) (lf 48933166948361) (lf 1121531563521802424) (lf 14362165334)) (node (node (lf 95119232770189) (lf 1130514568956166192) (lf 95119232770189) (lf 95119232770189)) (lf 14295916691) (lf 3211553) (lf 900825483422728232))) (node (node (node (lf 80999653353768227677749252) (lf 981886980462428218) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135801968320663) (lf 7969741114352389636108) (lf 135801968320663) (lf 135801968320663)) (lf 69825364451415) (lf 3342703)) (node (node (lf 32437539397651) (lf 1117019159479009382) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624713411) (lf 6789194546121779052586) (lf 13624713411) (lf 13624713411)) (lf 130307430383788) (lf 105565330604086)) (node (node (lf 29140078370853) (lf 1130504671874973722) (lf 29140078370853) (lf 29140078370853)) (lf 14564270217) (lf 991329) (lf 15435907174)) (node (node (lf 1564843) (lf 1130514570432561222) (lf 1564843) (lf 1564843)) (lf 9002984002601856041108) (lf 3326251) (lf 126450951569448)))) (node (node (node (node (lf 1597587) (lf 8486484153190006341676) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 6051207670890045292552) (lf 1466419) (lf 1466419)) (lf 48934106603593) (lf 3350935)) (node (node (lf 2214731785) (lf 8265096218100487585864) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 882786897133862932) (lf 1531963) (lf 1531963)) (lf 15504007363) (lf 10469310492)) (node (node (lf 88521223397517) (lf 1130514566271811592) (lf 88521223397517) (lf 88521223397517)) (lf 125908377247941) (lf 2056439) (lf 12885770304)) (node (node (lf 10847144912192639614982) (lf 1130504672546062372) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 112713566560397) (lf 3178765) (lf 8043744272225569259548))) (node (node (node (lf 11074117765) (lf 1116991671688314932) (lf 11074117765) (lf 11074117765)) (node (lf 1387139475112869908) (lf 6789167505832317108232) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 136903762043081) (lf 3293515)) (node (node (lf 1220629) (lf 981902374967394390) (lf 1220629) (lf 1220629)) (node (lf 69823216705567) (lf 7969741122048971030554) (lf 69823216705567) (lf 69823216705567)) (lf 13208400242012121219142) (lf 12885426216)) (node (node (lf 4228112407) (lf 137998105296908) (lf 4228112407) (lf 4228112407)) (lf 118210990497987) (lf 7986798679) (lf 119860995244116)) (node (node (lf 1400875) (lf 1130504672948715562) (lf 1400875) (lf 1400875)) (lf 15101173961) (lf 3227927) (lf 94566456066088))) (node (node (node (lf 9740205152083120300038) (lf 981884782781349942) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93696104730989123407855654) (lf 6789068428839538032652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832853197) (lf 3514795)) (node (node (lf 10256777031044682629126) (lf 1026943868799320160) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691323553) (lf 7305703377987562766374) (lf 106115691323553) (lf 106115691323553)) (lf 15504023753) (lf 100067638165556)) (node (node (lf 2885984291) (lf 1130500273559961622) (lf 2885984291) (lf 2885984291)) (lf 110514274869385) (lf 2056413) (lf 123159932829786)) (node (node (lf 130304007577741) (lf 1130507972423172152) (lf 130304007577741) (lf 130304007577741)) (lf 14698569923) (lf 3211559) (lf 109958276907048))) (node (node (node (lf 81000834017453136196747268) (lf 1035930177333149754) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9076626847213796245654) (lf 7231799298206673846292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 105785658228184424664121374) (lf 3391859)) (node (node (lf 85231410240267290920763402) (lf 136347495825514) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 8781478938181588418608) (lf 14161600707) (lf 14161600707)) (lf 69826572574823) (lf 123157516910646)) (node (node (lf 99517413499043) (lf 1130514567479771162) (lf 99517413499043) (lf 99517413499043)) (lf 58829979639883) (lf 794689) (lf 16643981418)) (node (node (lf 1958079) (lf 138002266046538) (lf 1958079) (lf 1958079)) (lf 52232775721031) (lf 3309873) (lf 8456585256))))) (node (node (node (node (node (lf 155659) (lf 7084369473998944649260) (lf 155659) (lf 155659)) (node (lf 62125695672361) (lf 5682227753418909384712) (lf 62125695672361) (lf 62125695672361)) (lf 119311441748119) (lf 3522869)) (node (node (lf 112161730035853) (lf 1116994970625966138) (lf 112161730035853) (lf 112161730035853)) (node (lf 35737953558569) (lf 6125057704176870785044) (lf 35737953558569) (lf 35737953558569)) (lf 15101305049) (lf 3416479)) (node (node (lf 119857237680274) (lf 1130485978969063432) (lf 119857237680274) (lf 119857237680274)) (node (lf 46734412161093) (lf 972874282844225584) (lf 46734412161093) (lf 46734412161093)) (lf 69826438291535) (lf 105565599039546)) (node (node (lf 810742502000967812) (lf 1130494776672829472) (lf 810742502000967812) (lf 810742502000967812)) (lf 99740291233317385788735498) (lf 3252619) (lf 774704900767809564))) (node (node (node (lf 1409359877) (lf 1035922480751755308) (lf 1409359877) (lf 1409359877)) (node (lf 12550840499) (lf 6125057697579801018376) (lf 12550840499) (lf 12550840499)) (lf 53332287332425) (lf 3162439)) (node (node (lf 1812111379) (lf 981894677043822664) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078634) (lf 6125057705276382412822) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 195719848542244) (lf 117658213859356)) (node (node (lf 990879889489084564) (lf 1130484879725854732) (lf 990879889489084564) (lf 990879889489084564)) (lf 8412634141899923931268) (lf 2056371) (lf 117661166649416)) (node (node (lf 22542605918217) (lf 1130500274633703462) (lf 22542605918217) (lf 22542605918217)) (lf 13758931085) (lf 3162383) (lf 85770363551772))) (node (node (node (lf 7231862348606289805445) (lf 8043618185729653817398) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517816152213) (lf 7453313342881852227592) (lf 99517816152213) (lf 99517816152213)) (lf 1117012018962530504) (lf 3539285)) (node (node (lf 117110136283283) (lf 117656200757334) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115691405495) (lf 7305658340891777351716) (lf 106115691405495) (lf 106115691405495)) (lf 15504007335) (lf 917544)) (node (node (lf 10625612834976808796176) (lf 1130494775867523092) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1035945575462789314) (lf 16712130743) (lf 14227996756)) (node (node (lf 10994736881380117200906) (lf 1130522265135022122) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1835208) (lf 3195163) (lf 981884780365135912))) (node (node (node (lf 1638537) (lf 8486367067296275890234) (lf 1638537) (lf 1638537)) (node (lf 105015777091735) (lf 7969660049559096819724) (lf 105015777091735) (lf 105015777091735)) (lf 14832804045) (lf 3359079)) (node (node (lf 12215050386) (lf 1117015861346893920) (lf 12215050386) (lf 12215050386)) (node (lf 869299194036617376) (lf 7231952430489609371686) (lf 869299194036617376) (lf 869299194036617376)) (lf 136354878750920) (lf 125356405981236)) (node (node (lf 15235063971) (lf 137998776385558) (lf 15235063971) (lf 15235063971)) (lf 119310502125705) (lf 8523604031) (lf 15033253984)) (node (node (lf 1062944631225090188) (lf 1130512370872401982) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1531272257522515988) (lf 3408169) (lf 117655261069352)))) (node (node (node (node (lf 548883) (lf 837764095804915756) (lf 548883) (lf 548883)) (node (lf 62126769446953) (lf 6124985639985762959368) (lf 62126769446953) (lf 62126769446953)) (lf 1108004270019068102) (lf 3359035)) (node (node (lf 253963) (lf 1035933474928508992) (lf 253963) (lf 253963)) (node (lf 106115288719541) (lf 7969732111551181389844) (lf 106115288719541) (lf 106115288719541)) (lf 123709823844512) (lf 126450682626059)) (node (node (lf 1286173) (lf 1130494775062216712) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 8781541992974418231352) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958118) (lf 119859250413626)) (node (node (lf 1026919682631049348) (lf 1130512368859136032) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14631395522) (lf 3547567) (lf 819740901605031964))) (node (node (node (lf 4630618117) (lf 1116987273641852972) (lf 4630618117) (lf 4630618117)) (node (lf 12282388643) (lf 6272640657369000624136) (lf 12282388643) (lf 12282388643)) (lf 12691792317210438565960) (lf 3293511)) (node (node (lf 12013707411) (lf 1035937872975020104) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 7305658333195195957270) (lf 1564735) (lf 1564735)) (lf 125909316706469) (lf 10469851164)) (node (node (lf 2214846491) (lf 1130493675819008012) (lf 2214846491) (lf 2214846491)) (lf 1630279) (lf 9224480056518695862450) (lf 136352864600136)) (node (node (lf 31339370061861) (lf 1130511269750145062) (lf 31339370061861) (lf 31339370061861)) (lf 8707854107422429315212) (lf 3293455) (lf 864785690750451752))) (node (node (node (lf 581639) (lf 837769594705231926) (lf 581639) (lf 581639)) (node (lf 1098977826827436180) (lf 5534689831825006821388) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 52232909840411) (lf 3342681)) (node (node (lf 810733704834072708) (lf 119854284488794) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581121) (lf 7969786163542802956324) (lf 1581121) (lf 1581121)) (lf 16577781927) (lf 116559775957036)) (node (node (lf 123708011454621) (lf 1130514567077117972) (lf 123708011454621) (lf 123708011454621)) (lf 48933166964805) (lf 2039929) (lf 123159664394326)) (node (node (lf 26941055131661) (lf 1130507971886301232) (lf 26941055131661) (lf 26941055131661)) (lf 14430150867) (lf 3326235) (lf 1035930175722176552))) (node (node (node (lf 614411) (lf 900822188511789114) (lf 614411) (lf 614411)) (node (lf 100617327796375) (lf 7305631306099873546252) (lf 100617327796375) (lf 100617327796375)) (lf 69825498701915) (lf 3539303)) (node (node (lf 117659959222418) (lf 125352782200932) (lf 117659959222418) (lf 117659959222418)) (node (lf 5033730115) (lf 828753597209968678) (lf 5033730115) (lf 5033730115)) (lf 15906676941) (lf 136351522422836)) (node (node (lf 15235113123) (lf 1130494776270176282) (lf 15235113123) (lf 15235113123)) (lf 13490495625) (lf 1040481) (lf 15301738596)) (node (node (lf 1564849) (lf 1130514570298343492) (lf 1564849) (lf 1564849)) (lf 121510330671253) (lf 3195179) (lf 119855223881768)))) (node (node (node (node (lf 1335429) (lf 9150449846254446313516) (lf 1335429) (lf 1335429)) (node (lf 11216124835161333628944) (lf 7969660047360073564168) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 1108003719927611542) (lf 3244351)) (node (node (lf 1140957193) (lf 1116998268758130752) (lf 1140957193) (lf 1140957193)) (node (lf 105565532897460) (lf 747678908312502292) (lf 105565532897460) (lf 105565532897460)) (lf 15504023779) (lf 1035945568885194763)) (node (node (lf 18143888187405) (lf 1130507969201946632) (lf 18143888187405) (lf 18143888187405)) (lf 125908377182403) (lf 1666396739890462770) (lf 12483280954)) (node (node (lf 10846928731713944436742) (lf 1130494776941264932) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 14832738507) (lf 3260681) (lf 900805695837372444))) (node (node (node (lf 11074084997) (lf 864790091615698996) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 7969741112153366380552) (lf 1482805) (lf 1482805)) (lf 123709622509781) (lf 3195211)) (node (node (lf 14161207443) (lf 8265105231896812109908) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 855766398881218582) (lf 69823350956087) (lf 69823350956087)) (lf 9003074083391570215076) (lf 11543085096)) (node (node (lf 2080595991) (lf 1130507969470382092) (lf 2080595991) (lf 2080595991)) (lf 98531217785703672605851654) (lf 2007221) (lf 126457528238156)) (node (node (lf 10920724719606218145828) (lf 137999850127398) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6375989319) (lf 3227925) (lf 94565113888808))) (node (node (node (lf 9740205138888510980100) (lf 918834387998048310) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638441930775) (lf 6124985642184786214924) (lf 34638441930775) (lf 34638441930775)) (lf 9224362949183415074970) (lf 3293535)) (node (node (lf 954862087519248516) (lf 1117012562812010586) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953509409) (lf 6494019617145101828134) (lf 35737953509409) (lf 35737953509409)) (lf 135805189808295) (lf 11543593004)) (node (node (lf 123158188531868) (lf 1130493676490096662) (lf 123158188531868) (lf 123158188531868)) (lf 1477229061188665412) (lf 2056411) (lf 14362214486)) (node (node (lf 130303739125925) (lf 1130522265537675312) (lf 130303739125925) (lf 130303739125925)) (lf 14698602707) (lf 3244321) (lf 1026926274868150312))) (node (node (node (lf 81000833945388945089052676) (lf 981886981804605498) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010591510958326464662) (lf 7969759128750899150860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 69825364451407) (lf 3457393)) (node (node (lf 50031738724379) (lf 1117019159479058534) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 7969786166841337839658) (lf 14161584323) (lf 14161584323)) (lf 62129856929895) (lf 109963377180726)) (node (node (lf 55528357437477) (lf 1130507970409906202) (lf 55528357437477) (lf 55528357437477)) (lf 1646729) (lf 991297) (lf 15435956326)) (node (node (lf 1958059) (lf 138001997611078) (lf 1958059) (lf 1958059)) (lf 9003002017000365523092) (lf 3178801) (lf 126451354222632)))) (node (node (node (node (lf 1597603) (lf 981879283881033772) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 6124994647185017716744) (lf 3691421747) (lf 3691421747)) (lf 66526426882133) (lf 3547567)) (node (node (lf 3288473609) (lf 8265105225299742343240) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 891794096388620308) (lf 34638576050203) (lf 34638576050203)) (lf 15504007331) (lf 94568469331996)) (node (node (lf 86322065875085) (lf 1130522262853320712) (lf 86322065875085) (lf 86322065875085)) (lf 117111747289221) (lf 2023635) (lf 12885819456)) (node (node (lf 15503515811) (lf 1130507971080994852) (lf 15503515811) (lf 15503515811)) (lf 121509793849485) (lf 3195149) (lf 981870487788011548))) (node (node (node (lf 13221601413) (lf 98964503085108) (lf 13221601413) (lf 13221601413)) (node (lf 11363446580124630417428) (lf 7305703361494888349704) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 123709622493385) (lf 3342667)) (node (node (lf 46732801187861) (lf 9150593984532266614870) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732417495893935570974) (lf 8781415875692177211418) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 13208400242012121219110) (lf 13422362664)) (node (node (lf 6375596055) (lf 1130534357749841932) (lf 6375596055) (lf 6375596055)) (lf 127008023060679) (lf 7986798647) (lf 123159530176596)) (node (node (lf 58826892337187) (lf 1130507971483648042) (lf 58826892337187) (lf 58826892337187)) (lf 15034056904) (lf 3277079) (lf 98964502642728))) (node (node (node (lf 1122436) (lf 1035927978309894198) (lf 1122436) (lf 1122436)) (node (lf 93696104703966975552176150) (lf 7010429357724455305228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14832853149) (lf 3375461)) (node (node (lf 10256777044238822162438) (lf 1035951067114553440) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288670369) (lf 7453277330577507614758) (lf 106115288670369) (lf 106115288670369)) (lf 16711999689) (lf 109963242962996)) (node (node (lf 2886000675) (lf 1130504671606538262) (lf 2886000675) (lf 2886000675)) (lf 14564270279) (lf 1941725) (lf 14630600794)) (node (node (lf 130303739076749) (lf 1130514569493037112) (lf 130303739076749) (lf 130303739076749)) (lf 8043744303020015894674) (lf 3227943) (lf 109958679560232))) (node (node (node (lf 112711552966797) (lf 102262098444346) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 7969669061156398088212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 105785658228184424395685918) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 136347898544234) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 7305793455477668479024) (lf 15235342531) (lf 15235342531)) (lf 62129856897103) (lf 126456051843126)) (node (node (lf 125906229436579) (lf 1130522264061280282) (lf 125906229436579) (lf 125906229436579)) (lf 58829979607107) (lf 3162371) (lf 1032298)) (node (node (lf 1071961176731369638) (lf 1130534361910591562) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 52232775720983) (lf 3375413) (lf 136347495825448))))))
set_option maxRecDepth 524288 in
private def p21474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1345de4b398ab22eec479482789f22332412c9b3123a2ef404f8b389047208c41384f910492f5604a807717a7169c341859c97a300cc0404bcf8ab221f427c8878979b01845e5c55d006600d40954b93876a0ee44fa458b8c6202542c585b08b13176c2f185810b1216443178b929793161c5e3c5ab01292f1604a85a70b5616042c385910c562e4e5c980589787025419b85ab178319fc3154bbf8bc619643174bbd82be06625b7c55716dd2eee0e0887a97732e8c4c548318aae0ed41dc882993aa2cfc4e94825904a20a42808830976f2cfc4fb4b9f80962e7a5dac3bb13912ece05180a9169a25c25d8c97b167e25f25d7c04b013e06d404a85a70b5616042c385910b7a2eb602a800101b51ee63db87bd09f21ee25d5c03500bd2ea602580da974f00d40304b9f973e0252448c67f0b79223e44c88910a02223a5d2c5bd174319fc2d54b9f8b5a2cc406d4b9b9656244a2fec5890bf92e5e09b813b12cd2e4e0028336972301ac0368970970b25c409b895a970704845ab45b98d0616e25adc055139b02545ad85908b9719c42e541b39706244c0d989cc970706c40d7891496ef15640e087d30a021f3a31dc7b70f7a14043da40f3972203cc31d855b040207d40f140f5809a156404a8b5f0b560b3c2c382cd0bbe094c0cb40f383f22e1408780f301ea26542bfc2db02a103d65cb863b03b2276c5cd8923013e07544e589b902be01345bb8b85021e2e2c4c1803d010601b40e5855917060b3416782130bee16041d3839b0afe17b44f989ff038600ac17780f5002503ce5cd8923137203cc4ca8b83171103ce4f18b970c7607644ed8b9b124607544e589b902be01345bb8b850396027c0878b8b130601b40a88b9f059e16042f681c301e62e4c5af4b77972e18ec0ec89db007a07e44dc81ab16ed2e165d08253172e18ec0ec89db1736248c04f8049170a26540ea89cb174a05440fc8121137225440d58b63004e176c2c0859100a92e961658ba0974704745c54b9f836a027c02485910bee084c167815102422e7a5d0cb970c7607644ed8b9b1246027c0248b85132a07544e581cb0ab20b3416782db03f2278c4dc81b502be084c2fb85fb0b02161c2ed8595032e09644b480e701562e7e4a88b9d804e01525c2cb851736248a5c2cb970c7607544e581f91372057c0ec89db00da15645c182cd059e2e125c1cb970c7607644ed81ab03aa272c0af804d0142072c12981971706176c4b4858104ce17dc4f182d704252e6e5cb803d00bd2e6634185da972f18ec5cac1ef0d752dd634285c68d77156c0fa81e48c7707d44e586bb03de276c5ba81cf127e07344d1803d010204744c1810f0c752e4e5aa8a028c772dd40fa89cb0d7607bc4ed81cf127e07344d1803d0102021431d839b13fe113c50146278d06189a31dc9db039e24fc31d839b13fd2e3e04a85c716cb1a142d4463b93b6073c49f812112a2029c0368391074e280c4f98b5502760bbc07f83810b9619c431d4b598ba6052235dc99516b207d44e586bb17122e3c13889b902be094c4ca8b6513c62e4c5c8804d03520b5c0cb81470bb61a0c2e94b93932a02845c8c1ef13b52e3e35d8b890a4e14745c6c1f904f92d660878b8b16b2260a5c5c5590aae04225c4c559059a07bc17446bb96ea07d44e5806d0ab207e40f789b913b6057c0e681cf134624fc01e8081021e1aec16682cf05b626545c28b76970f02ac0734b85835602845b2804d028e174c2eb85810b0e169c2ed8595012a066402e805509720cc401589f9164627ca5c1c04d032e176c2c08591013e2d945c1800100a92e0e02681ab01b6065c5c0c5bf0ce217825bfc0db00aa2df62dc86830b211aee13289b916ea07d44e5855903de276c0e681cf134624fc01e805f124606ac35d81c10d892dee2ea8b798d0a16d25bbc05f12452dd635b81f903de26e44ed81ab034a248c4d18b73806e017a5b8c391070119ee344867a96df0e6c1c64b6d8b12178a5b5c03300bd2da613380e696c3178c04a85890b5d063e2ac855716c106260c48017031d2d9e2ac826705b60b325b2c5590aae04bc098898316c225a25b1c15f032d2d86059810c96bf084c5aec0950bee2d6e34185a696b3043c088811312a224fc5abc03b01012d562ab83b7076619de4fc8b3f13fd16362c6867696a7156c2918519006e00e425b4b518032007c0c34b4f80722c82419c8330ada20ba36dc6db0ada1b625a6c5590aae0432306c5350632119c1f8458f8b1e18325a3cb470c1d18063438600969714dc112824c9693151c29882930aa918263448608968f1a242ff46438d02190a5a2c41d07920f925a1c015003a0c92155c2a903ea0aaa5a0c2fb07112cfe17d838e967b13142974b3b819e006c0c64b39842a176c59bc6830bed0aae2ac82aa8c2b1a0c30a4b35868a15241a14b338c5a2cc633885be95430d14266c4c5099a14ba0b3c227049505960b281670a5d2a7e1ba806095032a845408401153d2cbe12480d68ca31a0c3284b2d81560342595c37700c5105627584e50a861552208c4150a3e1042594c48b0ac12c9e48e844f12412c9620984110a922c8a58fc2f5163d2c8e1ac82f306892c861b78060963f0e541c44b1d86c60d0a58dc363078d2c660c2817f00412c5e23585608a37149428d84f308c6158258ac0bb020d2c4e1e983d50041) (ReplayFast.packedGroup 6 0x25c4276897c811f07e404781a9035e06d44cb8b73121d023e0fc808f135606940d5899d16e624524aac96f035225d24a2cb27121124be4f081a9136d11e607c84791301208e1db83b31809207e0d88996811f023c0fe89868f1302b45a645878b0e1e24493811112551e2608b81131285161e4a2896b022a24b2047c1fd0b0e023c2bf8b4d0d3b005402f468b932204c44b2457f80be00545e5857f16d21a3a31dc221168d023e2c38557011e207c3db882d035611e4490408f8b0e03cc0fa808f0bf218ec345468f97da254c09789548c7703cc0fa8587011e17e4276818f0c7604ec09789928c7706442ab85230a3a24244be81ab167e136431d45f9931204bc0988971031e256a047c587011e022c07981f516ce1a2c5c28911035617e2345c191009a155c291851d09da1a2c0d5863b0f7a12e426c84f9167e2092345c557120e247409b838f121200745a64587840201fa2c2c1c5012a2d942f745818d0617b2283c789125e24ca03fc0f500fd083601b8a9e81eb0ddc033407f80fe03cc4c380f5041a0ed41dc8bf6841b03cc4c3807f01ea028402681f903ea24440368095012216a42c285ef041a141c1038581123a13b43bd45818aae148c28e8379167e2fdc26c84bb1671141e0af806d0aae148c28e81c509da24745fb8b3f09761364411420d82be01b40e586bb038a13b45b7891c81eb06ac34580f50d96141436241278aae271459f89c281eb06ac050804d012a169c2d585810b0e16442ef80550d961b1400185010331024602680950b56161c2ef85a70b0217dc2ac815f177a2d8c07a84b904a62ddc16687fd059e13f410b407f930e013407981f90aae148c28e869d00fe2fd448581ab0122264459f84d9131e0ee425d868f0fea1fe40fa84f913122ddc5ae4091809a01bc1da80950b4e16ac2c085870bee177c04881f513110246026855909da2d8c5de87fd04a613f416682cf042d01fe34e81270ab2155c16d81f5059a0544129810f01222ecc35d807f17460e342838bb5013e24444848b2709da222410687ec976b2e446054507972225f44b2891d0152027c5f74091811a02441da83bb07722ed45fb85070b0216744fe8c118aae0e3449c8391004a01da5d9c55905b60b3412981f5009a155c5d98379167e0e3c5fc801d169a2e4404a85ab0b0e177c60881ab12222fdc609c15f09760672608c04d16c6066c25d89c29767156416d82cd04a607d40268bb3123a271404f81ab181f01b404a8ba116c52fce33f85de9767043c2ac82db059a094c0fa8127009a01bc6078ba3176613b45f98c0b981606ac483890901522fba5f9c557013e242459387ed040a207a5f7c04d012a302c2d481ab0b0a24242e38b2701fd2ece4ad8bb317de2fca607c06f009a303404a85a90b5616142c385ef0b7a177c608895b1766303a608c06f009a057c5b184ed035607140e78902981f036c4ad4c0d813e026c4814c0b9722013404a85ab0b0e177c5b1895b17662fcc4e24985834a06ac486478983a6073c4cc469d8d3a0b6c0a8805f17961e1e00a8b4c8d3b017c2ae8015006600dc01a8b4d0d7624b40948985128a25ac08a81d3034a1e1a093c55904ce2d9c16682cf03ea049c050809b17ea2dac4964127831e2e442ae878912e2262407380150156017c4a48127122204440d5869c9813175c2cac67f0b291e263c4818f0aae039c00a801d00be0e3c484897d0356300627686c48f13063c2ae85590aae039c00a801d0156017c1c781270a0e16042c885d3180224144a781ab09da1f443f680f70f1130065ce890b0222051a283c04d0b4e176c04a83b507722fdc0d58bbd0a06141c3fe4bf78aae247459f891a973b01340d58b9c930f03cc0fc8bf704ce2d9c0fa89a501ce063c4b789870aba155c00e80ab071e251c09389b3022213b43cf844f136d2fde0fc8c09180225645fb813f136d302603681f513492fde0fc895917ee012c0798c070ab202542d385ab0b02161c2e985bd03ea2694604898705b60b341298c0302aa26dc1ff848d136930265fb804b0ab2155c06d80dd04a60b34167814d136e100c23684731362234459f84ed1365301e2ab83b5077230164d98b3f1361300e0258095174a038a600c09f0136243c5b5893097ef028c0548bf697ff100c4db4b4784762d1c1514bfd8d12183a5fdc48d02a92fe604f809b16de240a5fbcb4d12dd24e62ab8b3f071a0e6c49c4bf58142027c4854bf380de2e144b880950b5216142e380ff17e3113c4e44bef83ea028404f809b1312244449982db0066018404283bd02a917e60fa8b4d015a25245c5810f009a156416d8ba3059a24cc129802d00ea16742cf85810b0a176c2fc819b042a13dc27e882c97db04c409b896a925f07344974beb936612ec4fa4be98d0a167a5aecb5d04292f9e5b7893097cb155c4b7897d09762cfc4bd467b8a2e19ec32f45638ac623425edc03d01012f460378bdb009a27242ac813b17a202545af85ab059e161c16685df04a6066a5edc09f013624445ed893297a32724227813b00de01340c781cb17c2025404f809b122224cc5e88be386c62f325f0c1cb00de01342d485ab0b0a161c2e386370bbe0664006801101fe0e04087839100e6021c4994bdf80da01340af8bbd038a17745eec6850bdd2f6e0198bd986c601825d0cba10bbd2f5e0a782e89777)) (q (ReplayFast.packedGroup 6 0x30be6178094987b0d445d64c3b835619f261ccbb30cf90b5616a8216986f07bc4ea4b61839e2d8261ac33518670fec0744c31839a023a5eacbd5186207f44f54c31853e07dc4e44bd598622f540fe8bf097ab30c422780f701f201ac0248557076e07f45bf8bd513d130c614f8c3103ee2fb2618c29f089e03dc07c806b0092155c1db81f7138a25d45eac38d012e00941c88bd4985f16ac2ca8058985b13441a44c2b891a0f1a614ca03080625a245ec5250a3a0cbc20b8557137e256c4e489cb080615a445e4c2796de24f25bfc9eb126e113c5bf4975939224cc2278974984b158c4f44c23800a015a4aac56912a930862ab89bf1392272c60fc5690ec116c62d8809497630a7c2ac8bb0983b259c22789649837280c2278676982f049c1da89ca982b156438b46778aae19da5f8c55713ce27ac59f844f13d12fb65f8812697a70d341e34787880603722bfcb910aae15643c38877020602a42bf47878f0e0a7c4ad89c90ad2100c2404bc587220e325dbc1b312d725ac4c1438789da0e1a3d0c5570ad2113c3d04bb189da1594440437f853e003c008810306fe071a5d6c04917892e860e68810972b2cfc4fe4b93972627e41d889fe9713169c04a4b7f96de27a25b0c2d3053e202a5aacb9112e2057c33e4b478aae0ecc1db8bb0966f132c4e94b2f8aae0ecc1db89e9167e279a593cb6f127d27865db89fc918f12ec463499d89da21d2343c34b068a0d94209467d96c206622b1c4ed0ac5145e343867d0a2d266615a87c0907b155c2ac883d05620adc43b48538aae1564429888b057621924c3c049034e00a402a497f880626024bacb6f1389255627689fc928f009401389310f72251a411c557104523ce4df8257137923ae4f4825713bd231e1a88336918b01242e086590bc6065c006800316fd170602485990b822eb2449c3bb16a920fe5d0819a907b155c2ac885d056a211a41bc6710c3120b64e7825b12b920ae44885c8902b16bc0e185f38cb217ca3c3c983053e272a3bec1eb134918c630e86308ecf2f4c04a47138b520252380c5b501811b5e4dd829f139d1b1660481468d5f16542d0463b853e070a2f4c06d038506ce0d9807f041a1abc0c785270a3a156c5d18b95050207cc0f681e4836717a40d9820d031e01fc36285270a3a18ec13d899d03de06d44cd463b836617a435782830a32149c10685570ab2042408d824f1672266437586d713c218ea2f4c77f041a01fc28c85570a4e15643c38b27030e1c043578109023609342f482910e2506ce10686c50a32155c293855902e206cc35781091746046c12781e7107e05d441641b38ad61b140b8820d031e01fc02885190aae149c2ac86af02122e8c08d824f03661d9c0ba81e7105a20ac2b882931029079e2ad81e903d6079a3b3c07f107e20f41498571106d06ce293851d04f607bc0d947138ae2224a380c56b0efd1abe03f87130d5e1c02308c6870c211c0638982e90a4e1474106818f00fe183e0f7827a841b01fc362877d12e6183c1068909036a06ac4ba896f04ca25dc1728700841b08345d589428c1f08344a1860f17562422307c77d12e601fc362851d0a4a06d40d5897512de09a430784130d8a1df44b981b512ea154c305460f8efa25cc36281b512ea183c2a98767118a15ac46347678aae1dfc3af84751301183e3be89730d8a06c44b6820d128601040d5896f02c206d44ba8249031a12d403f860f12ee157428c852512fe0fc459787450e021d540a7841b0ecd1df603f877d05961df40f6877f00fe149c28e827905262d1a41dc4750efd1df60f789770e03156438045a58be619642d2460f84ca07bc307477583b22f6a38ec1ef12e5083610687138efe15c438e463b8ab21dfc389871d056a18ea380c77f0e260ad438e420d80fe0834357c2930c15183e4b781ab12e508e63758745017e1aba106c07f017a17a4362897510760a2c11c877d12da2d241068909035a06d44b781ed12e517a628c8527051e09322bfc9670ad225a229dc603053719e42f44299825a042a03fc29900fe1c0415d877e85331564389407f8ab21c4c3808c170e3a0a6c36285190aae149c2ac807f053225dc4ee853b021a02b41264299971207bc0fc829912aa25ca14cc1ef0a32149c3c48b4d1746093400d80150d76061a03fc29b0d8a183c47582d903f207f4151819300fe2d3400d8015031a0a6426d877480ff25cc0d589090afe01fa475c60f180a0a6406c8c1513d5183e14a860b968e1dfa151c987134d0a6e60b85190a4e0a8c125824f017a0a6c30582db0f120b6459b8bed12e607f403f460b8a4e1464127878912ed0a6e14d82950e390a8e151853b8d8a0a1437542a38efe14ec11186c50ad620ec151860f0c261a2434085ff0c1608ec12e8179032623ac2b688fc91d715b447984db11d520ee3bf856d107530661b083c2982b155c28e85250efe1d7c23784750ece30543aa4c178ae21dfa60ac43b0825302e2d78094980b25dc0c78960966f2cdc0c7826701ce02ac4a14b3792a61e244a046418d0e19022f6c5ed166e084a5f7c1c70be219fc2ef8bb5977a2ece25c850e96cb088411d4b398ab22ce25a3c56b0ef92ce60e48b2780362d324f0c1bd05be2e8c283893503a2266a4c7cb8305d11ee62ab8559015a047c08545b58b6a1a142c9408f83fa03cc04787b892d7) (q (ReplayFast.packedGroup 6 0x21ee04a8ba501b91fde2ab838e8c43156444084fd0c411fd63fa87f709f21fe2310c5590c4121b628787cf809212e433e81ab166d024609c806b012118865e7887a8be306ac5da45af83d6272a285c1ab08f3096c46242c583ee2712048c0a904b6300a03dc5570a4614742ac8bd500f6280c0488b3f13ee142c2d782d513d60b145cb812f01f2264c0f78b6713b207e449789b709b212ec3e742c594060b141dc806b0092057c0f784bb08f219f216ac5af00d604e416a45af812e309a16aca030aae2cfc4fb83b9009202542d386830b3a0b544ec8b6f10fa24f216ac557167e0b5450189f70772012404a85ab0cfe18ac2ef81ed140627dc1dc8049136e057c25d819d0672094c12d83fb01da259a285cbd500f6280c2ab8091167e27dc1dc806b139207cc4db84bb0b5e07d44f581390a1516be03d89c9013e07ac4ec450b83e626dc16a8557167e27dc0f58bad08f306ac4ec42d58aae2cfc4fb8351163e27c2048cbd500f6280c03589fd0122027c4ec81ef13d607ac4e484ed053e07b42ac8881013e27640f589c9140626dc0af81c70be219fc2ef80fb05aa13f443f42d5809215645de805306c221b207dc9b71406148c28e855913ee136425d887881232f5403d8a0313fa0ed407d89eb03ea27242768091058b07e44db409197aa01ec50181f5139201ac078855903de27640d587fd012211e43e840fb97aa01ec50180fb03e62ec44e440fb97aa01ec50183b500d604e402480950b521a142f789b701f62724276829f02be071a07dc07b136e2f5450183b500d604e402481eb13b206ac28880950b4e1a0c16a407b97aa03ec03d8621058a142c04b81f916fd142e03d8bd501f618841628893027601ac0248557012a169c341859d0a1607e44e7887d16fd142e0f68620858b04ec035829f03da30442ab838f05ea0bac00f81ed037a2cfc44980490ab6156404a88850b5616b42d785690cfe19c432c862b0c3219cc16282c116de079440889390a16231c10489d29273094c25c81a2918f0124285833704120d444e848859126012404a85a70d0616744ed8557164e21f60e78bc51829188603d80fb17aa188443e809716fe07bc608487d97aa03ec03d862112ea155c1c782f505d62cfc449813b00d6012404a85a70b561a0c33f85910c5621f40f789ef179212ec4d382a3135e26ac0158351036a016243ecbd512ea01245f889ad118e2792310c557071e0bd4175851d167e148c26c8893027601ac0248559053e188404a809712722c9c2b4887d09762f9a310c51d0a46136409d8559110a16b433886190b5619fc315851d0a4613644498049137227e44f9862106a211d419a49ef92ea279c4d88bef13a522162b488848c43156443e82c503261f4a03dc07b0c4207cc0fc89be8c432f5403d897501f6224c09d806b0aae18840fa81eb071e2fc44d689cf05ea12ec04f81ab187a27924f6c4f909fa2f3c07b87a292eb03cc4f6462180f626fc07d855703de0e3c17a8c3e80f703ec5ea8893027601ac02485570ab60e341c78391003e006417582f500f607cc0f68bed138226ec0158351013e25d404a80710b4e0794341859d0c4201e418885070946062a03dc0fb0aae0e3c00f855913de07ac0e4807b18232dbc623407b83962f5428e855701f62cfc29184d9071e0bd4449813b00d601242ac80950b4e1a0c2c88c1d0ad22dbc442806b009202542d386830b3a155c1c6839101ee01ec6088931126a12ec6214c1d809226e44fc89db13e606ac015835100b127be5ea89cb13de025c4ba4885910221f427b8884982b009403c49ef8ad22f54449806b0276012404a85a70d06167428e855701f62cfc29184d90ab22fb44d284bb10fa03dc4ba8025178a01da07dc44f17aa224c09d806b13fe03ec4e289ef13d207e40f78c37188127be5ea844f13fe15a407d89c5053e305223fc44f136615a414f813b0b5a19c430c8655058a0b04129825b183a15f423f819587f603b207dcbd5089e27fc449813b00d601240fa81f303d627a44d989d50ad2027c04a85a90b5a1a1433885c70c3203ec16282c104a6096c16782d3183a26440a880e7021e028c07e40fb97aa224c035813b0092113c0f589d5013e02542d486850b06169c341859103e626cc0d589ff03ea27a42b480fb188612e45f58b2313de0d840158349068a01641fd82eb06aa004c4fd81950812300c60e4c43812a16bc32c86730a22142a61bc09f186d31064d989d517df06ac0484bd580d601242ab8bd518822fbc59f81f7071e27dc4e482f513e200ac1a88b6f127a025c0f881fb13b226dc0e7815f0356070c02c85950be12fbe6208bd500d601244fe81f103f607f40fb89d9136e27ac4e4809f02be06ac09c8c4306fa2fba621c04918710b562fb82d4988301ac2ab813b089e07c40fd81fd03ee31044df8bf113d2273c1c68395071e027c1758bb3179131060fb81fb03e2113c09d8bd500d6155c6218b3f071a2dbc1ca838f05d630fc62380490a1e12e45e489b11882274a5e4c049076e2f246224c47813e025c49a4c45809218ac2ef833706a226bc4e8815f0356066261fc44f027601ac02489751376049c4d289c1012e00941db81ab187d310e0fb81fb03e201244e289d51366027c620c1ab02be156428784b9033219f42ef84770cfe22142f88617038608241604c3f86a2) (ReplayFast.packedGroup 6 0x70427684f90fd6209459f84d88123021c04481f901e627c403d806b01e201242ab85230a3a07d44d281ab0fde1fb428084f90fd61364197812717a22e1404a8be116b902260fe808793e201ec03580490aae20fc04481f3012a16a434285c70bde18dc048821705aa04044ba89e7167e27a42768387070a003c008839101fe071408781cb039e021c49b4101907e01ac14f810302020034053810f0386072c0e781cd13ee0b1216ac217012220fc035804913e202542d486850c6e169c341859d00f6155c16a8975118a27a45b7887d126d0b5610b8091107e01ac02489f1011207cc04a85a90d0a18dc2f785c700f60a7c0818101001a029c08781c30396073c0e682c5133a0b52162c951127e268c0208080842f024441f806b009227c41bf808903e602542d686710caa169c34185f700f6272c4df8217058a270c2bf85f186c230b22bfc9cb00f60fec2408954842f26fc2ab82e1137a0b440da8889111613e410b42c5811207cc4df8091139620fc0358049012a16b433886550b521a1431b85c700f603c4162857f05aa065424042c583e609a445e409183f60226413883f00d6012404a85ad0ce219542d486850c6e169c341859113e201ec2ab808913ce26b459f81ab13d2024459189e500560bbc02c8381069a0e441a483c107f6120c23d89ea812302542d486850c6e12e433e83610be10226413883f00d6012416280950b5a19c432a807b011226e44d88ba5136d0226413883f00d6012416280950b4e1a0c2fb89f100f6155c0d588d510e612e404487ef0aae156428084fd10ea0ad410b408993e206ac0358049012a169c34185910cee27e40448b2300b227cc1a683550692024450048d5858a0dfc0ff4873812a169c34185f70ab2158c33e825302b220f40e481cb0425209e41f806b00920b1404a85ab0cfe177c2d486850bde171c2d386830b2227c4197882710e60a7c4d68975035612ec5de48738a3a148c26c837f00f601ac2ab855910ea21dc081810110e60034053810f0a02070c4a88c1d0396073c0218081127d209e28e82c50a460cbc26c883f13e201ec03580490aae156441389ad137e25d40d584bb119219f4466815909f222060e481cb16b9209e03d82c50a3a148c19784d9107e01ac02480950b5a19c432a8557136a0b1441f851d0a460cbc26c807b0aae220425d88271195220603d837f065e01ac02480950b521a1431b85a70d0616442ab8c1d163e27fc178836d17590b1641f837f00d60b1446a8881172a26b2440c06b009202542d486850bde171c4f8837f00f60a7c0818101001a043c0e181cb039e0734436888091ab20fc16289f103ee049c4d288d5069a01ac02480950b521a1431b837f00f6143c3e785f1878600445b842c5858a27c403d806b009202542d486850b8e17bc2f889ad053e040c080800d021e070c0e581cf039a22064988bdb132d17c62d5867f0bbe01242f842c593e201ec03580490aae07dc4df8139012a23542d4834d06a21a144e085c70c6e2c7c44082c5175b0e0459bc391078527c61bf807b0aae27c459b89db103a20a40fa89bb09da1d7a40ec1f9134e276c2ab85230a3a156c2ac832f097613644648873175a06f427681c113aa20745b781e4975b07d44dd4b3783fa27c61bf806b0092273c09c89f1012a16b43388655166e274c4e789db027201ec4ec8ba58ad211f42418361078d2cde1bf89cf027201ac02489f1012a16a4342863700f62d9c0f989bb166e0b524f8c37f0daf273c03d85570ab207dc36b89f113b120a62ab8828854706d40d582a3135502461fd8409012225a2044c06b009202542d486850c6e171c03d8023000a00040018025070203fc5d2893f0722043c0e58088974b01ac02480950b5619fc2ef807b03562d7c0cb825310792e560af886c8a2f12f428b8668904f209c4644b67865e147429184d90aae273c4d389db13b215a425d88cc91ab01ac4d281ab176624ba467c9d908062572465c55711aa233c28088ca966f273c4ce89da86ff07b41bf49f792aa26762ab8559053e15a443b49558aae15644fb89c914062cfc14f899d13f90b5603d806b1406272416a89fd118b0bc41c3483f827204ec4f5437f83de0dfa2b1c83f01290dfe1bf89eb06fe01ec2ab81f112ea23144f38b3f13d207ac2b148c592ea26b42ab85230a3a0cbc462437f80f60dfc2ab81f11126280c1dc83b5172a24e2462c4d916cd0dfe03d85570ab207c41bf89b7137215a443b829f0ef90dfe09c806b009207c404a85ad0ce219542d486850c6e169c341859100f6155c2ac8b37065e2cfc1bf88c5053e21d44aa8876918b0cbc5cb88c503d6049a5cbc1eb1391231609c807b0ad211f42418bd3090601ec03588c507020e441e24b7f82261e821bfc13900d6012404a85a90d0a18dc2f785c700f616bc33b829f02be0dfc1c0810103860e44039810f0396021c49f4b3780f6155c291851d09b224e459b8b678976232446684f9119526d64db89b90ad2120446683fd066626d41b988a8966f01ec2ab8559140616bc593c29f13e3159c43b49ef8c5226be34286369273155c291851d13ee27e426c8569119a234427b88d4925f012404a85a70d06164402c80030cf9158e2b189be918f15a44fe44818ad21202462c049184522160f589be910304e403d806b001e0bc4081829f0589)))) (q (q (ReplayFast.packedGroup 6 0x7cc2d780490b4e16ac341867f0b2216f40b184ed1386252401382d580ae03741a683fb0685058e2d5867f0b7a169c3418591009225444fc802700ae03741a683fb09a20d1a0acc05300f616fc151809102b2208c0c78163106220a20b1c2a30b7e02440ac818f0a4e1474140816305aa15fe1d983b514050b5659c81cb00de155c2ac810d01462e2c0878823031e012404a85a70b561a0c33f859d0b2216f433b82d50afe251c03a893100aa075440f457f80de012404a85ab0cfe177c2d386830bee16740e58053036606ac10a8b5f09ee20f433e819b06f6000c0ad825b00f2255c0ea892885ab01244ae857f134d058e36b82d482b3014c4c1870f12e625f44bd896f00de0ed403d81ab013e014c0d980490ab202542d385ab0d0619fc2c885df02c6254c12d8563032e13dc0ac888082c706ac04f805302c602ac5ce894282c7014c024898700aa25b4011802b02c60084179897881230a8c2df8053036602440f9870f031e208c31b870f0aae156408680a3031e0cbc5c980530366012434b806f012a16ac33f85bd0b5e1a6c2768c2901b91a6e0248787139116be2d789688d2f01244e2896513fa01b4201887a8d0f27544dd84ed13b50246029807b054616fc343818f1046155c2ac810d01460cbc5c980490d2e02542d5867f0b7a207415185bf0d0e063c34b85570ab2043405185270a3a0a04411832f1726024434d8b3903961eba34bc5250a3a0cbc20b852309b201bc4ff896513fa2fac20186968f5f06ac197851d0a46136402487cd16be2d7425d8bcf0562158a34dc9d5105a2574467806f18050246343818f10460cbc5c980490fde024416a89d500da057c5f58c3a8d0f0cbc28e852309b2014c4c1896f0976014c4b981ab130215a43fc42a383f6014c03d82a288f31ebc3d682b50f790a8e2df869b104e063c2ab8559021a007415189b109961a1a151c5bf0d36209c0c788230aae156408681f70146007415181ab10c2214c34387cf08f22592429c47912c51a1e28e85250d0d1f3e0af806d009212e43e78bbd0766178c4b3865904b61702151c5bf13aa274c416895d054601bc601885310db0fec1a5450b8a16258a430c47912b5214e4dd82a302be1f3a413c05312fa25bc02981f712e2057c0378973013e01ec4c08b4710d91a6e0fd869b031e209c2df882303ee1fbc4ea88319366142c4b2482780a601ea411c09d013e2ee462347ef85e20ec403785570ab20434051818f009202542d385a90b561a0c342867f0b22160c2de85df0fda1fbc40ec95917fe03723f7c5570ab2043405680a3031e01240af8013004e252c4a081ab04b62d8a3f6c5570ab2043405689bb12922e744d2469b80a625f40fd85bf00a625cc029896f035607dc4b8815f076201bc04f804900f630e22dfc0530366155c2ac81f10b7e25dc4ba810d003a1a6c27687eb871e27a234dc8850b7f07b402985570ab21a6c2df8b3f0efb0e3c4bd801d021916fe34d81f10a4e14743be818f050207ac2ab8559021a028c0c780530366012403d82d50dae049c10b89b312ca057c2b4825b01b616fc33885e110c213dc0ce46d78aae156408680a3031e014c0d9804900de0ed427689a512b6096c06d85bf0ce216b404a809d012e26245d1893285ab014c03d85570ab20434051818f0092272c501867700da224c2df86710b5a0b5404a469b8a3a07c4291832f09b2014c024855700f61b5c1bc838f003a0bac17a8b4d12f2260c4c08be506a20ee42b483370d3618ac33f85ab012a025c5b7892a8daf14740f88523065e136402981b30a4e14945c9877d031e0a0420b81eb012201b43e684ed17d627f44b285690dad1f362ab8559021a028c0c7805300f625a461489b904b6300c16ac09d012e0b523bec1eb0e1f014c5db46d78806230a048c51d0a460cbc26c89c90202024233bc04912d215fc4dc4637827a25a44b285af89da256a2bfc25b01b50b564ca8ba3127d04064e584bb134902464e589a512b615a412d885e810f189c2c8407b827a05044b3818f1301014e2ab807b010e027c0488101188e2dbc61b81fd01e620744e981f5137613b43f6805306c2229a080c1ef01230b5403d8087012e04042ab8091126e25d44f58b6f18490dfe4d689750aae148c28e84d913ce12ec464409181220b5603d8087013e04042ab82d5139e276c4dd89d903e615a45b3837f13a50b5603d81010aae16bc44282d503e6307c4e442d58efa04042d7807b0aae0b5449c8b970ad20dfe3f7808700f6155c029836111510b562ab85230a3a0cbc25d84d9119a15a45cb410183e2021c04f86d681230a7c03d80898aae1564387408780f60dfc043808905aa03cc0fc80910772301c0fa8c170356040216ac1fd01110a8e16a89d48113021c03d85570ab2022415188930afe0a7c43a88770a0a280a2e3c2d310c915fe04382a3112627aa151c1fb010e0a8c59789ea854715fc2ac855700f6022414f82a3136e06ac3e6457f810e0a8c41181ab01120a7c2ac807b0aae1f321c3c1cf10190a8e1bf8087054620a416ac3b313b10b1641e88528547021c1bf83b713b1022604380891126280c1dc83b5042f155c4f040919062276a044c08703ee022409383b3139102261db89c8810f0dfc03d89f1010e022407981f901220a8c080c04900a2155c291851d0ab21f343f787ed0a02) (q (ReplayFast.packedGroup 6 0xb940b1810116d601442ab89231216251449082d30ad2222a080c2e50aba04a4093855d025204044ca89930f422eac2c3412785a60dfc093893d022615943ca437f8aae280c49f844f02261e4a080c0511246242c08089208387276c09389d882c707dc029813900d601440ac891d13662714026815f053e2dac4e289d50aae156c2ac81e51276073c04d880d038620442f786850b52025423b89fc82b3014c21c81630a0e0dfc5b5805102b224821bfc29f00a604e403585570ab615640f2838706fe073c04d880d0d26203c227837d136e02540af8814870f01442ab8559128a0e1c4814507853e155c028855b0ab2149448989d9089e2dcc0f1899b101a074449a8033010a2e0c0308b21153e18344a589d113ae0f8c43841638272014448889bb134a272402683b3089e2dac0288911139201ac499809b012a16b4338865502c6054c241848d08f6271c1fd83ff07fa256c4e180e9003a2c72281cb21075d11fe2d680948873014c172843916d615742ad855903ca04a423f829f0a06141c227899316c224f2283c5570ab2219440682d3039e24b2281c5570ab2262c49a89d90226113c3c8447f8aae26ec49989891392044c169844f0f2510e602885570ab22444489890b128a0a7c2e3437f8ab607942ab8559126a24f4227880d16e6141a151c43900c1085e0288557121e241c49189451242096c10b410196fe240a07dc5570ab2212c423837b1089014e0f580528113005c02f40798ece01e2029c053107e01ec4bb405380a2149c28e8053050207c42858101011203ec48b89e9135a25d44b084ed054609644ee837f00a2245c197855717e20d8c031803500662f2c2c3879e86ff0b7c2df42a380a2245c2ab85591096216c07b8be30f1903ee293851d0502156414f80fb136625944ff825b118e213a07dc5270a3a0a0415180fb04b62ec44b442a3853e155c2ac88471096113c2768a02811304040f8850b0a3a0144291855909b2022448b89e9135a279c4ba84bb09da15fc1bf40898a3a07c429184d90202142c29380530502156414f8089136625944ff8beb04b62122044c10103e2022428540fb976226e2044c29f0112113c07d8a02820307c428585270a3a014c14089bf134a256c4e5825b02020cbc2ab89c917da085e2b4885c8203272c291851d13861364080856510bd06ce4ac825512bd014e02981f10a160a8c281821703662f8c0a8421780a607c42858503065e0a8c2ab821713d226345f8897509da0d8c5e680910f3e044c49b4217865e142c5c885db176226cc4c88217009a224c4ce847f06c6025404880991275176e14f832f0aae15644ca8c1b06c62f340488791022624fa2dfc16302a106ce293851d0365140e28182a28aff21e407b81630f45140e28e852309b2140a285c96b04191416310887e81f713b407d450386ee13945a98062854701442ab8559122e2474491829f09da251443a41b385be09e434e80e682c72f2c02f4159889e01442ab8559164e245a093c5570ad2113c3b04053938a07c40298970812300cc03140539392113c6104051812207e42ab855900a20a8c0488053024e07d44b8412782c6014c4b9896f0356155c0288b3f06f202440d985230a3a16fc07984d917ca2ddc3da8b6f0d75014604881f50aae1564285810d002a006c0c781630122014c0d985bf01e61a1c0938ba30d76023c2838187046e014427681cf127501462ab8559021a028c5c5810f0f12058c028808b12921fb40138700824f014402981b30bf213b434540518122049c0fc8050824f049c048405180a2155c2ac82a300a2058c2ab8b3f0122014c024896f12f625cc0d5815901e60ee425d81f516a9014604881f901220144093c12703de208a093c09f0122014c38e4051812207d42bf81630122014c0d9804900a215642df80f30d0e0ee41da8c070a0613ec282812703561f4c0e088248b7f07f4048457f812207d42bf806d00de27122bfc0530366058c048850b03ea07f434380f3009202542d386830b221fb42768bef1365142e04881f503fa1c3a0b1c1ef0123014c2ab8559012225dc086801d0fd6014c04881b302c626b416ac1f3137e13b40fd897482c7014c0488c0502c604fc4f541638b7e02444e7805312ee155c2ac810d015a25344118b9d0b221a0c2d3806f009202541d989ea812316fc029809102c607cc0fd807b0aae2cfc02985590efa155c2ac82d50546014c024897312a62e444c1809f077202542d5867f0c561fdc17582f512f20d444bf833485ab014c024818f12e62e444c1809f077202542d5867f0c561fdc00e82eb05ea25e41a88c3482c7014c03d85bf0aae024459f837900a6058c414897b1362027c0c7850a82c716fc04885570ab2058c151c10d003a0e3a0b1c15906f2014c024898312e625bc5f283b9013e06ac3fb82f512f20d444978589001206620acc557167e014c02481f70fee007417a8b4d12f225cc4bd896f12e200ac1a8809f035601642c886830bb62ed2048c05303660a8c0ac81f30e1e063c31b82a302b207cc38785570ab2043405680a3003a16fc411818f012201240b189f512ca253c4e2802700da0b5404a889313f90b5602485a70b561a0c33f85910b7a0b520b1c2a302b207cc38785570ab2043405680a3003a16fc411818f0122012403781630afe02520b1c0530366) (ReplayFast.packedGroup 6 0x19b228cc6790cc1142e34486668a0f187433a45058c3a196a281c61d0c9d12de30e862489031964339447d8ce2195223cc6710c9911de33885d880271a1400944578d0a188a009c5830025049e04e8049024d115614f8139057d114e0268b62849f14dc12742a98ab20aa21f9c53507e511462ab84528873155c22a43f98aae115a1fbc55708a10fd629984b687e314d41fc43878a6a0fd21bfc53507e10df629a83f6849b14dc12642518a6e0942125c53704950b562988554855b156415642a78ab20a9a06dc37901b50b160288bf682cf14dc0b342c385f60d0a15ec05112450a660288920852f014448f428180a2247212cc0511235095e0288918842f014448a420d80a2244a0f3c05112210726028890e8387014448641b380a2242a0cbc051120d063e028890482c70144481415980a224220a5c051122d04a62f681c4824f1b1402a410187562ca207dc6590c3503c60d481ad1481036e0f7805280ff01fc106409580a2241c48a8259121d01fe2ab807f01b603dc04a40db8ab2141204ac7a713da1e9203fc8d1119613f4464407b8c3a18fa02fc6830b89014e02885190a4e14742ad855900a603c40c7814b00be0b8413d807f00f624744f489d513be259447582d1108202540f989c5038203ec0f281e30f7200cc0b0824d0346018c26e818c812b149c28e8053031e017c13d814b05c201ec4b289d513d2277c1688101136501ee02980f10a4e14740c7805f04f601fc06d82d501b626b402f80db13ba052c4e781a900a603c4602825900a2245c2ab855900f6043400a8ba30a4e14740c7827b00fe02543e3837b0f8903ee2ac8807100a0ad440440db80a6063c0a5805f05c201ec5d18b8b023603c4293851d04f601fc162837d06f6049c0f980db0252155c2ac810d002a025407d81fb04ae23cc27689e281b7156c0f981e500de15644af895d128224a44ad82d1005a026c0e780db1032202c15e8078824f014c07885270a3a063c02f827b00fe052c170807b02522e8c2ae855b024e03ec5a783ae820309640d487c280f7014c0a5805f020201ea04ac55d0ab6140a03dc5270a3a063c13d82e100a2245c4898907122a0b4412b80950f8607cc0d4890e80bf052c02980510aae156403d810d002a017c48e8917025301bc5c5811b021e2e8c0c780511226241c6068903120a012c09e802d025201d42cf86850b52065a094c0510396073c59c891080f7014c028812900a601440ac814b00f607cc17280530202025206dc1f30d2a07ec2d7409580de063c028891317ea241c485804b027a0b4c0b18905014a24841d980950b4e16ac341867f0ba616f40a680db01ba094c23682c4832f02541d9892082c7014448889130ab61ee448181e5039e20642b3892080f7014c028812900a6014403d81598202247203dc053031e149c28e828102960b9408082c501e201fc1be806f031e01ec028890f12262fd4483890b04b604f416980950f8616ac4c2867f0b7a05644828249052d056605280da829707b40f58053031e149c28e82810aae1564086801501e201fc02f814a81f703ec1624127824e06ca0a5c051123a244427681f1124504a6080891681f70dec07d412784ae096c4d540fb81f62142080c55d0aae156402f8b6b002a00d414c407b809601344ac405380a607cc03d81fb0a1501ee03d805303da273c028891703e626fc4f4855d0ab62dcc02f899f03c600d40198bcb007207344a689370202279203dc0f500a607cc03d80510296248a080c3af022a0e4c3c5408982c2062a03dc1fb00a702244be806f00a625dc4b7807b12e60144484855b0ab22dcc0e1896d12e2078c0d281cd08f101ee4bb807b12e601344c08b4700a224241678b7312da069410b8b6b12550226029808913d226b44f5844f139e014448b8b73133e06940e189cf133e155c2ad89bf03c607343d94037806e018a07dc0fb056a215a044c16300a60144044891d13fe27f42b481c300a224745b9812681130224080816300a601440cb812902b2072449081c38ab22dcc0e1805e83930ed409c844f0ad216fc0358051039205440aa810f0242120c482847d014e196c07f861d0b9d07262ab8699181a02540aa85ad090619c432a847c829701444888945133a2482094c14b0251065e09c806b00a2149c28e892313b626e4501804d1126113c1628b7304a60a044d1815102b606940aa810f032e120c2f186590b9a195c07f847b014630ca044c16300a604e40358051059e022448e89b313aa27f45b9804d112626840d2821716d624ea093c9a113aa156c2ac89c503c60a7c5d0408980a60b3c0b180510aae056409381c9121e26dc22785690d322dac04441c9824e0b3c026808916d601444a289210ad2155c3b04089876a052c09c806b0ab615640f38b7303d202240e4421783a6026c5af41e780a225144908c0d0ad202542d686710c321954161848104a60fec0768216824f052c167813900d601444918a0316e6224c0938b6b127d049e4d1809b03a6049a0a5c0510ab2244c5b9814b0387005c01981e70391052e0288b9a8253141c4dd41279372268c02681a516bd040602982e502c604044d989d51322013416980a113fa014448e899113fe04e403585570ab2224c2b48095111621ac2d380f70d061e542e98bcb0296121454f89fa8203014c0b181c300a6))) (q (ReplayFast.packedGroup 6 0x9f2457c3c907cd22b6478856f11b50aa611682c7055122a601e8082914f156411686969147152426c48999132228c2b6856b11c5228e44c88e50ae6239a44cc56f0af215d4480489380320632445c4630bdd22261f488858ace198a440c0b3020d124e249886090ff13e428088ae90fb13e428088ba90f702fc35a487987b614ba25ec333097921de1858b4490eb136426f834290e723742b688d88837109c214841b114521c6213841b0e4d162e1db858a8c3b026430e485d813a0522105c13b04151f1629a87c48f2711843c9416982d22172413c02d104d1426059850890cb02cc073458989761622430c179094d217e00d80150319217613081a28fd705840d145898fd6162242dc15f0339215e23083f290a71dbc39c830d0e8d214642888b109ee22ca428c4fd09f222b2427c3750121212e01a8b2c893f127c010484985e60d0a414c4cb06891e2e3c581ab1051162e035804f07fa04ec2c58506908f12ec0cc484588ce0df2407c11d01051876016861c82b7056c4074841890e158241ec13f08060372418c395163e20b633e832490572ca41e34829834e2b32413c117013201da2e4c48d02a5169e2d385c88c3b045c30e461b805a026430d48258a520df2411c44b0892119c1e7837c903f12cc275450588f614142e1481d86a22c2240ac15f0b7920463c884aa901f06942de4079805e073c03c480d9862079a405c0db0501202629984ef162d201e3168bc116622f1c00380dc8c031804121480588ce19d230dc1170c351fe63fc8ab9022a29ba3fcc117022229b23f7c2f107011fb63f68a09022a28923f6c1170222281a30dc0770c36030a3f5c0110006196a3e9c4f10ac11f3e2008aa68f172b1c0d88adc8cf706940d38a428beb087c0bc84910d0e14fc33d45cd8a8e0b522d2c4f1030619fc12542bf82660afa2c4c5890331142620480e88a0f0bb41a7833481fb006400f8b13070d01d614f81cf00ea03f4000800d0b4901d62e685cb0be6168c2db800300e9082e227810281c704f4071420580de13b40af82050b7a06645ef85e50416141c2844205840a07142fa8bdd0a0e1c4c1088508840b081c102878b0a111aae37386ab017e1d023e6ca8d151e100453d47c78ab215823e2c3cf0f73153429747b58616124c25240f383fa03ca3d9c22b018e093a3d7ca3115ce0d4457447a795b22bac2768af08f4b124c25386810cc91e8e2768ae286330c641e347a182ee12aa3cfc4e5087b10f43be479588761df21f2c56707c91e4e21f837e8f231464301423d843e08f23c6c461086e19d23c5c48118151e261b083448c8f160c32344c3898614ba3c3c5370ac11df62a282d482df2df45d4416d82da05bc297476780da302a22ec38b071e1174341471d80de0ecc2cf470f85be086a380c5770e0215b42b888968e0324042bd889a8aef15cc2b5857711311b5e21a85030b351b1622783808b4b073c03a85a50bd1178e01885e28b6b0d541f185b500ad1abe05280a914a116d62da80c28d37012c43d4699808a008234bc49d0a9614ba34ac15d039a0712349c0b301dd1a2e2a3829105a91a26163822d054d1a1e24884a68d0b11841bf468387ae114206bc0ad0209034e06b801501a50f461e8837e865b0bec1a243238646006419646818b0608ea33fc52b07e919f622d83d107e519e60c1824e8cef0f3c1c34675879e0fca339c31d07e919c60a782e28cdb126c24c80208cd70f441fb46678196093a317c04d0c5e2f045b68bc7001206620c3c015030d198601f80828cbb198409b865c8cc31984551813f1581198609e813902822a9232ec13b02722ada32dc337010e016215fc2d3057d04b6232812c8cb31964581835515fd19661a883531601195e01980828cab02cc082464f87ae11641fb4109815a046c08240bb820a042405d83f68c9b0dd403345c786e6171a250c4a10a5d07765c18121007607740ec80830c46192e23385350ac1191617f82fd0a5d18fe24683be8bb707742ed463b844a092a31bc01b019d18d602b862b8d5e01da312c5b916b1188e06880d7015e092a310c2ed0669187e074801d068518760a4807717d2175230dc5a70b4115f62be81468c33119c1f94245848a0632303c0dd170206722fcc01f064d17de0b2818a8bdf14c42b045ed8806038a2f5c59f16b1178e1f180c28bbf037441580fe82ab2ca40aa45db875602122ecc3a90ac117461d38084875b0bcc19442f98be60712094c06d039a057409441238246158217bc2f905ee14ba0efc03d03be0eb404245cf86d200da2e3c55309d109fe1e38101078509de13b852104fd17165df83368b7f165402a407980d201e22dec04d0cf9158e02685628b13013c2c445b780da18ea2d7c04f182516b60208b3a8557156415540598092016202ac04900a9016e024805a80af012402b405d8092017207ec06b01f901f6034807c838b01b40e240ff80d603fa081c06b02050cde027833680eb01a403a438380de0e0a19ac04f06690cee027833a8673013c19c419d809a06720ccc04d0331066e026819a81c7012c07140dd8096037206fc04b01bd038602580e0870301bc1c0438580de0e1203bc06900ed071e03681c68b571a0433545a98cfe192a2d3c67f0b6d167e3418b888b0f1a0c31a45838c3e181a2bfc61f0bd5159e32e86448acb19742e845558cf2) (q (ReplayFast.packedGroup 6 0x1b40af815b0b7a29540d580371409268653583bb14d108161da82048f6307840e681b10f61174e169859f0ba6302c07d825304d20afc22a8a4f053a29445cf8147014604124cfc13102662676527827114bd266e0738a4e820b043c082499980da2f1a34cc2fb16390bde17b8698932f249c492895900aa295401181610056008417b8a60932b0edc534499396e62952030c01500c120560368814915706940d58a5516e6281243dc39514c113260a08a68898702cc528813b14d107660ec85d0885b1324261442986b620a220dc41b085222ac216873e909b092c5a5874f80820342390c2b50e9e1c8215ac2b50e090ac642682b0898312442604147813a051a367c87b0e951a7e367869f017e1b32195c0450655035601d80d493231a6c40386f5801e0cd215ac2b50de921ee43d86f0817302e4082496d87c60d3c39246bf850a1afa0e8c43f10ad073e0e881cf15151fe63fc896c87f311641fc498d945e13b451c48258226052218ec467063a2094339498b8af21daa36ec6dd0d431be405f86a08cdf029409f80dc8b1f163c33749898c4e1922043c0871269261e1cd83c28edb1bb42b686f08ec3120c1e24661874e1982237c46f0ec21db24c1c8a3067e13aa46ec53f11b922360bc828510cf087c3d245f9802e17e21ebc467063a0dfa180c3d70601204e0c9822304b92036409888d0382219a0f1c55b03c620324c0c049013e11fa465c0a50262232a4bfc45908ca041a4bec55f03c925ee3c68461086e25e6021837e92ef0aec11182a092eb02b4058845092e711a41be497184aa066a2c4c3b90b1125be23383f092db298c5428113150525ae1a782ed02be0ee42e24959805225624b4c02900ad259e12485ac800706ac00149658ad61dca4b1c0a901b9258648c80ce92bf02a407f48c9872a23224aec461091d256e263852e92b306c402a4957880210ba4aac3591091254e012805692a3100439342a7802a0a9a094ca5b14aa04a452c42a7803a0c9a119c233054d253e05980e8929b0bec1a5494b831202244a4c225051e010412646b5801600442de41458e421db40a286b4928f02ac075494581962d2a4a1c47b01fe2dd43294941851e2d2a49fc28f0c7524f608f810692770124617493989a22c8a46ac1690696235400f826b034524de09f83ff123d141e1db8506926b0ec4178833490bb029c09780fe8c6b0d541c986348c83121409a885c8b6b009c2da45ed827e17b2319c6410c6524ce04f80588ce713bc339468388b21a0a1e8c45b07a124c605580e8900f012c40345c58976171442345e18262247a001c5e10b2e01540018198864b010c5a180d08457010c1924219845609320f4c21903d124b6072827c80eb026c03a46f3829e04b215ac2b50de5226e118810c85630ac444d48cd8a9a233242ac18510a9023e106808f02c524ae18b83d306f921e62a48878925324a457b8a7903a22b3a494c929039a074c53b492994e2073c565480d841a014c40681c2811f07d404781cf03cd246e2b5891a9247089c12641878036061a490c2f50041246e48d86f0923f029406e491b85161b2a406c1f51019071627681c48fef1fdc029430186020e22467c0e904f91ee629987b90a66246c46742338a5a14ac119486394922bec0d58aec8897112c14b42b1910e0ac443147b9844a1ee242acb190f96247a426c84d10a9247e062824c912b009c02b486b85e61f2a3e1c86b03822252394c72913321f0a48ec27d016e14ba48dc54d10f11f2e114822b004108be11787ca8ba300fc2e8426384c614ba434c40b080e14ba3e5c23100411ca615b82bb0f9510a639284290e51215643482bb10a921c63d9824f045200823aec0cb04a11d3e158871688df11bc3ae84750e9d108643884208ec31d84236875a909b0adc15a884c922f151c48b4919815e02c42974917846209e248ac2890e41244e22f83f6922311942b0490f8e961cc420e875a8e9b1cf420f874c921b1d2c2b687468f0b15b43c24571921a15ec2b88782921b1c7c2b687208e5f1cbc3a4442b88561cea485c3990ac1229639688a18ada1cc23acc8a10ada2292397c72f083a1d62484c8110475240e468830388ca240a119c3030465241e1798346920b15cc2b5878291af15ec39644bd89ee12f2469c8d311ad240e0a7848e91e71e142b6878091a715b446948ef852a0b8a3d0c30b0f41127e2a4852f093b127424f48eb87b21a5a473c5870b3921ce439856f0af223ba468c8e511a111ce0bd847291cb15e43dec56f0f0511f623f847d08f511ce3de880288df11bc239874c8d7305dc35c48e3892a14fc27b88dd832612fa46dc01f07bd236617b832691ab19141a54885910a12aa468c7690ada1db2210c4210e4922e645c8728919f0f6458c48cd87b214ba45fcb790c5122e620e874e8843108439d48b7860e2d12455c42908561ca244fcb3f081d106e3b5872f084e1d2211ac89f083608d43a4489f916e227c45548b7916e22e4212889c913f107c215889e915722ac20e88be884703a413b4235884610b43934233846608d401048cb81862dec0a448c985ea0e2a463c1750475231600e8019019d1ed6021832687cb0c2c3da83e50cc5230e2ba88dc8653011419448bd880629a23dec1790f7922ee2a3829304f1129618684a49167125428084bc9163087c11d454b8a96) (ReplayFast.packedGroup 6 0x94c43d800304e20994139826d149e29745d782d7132e094c2c885970b7211dc070814d08e229a207dc99f04a621ec001829d045a0afc30b80fb0b2a17044cb8275149d066652d8a5d05ae06d40a182af05ce1af20adc3b914ce21ec1a9815b14b201b40cc8a57115616220ccca6706a607e43f58a5f04d2293c200813d1321056e43d815b03e60ab20cac02910f601642c88581032904ce52c81331331065634a8589136229620adc3530b1226c202ec0e901ce101c20582628013082c0f88a5b0582056c0cc8a5310f6000c02e8a6706e6154c27484b9099629a45318009026a06541fd84030d5d01760f88a5b00ba0b060fd82ad9156295a0ccc0f5140a06640d5820a8333181c533805d90f607dc02e8a590b22082c0018b9908a6094c0738a4f04b607f452f415b83e2296c52e815b06e60662105c1fb14ad056e0f8815a83b70024534415b94ba296c0ad81998332299a02ec0f500b9066643d81fd03ee07ec52f8a5914ae095416881a908a62fcc5cc85fb0b22084c0e68a5516e60176502805d06aa0d4c5308a6305e610a20adc3c714b621ec2468a6914a6002409a81fb14ae01340d481fd03ee297c52c8255181d028e1e18463078d00460868a50801b04d438e4009876e298c1b089588007000c531899514d2004452b81f90022295c0ad8a5f0006298c0518009149e00342f688910022295c09f804b13320ce2006c01114ae07b452d887b04a60024527813f0006298c201801b001a068a008c19914b6000c53181db14d612ec0018a630012293c05181eb03de296452f825b002217b20edc19903e2296a0ccc009149e04fc0018a630806028c43d81db14d6066434d41db90f60024527813f0006298c201819d897622ac0ca419980da07dc52c41958c5e1ad419d415b90f6038e0f68a5a8007002452781030332295c07181950972056c5028009149e000c12d8a5f03de07d452d8a5910f606ac40a419989a206520adc36900c1038e0ad80e314bd056e0ca80030012293c12d8a5709aa2682071c1fd1341037e52f81f514b1000e00a836100060194502400381c6296c43d801d06c20d1425c834301be2cc400189ac820704fc53440df8012293c05183fb01bd038e0048a4f014600740f681ef03d6295c52f8a5906c20d0c1a283fb0972038c008cb8110b50026051801d0166294403584c3001229ac0f881fd03ee07ec52d8a5f14b2295c43d829f009a056c0088a6314d21174532820b07662e3a008c00914d607ec52b81f714b207c452d804d016629440fe8a5f053e21ec261806b0146004408185cb132a11fa008c015001229ac0fd8a5703e2296c0ce81f714b200440af819916562814026887b098602cc528806b089a076c2c9871307620cc45328933163e26920edc44d001229ac0f881fd016a02cc0fb82ad14a2297c52c829f002a296c0fd8a57033a1d9c0af8b2b140a007400d8bdd08ae16dc0e381cb03160e3c25184b514ca2984178837b06a200ac188419d83560672008c00914d607ec52b804d016629440fe8a5f03ee296414f81f114b621ec261806b014600742ee8bf316ea2f1c08183b10021056e0048a6b016e02d42164009898602cc528806b016e02d449389250012296c0f781eb03da297c52c8a5702b6177416084b910b603d412a8a0514ba076c2668a6283b7295c02683b90e26027452982df03b62fec53342c18012296c0f68a57016629440f78a5f03d6296414f80b5055a065453184bb0e21065600e878882b702cc528800914b607bc52f81eb14b20a7c0f68a5702be130c051801d17ba2dd40e3810309da0046226838f14c9002605b80b5003a006c49389250022295c0048a6309a60d2c07281a2801302cc528801114ae07e452f81f314b20a7c261887b00d61a745028049077211fc41b815b14ba0b4400482c082b702d405b801b04d2256c0d14011915621ec26180b314a201ac00e8a6907760044502819514c6056c25c83690689056e0ca8a6310f6056c2e78a54832b21ec25d815b13250046261804d016629440358bc71782302c5b6892f14c612ec42385630022094c0ca833a925f130c0598a5100d602dc05a801d124e2494497834d154124be497893b097200ac4d344d786c22a8222ec45d0695134e26984d70a5d256e492892701da15244ad442d924e249421646af81d2293a093c3610685000609880a300021abc082812692e3132452f4933835624ca4b5c2ed07720d3c25c83370c62166c015870f14a625ac52b81db1156296a4b5c02b05da0ee41a784b9066e18c42cd81ed14b6027c02b470f813a015a0edc0f5140a249c4928a5712d606b40d38a5d14aa1c3c16f815583b605524b5ca57097203d4502897114ba1c3c0f581cb14b22f7c4b584ed136b29844d9c8c914c925c61a983b9136625c40f78a5e936717945cc86310b220cdc002805a936307cc52b4807900e0cd24d6c4d114ad269e5918a60934b00ac5304959876e256453149a380562d6a4acc3bb076629ac53282fb105121ee04f80f514091eb604f89588ecf296452a8a5b03c207343d6460786e630aa19cc1f314b106765958a04801b12e40f98a5903f629ac0258767133212045e080090a1a13b453284d114c60ce419d834d05da21ec1e140098ad229a2003c13d0096096c0038bc718062fcc006819c800f001c00486068b7b))))) (q (q (q (ReplayFast.packedGroup 6 0xefa098c131029106361fb810a83031bdc143871881271ab43a180bf0dd1023621786490b52189c2eb8335012602340a4416f876e12141fe8335131210ba0b6c6290b260cd4046805682c30d841e0415d8766121423d415b86aa1904604870e82ab029c2da414787661b120a0c8130b1e2372099c66d03060152094c0ad020d049601d808280b3060c2af80590cfe093a071c17901c6090a081c01b002a062a07dc31f108903e64a4893e81c71e4425440e1844a0a3c17081ed04f1037e116889a815314cc3e940a3917607b4170405d89e60f0a02cc31706420fbc438405589e20fd2011c0a90bbd00460e0897680130604066824e800f092c12880af00760494041846701a10016056893c80070ad439082b705761c1a000c009000a298c07a8a050146000452b81ab10f6000c25c8b2314c200ac00385bf0c71001e011800514c6000c25c834505d6001c5328a6b00aa25c40fa8a5909da076c59b83828007001c5328a6b004601544b881f514b213b40008a5702be076c05180f5140a06ac0018bbb0bba2f744d781c7053a0f0c1c88385089a03e40084055800e299403781db0146000452b80f5140a06ac43d8059102a015406f40598146000452b887b000e299403780f5140a01240ed800514c606ac25c8b231346298202ac1db0146000452b80f5140a06ac43d80030ac6094c07d4023800a0162003c00514c601540028a6309720d84000800514c6028c1008a6b00ba07fc52f82fb03b6295c43d8003124e24941618b3507f6001c527840d02da0084011805d14be076c051887b0002295c5348569028203d450281ab00921a445ad405d800a298c17d81db01ea2814051800114ae06ac43d81f514b20d84093832d097223245dd85bd14c22e64015859112660d54533840901c501561b0832c80530d841614005800600140498028800b000c00282531336040c07040058002295c02e80f5140a028c0d5819b173216442f2863101c221ec0018055000a0cec1fd80e901c7040c52740e1800600a60148c3301c1017625d805c81c32654051800114ae21ec0ce805c805300a402ec00914d500a6051800114ae293c43d83b9117a0672000c1f914be07cc52c81fb14d6028c43d80f5140a00041a6802914aa01740da8a5d06c20dcc1b68a6314ce29844b5815a80bb0d340f98a5900da07e452f81fb14d621ec07a8a0506c20db45318a61077200ac264893a80b30d84531402980da012401481b1039a057402c85910b3216042fe86950bd2038c10982b309f6167a000c1f314b201b40fc8a5f03f629ac05180f5140a249c492800114c613442f88345065a0bfc53283b509da01743f58253119a05a41378a5d149e04f45d7405d94b2080407a8a0514aa07840d88146800300044d981f314b207ec53584ed000201740fc8a5f014621ec10080f5140a03840998a5502520654169820b14a504ce0b08045096a1fac273818d044a0a4412640e181ea28140018927124a06c40da8a5514ba05843f5826b0209000607a8a0514c20d4402e81f314b2028c10080010fd61ec452a400181ea28145308351005601740fd8a6b077207cc52c806d03f2297c051800114a603840d881b514aa29740ad8553091a208c1e040e190f603d4502893b01c229a202ec1fb14d60ee40f98a5900da07e452f80a310f603d450284b9099e131c0d0819f026629944648a6100560bb41a8805d0cb504ce53583b914b201b410080f5140a13b4178805d0f921f741a88a61026629540f08147839a1eda099c87b01ea28140248003124e249402284b505ee04140c6818b044e29740e587d105a20ae45af405d89720ee443d80f5140a01240018927124a06c40da8a5514ba0414530835112d60cdc5338bc100ba2f1c09e8a4e820b011425a824505ed03ee12d899a8147296c0f68a5701f60d840048a6b03d629640518c19072204140af81ef028e297c1cc83a514ca29841da84ed05de0e0c31c863d17e617cc240885b038e0aec28640fb820a298c0048a6b026607b452b80fb0786028c0aa8391077203d450281eb14b2051c1cc83a514ca29842768351070627bc19b415585e20bb44da40fb86da298417680f5140a0db4530802b069a0ee419b82150c6206b42cd80fa826705bc53180f5140a066453288c914c20d44531819914ca232453082ed001229ac1dc810501ea28140248337042a2f040f7815514be294c0f5809d0265055607a8a05124e24940d3821b02aa29520ccca63001229ac1dc810501ea28141788199013a294c10583370c522f7410d81eb039629640af81c4842b0ee42e2815f03d62962105c0f5140a0d341a983c7091a299a0ccc06f001229ac53183b901ea281402481ef043607ac0e5897114b2302c276815f05f105be0f68a56828f249c4928560820b07b452b84b903e229ac25d8a6316460d84272832d1832028c27783ae81f71c3c52e82df14a5038e0e6821481c304fc0a0899c8003038c0de806d133e02741298049040200040d8819914aa174c0b080e1020a03ec02b41058006008c0158a61124224e453283b114c50386169859101c2185414e82be81f70d344ac8a6881c3000c2c885970c2a11dc22a8147020a2942000ca59133e094c52d887b0006038452f82d301f6082c134826b04c2293c4cb800102dd082e52d80e10332297a070c06d133e) (ReplayFast.packedGroup 6 0xa0c128862300320714222824b0a561454148c1f905210ba600882830912150c28b82d5088a1234174451780221224141854305aa11140f78515891a23ba078c0f1148a13b451d448980220a0c29b84e5030612cc0c284890a2a23bc0a9848d05aa1474594451585ba0b8a244c2830a6e0ba4170848905aa14745948152891311142448081011e1582280c027004a000224ac7df0ada1f821f4cad70f462b7a1bec98d1469053604e814c8667023c170431f8086011412842bb88320d541a9865903622b42155c461049212cc1be85250f0d03ee1f6831501f507065d3803704a1067e428872c8283054c171413387ce0932008c0110832085434581c5052a156c16a85210a86243c126850f0082034400e8347174e04cc43f8ab512a22c3a099c1330a2e292a099c4f910fa140420e88c08023067c0088785033e1e04008c13311420042099c011038204cc26d814107920f94111c56d0ee504ce00881c1052a0fa427285630556019c10b8455042604cc0a0c56d0eb504ce0998140842715b4382413387921504111813305761de424a84f7066507062b6874a82831c2418f87108267088c0a081c1054204cc30941418d6e050436a41338c8616ac09940118e5a1d5c1f4874707920a543c1870307ca084c3b786690ac6184415586d900221c52109c53907920f94459876f09b61dda0cfc19f052a1e0414a898a833f161444c8213088a0b540cf85210a860934287851510a22c422c2c8990426111416a819f0a42150c126850f0a2a2c4443f88b48a2f0d541a98b0b120e2c3a199c3330a2d050624a84f702811606125824d00822cb22b4c30b110a21da2b2c4eb0b4a0fb400445638b4a060c2b182508a2b0104068801d068e2c345d384e5149212d440e44bd897a1dea171c2e305d112f62b6877e87d30a544a082250a8e15a40558b8d09790c7e1838333063d0e1628a83e8849f125428088dc80b3291c52584ed1479002602c8183001219e449583210f9507461c281d102fa093a07dc0fb0499107e352841f0d4d126e0bc88b088b71f2c1254337881a0c5c06442ab844e059c49182ab030a12a218ec3370e8d04ce45b873908b61cda02ac67309360c72004c7b302660154295800887df025c2b240fb8a5a03ea17cc43705f10a4e1f788ac81470a4c05141418a7e05022b4c2251099159601786348a7b04ec4a1415d826a057222dc53d08b5032642a80c88ac7010c311455b928e0864075453b8e16107c386431b8a9214ac18d87ca8a6b0c2c18487328a1b14dc00488d88a0b07443c9445383fa136218dc34109b10c4e1a0850481f708a41f380fb0f95074618d831307ce2c4c0e843f38196114c4b9818507e5035e27c88e8817302e406b824c8a0f1f0c40c450587b2103a064c24b04a203243e5442b84960934081874e87e705fc58943d588d2032c495842b07e60f5458c44fb862e08a41f344818a6a1202278c04301a10906110824089cf246406844d596260dfa269c9130ca9133e0e080f7157d1336365856d0d8d06662b981988937126424d83e6899311642b044c3803e00640c5428f844a0a3c49f894b04f112f6112828f04f50f9e06683e6821725e41f940ad815a042a1f3c0c7004109f6055827c853b0a744674241879202fc12083e6893f0f6424f44a9815a034217fc43705fd10e6231843889030f3c24f42e383de0b8a095c10d025511f6065892288e711cc351447b95362a742018a7c88e702fc36f443989e61e1a133c26701d902ee05d843888e313cc2f7401b8036236a22ec3150415116e24a84bc861f0bb4187445589de118c3c344538196199c29689728857032c333852d07e5093e215824e885b2a4c50881a7151504662218b4880e7198c0398565023110ae29688568853069c555442581960fd2045c08b00ad10865be826c881b032c4b9852d0499102e27284078a860b52202c1b1146d0fd623483f087df15ac46143df89da2be203ac11300e90e3e22c846107bd083e0fc80528017264400588068407080c107882e870b10fc1bdc46107e10da620083ff16090d5e478856d11d90cee02783b9178507962ad81f303c908263ff87bb04121f62152c1f303ea09e2143c3ff04d902e615280b882ef0a1c3df817702f2200a19cc56d0f1d0cde35880bf0dd90cc63d5856d0f51073e0e7800084c32ccc136424584c20912196c2d313de24d2193c53b03750c7e20e8b450c660d5a035c06b089e0ecc23e43118e7a02fc37142ff879e1a1217cc3cf164a1a1217bc7490d6602fc37742898e3e1b1c14486ec8483191c120426f825e09ba0adc02b02b50b9e036898080eb04e403a42d387621fba134c46104d1023e35d808e8583025c4a942bf87fa141a15cc11110b90ade22d866a856b0dd45d342b3823604a2156c3cf12f50a76118891c8523150c43a4287846e11ca102c04d0409085610a872e84eb0bcc17e837c84e7141448f427185861014550426f81322092136c13712c509ae1b2882884d311041f94265879e103a131c4f30f8d098613088f70a0223f2130c4f909fa23d2122c8fb120213dc47f4215842a109421542158e4a107c3934213884222e439f420b88ce0dfa0edc06d0b0907365c6827a838f12c427241c5852a067e125852105a906761e7867506fe010c19382f3081d066e11287b8833315ac400419586e6)) (q (ReplayFast.packedGroup 6 0x138a0e6c28300aa028c12082928257136c09540e5893203920c7c1cd05ed03962a6822f01ca008203fc54d0459015648d827b11e6063c141805500fe063c08c83c280ff063c13e84db050614cc277831716921e54326884100fe0c6a13ec0a3025506d60518356831f06d413e818e836b15d40c7c18f0ed615e40da427d8dca0a2c36041b58f02063e0da84e1078d01fe069818f01e61b3c18e84f900fd06d60518872818f031c0da4277926209da124c2c70491028e48280a311e5090613e89408147151c14188d105aa110c05180070ae1028e13d88d10506151c16a84430512110420c87950146015448682410dc21b7c18a86ea848305e4120856d05ba1d6a144c8d10506151c16a844308821e541448495064215b43f483150ff90c863f383150ff50a2619087e2839f08940e78b4a848305e4120427b851215b413d43218ada1f9213ec2250a8e001c21e81ce84831d5c38a82410d6109ee36589150de1074e46781f901d209ea0e7c1cf03f209f446741cf926209ea000c001039e074c54c431b85c207b418d417b82f61adc0bc86cc863f231413a4231910e15b4441422d846224b2051c22d058e028a02cc0590ec90c6e48b8422862f11045a4429d8a5214b414e4315879210741f2430d858621241d7417b82f61ae216ec56910de09043cb42cb8d9e15b418e42b7844a16040d0854a8557007c449428d887210aa022c535008909ce142849a84a30f4c22e407f971601fa035c13b00d507362b9831c81cb03940e6424b86221aa2124c689055207cc4408276848f244444c4235827e09ca104c6c3051a1c6a101c203041108a629b85f684331e2c51981a5147d080e1018897040608620b2c16509410866103881683df07bc3cc83cd0f3507be1e583c90f3906d6066848083170c5c1f34185839e2a220a0c30d11121292070c0cd01c103c606684d481c32c4c28240d7955e0d4c50f40b98aae1322054c4f701ad01662b78778800f019c0034055859619c2003c00711a207bc02a40458e4a1c8c186872a800f07bc00381410f2a0114293824b046a07bc02285270496093402085570282001c3ca8405066613ac0bf80a900b22cfc40540598a3a14945968416808b05040f78007008a24fc02c854d044a10e40c180b90b02073205cc50d05fd01660a081ef00b20b8400380450a9a08945c68007127e153411280f90a6e16041e782ff0f8a0594257818a80b3001c022854d00b20b740704059808a05040f780070556153411285810c1d01160a081ef000e1e5402c823500b205040f780070f2a02e41708219008a093429685210a56105c0e081fd01e2070426183450f2a07f44c140a981520bfa05cc04503de093429585210a5a01640a0800703da1e5410c81f1082e02e4078c185063613a205cc9830491011602c8041048e05040f78007017201143ca84e881731e54275405983de092c290852d04a2059c0a080070f2a08a417081c1017207d45c38683082e13ac22a8b4109d2132c0a0800703de1e540da805901e108a60f78251049614dc290852d03da14ac0a080070f2a2e1c20b822903e20bfc2738019068a14544c142ab886e25720dac1ef000e05043ca860a828307bc0a0405980b20fa43d381b506f9011629b80448493130c1a24235830613aa114c31f10d508665c3821901cd088e09a8298842b219420841ef852a077e48288f2835b1dbc185874682670fb419240fb86a61fe2065c549167a103a022c17f092e004643c849f0041002650681a5141d001e033800700220024022829501f6032c222412b84461dba07dc0fb081901160038009008a032e14a80558ce207bc5eb4045800e002414a8011088a11a4065840d0eba0cdc23e824d054e17e429380450f0e077c15b812a8013001c00884470196112437984eb07e600242e84011800e004414a82d50606147402a8809077d015600882950815004600384eb07aa085414b8809000e13ac1ea8011096214dc10a829712220efa008c0070606001c2128235052e0efc23584eb09de1e1a003c00702660a54008817f09d50046003829509d601540084133800e0044099829509d60c8425a831707ce21c2099c007052a0044275813300ab01541e14133800e092414a801109d606141558b1308920e1a022c31f05ea04ca003c04504a20044003824b035a13ec1e384610a4e1e1c066822902660c5427a41ad878e0114008824b0a5a0f7c3424045802212f402281ad000e00441e384bd008a145c29b84148a2f11841f6824d0a4e1f2c07d8787062e13d225ec011078e12f4342851f05aa1184292881f0f0d12f61ef83c6880b1dd44c743df891a0b8a0d6c17f01530c5c0994007802206b41258527000e11840548405038a13aa003c1ad00220f7c00341e98ada1b2a003c1e904960944066852b0a4e020c003867308e213aa0d6c1ad03061392202c4410ac904ce3e5813287bf13cc1df41ad8022060c275854305aa11041e34199833219ec51681ab159d06665708405159103c60cc86c880b303c40d481ab00b103c60788af507be2bf2078c1ad01e112264318489035206b45214489946e06d457042e98eaa20ec3af4011802212f20e0c1ed03f20b82008c90511e6004414181c105d2122427280110506092c0e28527088a145622a83c289130ba40e28445091207f428a44898022) (q (ReplayFast.packedGroup 6 0x56e087811b15de2b0c0ad8185078504c6087800509062cc423b826d02622aec08d8ac281e30b0404b862a800b0f1400280dd935226ac0784005878e06045d58a3115d60f1c1a6836115d2001453980db010d001606e8ae7175628c4002810f02422b0c063c15b15dd001601d80c7165a2bac1e3834d155a0dcc1b0837715da2ba451884010366021c49a8a730c5a0494598839104da0cb455d844d000906ce06e8ae700560f1c1a6810f07de29cc090811f15862aec210870e81bb0db41e3400f8c4e16e419a800f01b906be2c88627004218820d4c4850dae1c3a0d2c391078106865968aac833f2e9c518419b895a24620ccc3ff15dd062e5d58a30830b0d8c518418186e62bb20afc46f15dd031e06383c482b3262421940c782b2031c574831904a2082c1e78126818f056457683e1018e2b0c0c08ae7069e0bb40af418386a6021a0c0c39515d6031c561815915da0f840c0835302950606178815f82de2bba063c1591356031c0af416386a61004043c0870581057e5768ae704160f441e782b312622bbc55d8aad07fe098415f415987220f844d582b507da28c4573802b02b2057c57487af061e12dc2cd82c100ae29cc04f81dd15b5057e1af83c682b32b9c15a8a31158602741e3802b069a0d7c02b8ae90b26115c187414b969e28c20a3c64d15d904e61b282fb04e1043608b86250bc103be15f8aee81b70ff457740c5826a2bba04ac5670709023e04e85ea8113103c208807987b6039a03ac4730e4901b6047819880cb0bbc1c9814711ce01da000c0010309013600b8636802300640328559003e013410b8011034607e40f6814b00a60b841068577018a0ac40d784db0386261c0f2808880230064032804d042e00442ab85230a3a007400f81c900da0af403a880b01b62cfc49082c509b2095c25d834f078e0a5c274843b01d6025437f4075803201940268217039201b415e820d035201d4029828103ea30040f34075857a07242ab85230a3a0de459f82c509b212ec3fa406d8ab200740fe81f70296079c5a6825502b207c414f820d03521f02026c0110032019400e801f009a143c0fe81f70996052c02981e7169a0964490815903e2095c106834f130e0a5c0b1860700ea06ca026c06d0022006403285570a46147400e801f009a202c06d8078809b0064032806d03920af402680110ab20834077805305020b340fa82db076a001c0f381e303662fd40af84ed16a2088c0e581da81df155c291851d0032007400f837900f32cfc49082c509b2095c1a785c7052d01b600c80650aae007400f81f303da07e40f3820d0296014c0fd8bf906f224845a6838d057a0b1412b81590722013c1dc8987027201e40b1401180320194175801d003e00440f981a303f607b40fc84d103ce12e415e820d041e09640368bf9169a0cec41f81588023156400e81c9002207f40fb814b03ce2d340ac829f01ce210c12d81968023072400882170aae148c28e8559003a0af40cf84b909b20cbc1a082fb058a014c40582cd03ea043416d80ef041a079c34782048023060400386df0d7e004437b418191ae00440c087d482ff0b3457241578a02015a0a2c56f0df9046652683ff1445041657983ff155d040e027806f07622f1a07cc2a70bf20412079c5b90c4e100c1db86f5107903960728b0681e30e5c48540e586d22acc1fe8ab0811f023c07280f1034a08642008a1e81e328ac2008a1c81cb1e2c0d881ab0f9d023e0478401155210a451040c9874a1582063c3a50c95031639487db0af62002056c1f303da0782051c1c70ac1023e10c8acc80ff117c22840558a3e0a72010cae9076e2bba008c055015a00442ae854d05060894291824d011e09f431d817f004201fc15b80c90682028c229827881470684047407f831610dc078402180aa023c00882830c7609f426e84db16e6008420d844a804301540478011050618ec13e84dd000e136c0c18b73128a055c0d9821b028a08342b582028023023c05680550506004424b819b0c7500460568055044a14dc04788eb0506090411680410022028c02a8021011e02b4112822d018e1d041208041039e0a0c3ca85370206086c044849d0a9621a426f8ba70e5601fc24484270ec501fe3eb857b0fe100860628055011e02b4112828301f224fc29b88eb002305f40088021098e01fa062c055011e02b4003833f01f224fc2a6822912960a3c29481fd1145023e1418055015a03145a581830a9a089407282a50c7603cc5b9821b0a1e079c10682bd02320b4416b814b03662e0c04741198ab2141c40684fd111d03ce31d82250a9a0a941fd8253000e07045b9834d00fe09e40e481e7163203cc175833d04b20ee419a8bbf0b5d03961418055018a02b41208b4b008205fc072819a818b046405680a305061e7c0e740ad8ae202b402a800709ba028c4b28055014602b400384df06ad02b64828055015a0a0c31d81b509660a0c1128b4b018a074c2a3851d0a6e091a0dac283044a2d2c06281d30a8e06d2056c905045e073414180550412090411684b3030614dc44c80b9038209dc12480ad03ea09142878833066208c430584cf11a5090602a82830c7508be0e687008307060c31d41cd80aa0a0c0e6422d80aa0894141824c8413015408c80a3050607340e7c2090ee107362a381ce823301540e680070232) (ReplayFast.packedGroup 6 0xd7406c402b8056043c01182fb00722aec577813b00062a54053802914e62bb42f185b300be03fc226839b071100ae0148a73004a00cc0154023805229cc0128033004600ae1cd808280472bbc5768ae9004a000c54a80391576029c0878023005500965778039157600a45398aed14620e6c0898ae906a601040878761004901061fe8003152a19844828ae707c6056415f4039805229cc1cd8039021e010201cc02914e60e6c020802914e62bbc1cd8aed023a2b0c1c5848500062a5417582f505f62b9c57483e3069e0ff4046402986f200e40148aee807300e4031c36300cd00e60018039005700ac573403995d22bb41bb8015155a000c54a811b15dd00565768003152a018c00a803901d22b9c33b896c823724dc59982be805328c404b802882270d844c3410986be0b0c06a85bb17d20424561809d013200bc5188a73078200cc151410986be30aa079c0970c9a28c206ec35f06c600a65758003152a28c4013802901ba0f041a680570b22189c1b68aed15ce0afc0b08ae881df0f8c3924029946223242418aed00062a540138ae706aa0f8c02b85910b2e189c23c82bf085e2ba41fd802881b30bd44168b4081ab000c54a83fb081219bc55640d186e20e5401a863f1585031e59880c5907a2bba058c003152a2aec08a8a31012e2b9c0aa80ab95da01ee1b9863e8077000c54a839b005e29cc2d085a317d201a404c889108ee01ec55d803b0a121a6455683fb0bc101ee04c8003152a045c097857d04dd00ee574804f15de008409a8712806b00d45188375078500d60018a95013a00d42cb84770076043c08b8a730083020c00c838a8077065424180c4806b02740018a95004e015c1a683c2805f000c54a83910736209c539402b85ea00e41b78830804b000c54a80a7076e0ff429e844d163e2b9c011c2bf117e178a002c3670c3d000e01d8ae9004a000c002802f0046118417f837f07a6049a011c02b155a02ac0128ae700062bb4011884b14620d5401a402f80762ba40158aad004a2b9c0018aed00460014241859708f2010403d834307f60bfc4258a3106aa00ba03dc023000a000c012803b15d20bf4342801900560682020c03b06c22ba2015c03b15d226a44d5802b003a02bc05884d680570094573800315da00ac1a68355033d00ae577802b1576000c576800509060ffc14385c31662140c2cb842f07c2062c01ac023000a26ac1608a7316ae031c092402b804a000c011802b056604241e8804080572bbc09f800315da0ffc01d8ae9004a2b9c0028483158600d4518802b00ca06a42cb8477029a0b3c2bb4035806a2f62020c0d301a201040b3406580561c3a01dc02515ce000c576800509060d3c01d83e100ca2ab44ab864901e62bba032c0050076009417f89308077008c00289ab00ca00ec5398b5700f62ab405580c78872035203dc065000a000c576802515ce0d3c200807b077a1d6203dc00301b20cbc208406580460494539803b865e01945568021007501960018aed004a2b9c1a78023109628c416085910c4e03ba01dc00315da0094573834f000a120c20086210c5a11e4017c905086900960018aed00460094574866114e600bc5758b4f1462036c0c1402f804a2ba40018aed169e28c41a98b4f14620bd41ca80230cc229cc0128ae90582165c23c802f07c20db4115402f80062bb4002848301b610ba012c0250006008c002895506b21e5427883eb02620f5c275402585e60d6c05880af135226ac5504003804600144d489ab005e00ec063800315ce010c1f682f309e20eb411580af08c613bc1868345092e21e2001c005175628c401d8a73004a025c0348049091a2b0c577813500062bac1d982ef0726019455d811300f616c2089caeb00460e04226812880cb044c0324003800a00bc0638023135226ac161840905f2034c0038139044e0894001817e818f0d94017403b800a008c4d489ab16ae04942798840805f0dcc0178ae70046198453983ed00860014577848d1586121c09984a901a20e5455d897515d6044c22786a8805f00142468ac315de04d45d58a31013a00841b98ae9009e0d4401580570b2a1a345e34023805e2b9c0118a7302422b0c08f8abb025e00140878483135226ac5d58a31005602740a485d70b2a015c1a6835515da0f0c1d58840805f008c53981211586047c55d812f0076043c00283a70262052c5748483135226ac04e81490bae11dc2ca802f158a25a43d6835315b62bb4035c5db108100be2e881d903aa2b6c56c802105cd008e0358ac3005e28c40118ae7000a26a44d580c715da0fb41b58841074a12c419140c7821e046c0988ae906a60b04063859682630d641e1411b804a025c1c880770b46031e57784770c8101ae0178a3100462b9c087800502362aec0638aad12620fec34180970092120c58f8aef00d62baa063c137091a2bbc57682870b762dd44af844d089e2c7c575402f80462d3c57340238046025c0c5402380462bb40178305000a043c2418aef175628c42468ac3026a05242eb85d50b2a2fa416080770f5e0e4460c4023821e008c55680c703161064017800506aa03c41f7839115d62e1c498854d06021a0c5a0840e818f043c08d8ac31756031c51840c5818a0522011c199005e043c098862d0b4603bc03b8ae907220e4c5758b41089a056c55d81370045)))) (q (q (ReplayFast.packedGroup 6 0x4e0028ac31462003c57483530155003e0018a95004e008c087800f00422bac57482f1009e0014561806f135226ac043893502da29cc3188b79023a166c55d805b112a029c04f801301822b6c0b98123158a00f42ed4023801a00145618023091a122c577802500422bac0018a9501da039c43286750c9e02d455d824d089e092a012c0051586008c246800d135226ac01280051586008c0a88003128212342e6848b152a19d40c74023800a054c561400f800a2b0c00781530046003c1fd800d135226ac076802580aa000c42b8aed000a2b0c0108a9502a203b44a782a91692250455d83f905ee107c3a680f70a75008e00780050b922b0a007c3fb000a2b0c006802301d2253c05b848d001d008e57480db15d9003e03f815e801b2ba4556800f004600340018a95155a02940108aeb15d20bc41d8804f000a2b0c0378025126a00a42dd89af17d20b4c1c1844d15de113c55d802b021e0474539802d00ee026c03e801315b606fc0f58ad880570d34030810680532ba45568003152a0294062402580062a5405280c70c59008e5568ae900422bac0018a951462009c0128029004624d2014ca3115d2001456183530c0e2bb2012caad15d2003e2018aee801b000c54a8aad014a00845758ae907620e440068ae7072629cc00787af00522bba011c62d0c622cc42cd808b123d003e0018a95014a008457583b1000a2b0c0198657101e2a7c0878abb15da04dc1a784010bc6003c2d9400d955a0e44574800d14e6008c518836f0785008e0108aeb0046058c5764023800a0094561400d955a0e440108aeb15d20ec40028ac300062a544d489ab0cc2047455d8137001a2b6c5a78a31004e027c0118aed004b0dac31f402386a6100402b800f0b210036330803f0bb6048a002caef026a00845758003152a00e45738031005600141a6837506be28c4574809d00ae16540814005805600e45738aef026a00845758003152a00bc0118a7301320e4c413803b0b4216745f4846d1122003401a85e100922ba45568a3101aa0012011c02b0072008c5748025109e1eba011c02b00422bac57783b3026a01bc4d489ab00ba102406a8aad1662012c011847e804b000c54a803915ce00c4577813500422bac012810317821654020402f805e00ac0108aeb00722b9c1778003152a00c457783b3026a0194539806915d200940818035178216544d78381060e010602b8935008228c2034c02115d60ecc0018a95135226ac02e83fb0812035455685bb046a26bc24181a5070101961778393104e239c1c0405d8686006402e85d900bf01741e08911010501761d5805d010900d60108aeb15de0ecc09a806f009e0094389402f80062a5401c8ae700622bbc0108aeb005e2aec0538111089e017c061402f805600e45738aef026a00845758003152a26a44d583c7090600ec539802f013a02845188adb006601aa017c003152a00845758aef026a00e457383c7090600ec539802b005e2ab4427803480770e4c30e40358056121c2418003152a00e4573803100422bac57783b3026a01bc5188049011e2f1c08785951102015c32783f70f5e0f741a1402f80560f1c243848300062a5401c8ae7006200845758aef076604d403789a9014a232c017869b021e29cc1fd840315d20d0c00e801905fa063404182630101008e04e802280570084575803915ce2bbc1d9813500de000c54a8aed07c600ac5188065157600ec2268069006a02cc44083f500e20d3c5748b1b15da00e4573802115d6000c54a8aef00ca2aec034806f076604d40158a31006a00ec226888102862dac096407195de2bb42428143113a25fc247406980422bac037803915ce2bbc1d98135005628c40018a9507c60bbc1a6836302de2ba201dc02115d601bc01c8ae715de0ecc09a8aed005628c40018a9507c61214034864900e20d3401d842e80e32bb40018a9500422bac577803915ce019455d806f076604d40158a3105de00d4038815d0ca626bc59b838080e300844d489ab07f60ff43498ae906860d2417e8697114e134c06f406980422bac037803915ce2bbc1d98135005628c417785870ca20e040ae839100760f0a032c0a70222113c2f1805f8b4e0ae2020caef07fa051a01dc36306ea2ba41fe8aec807300e40108aeb15de0ecc09a806f169e28c402488e5011d00e60018a95021e045c3308a72806b000c54a8aed07c600845758aad014a0244539802f8726186a015c04906aa02744e68064804b026404e8a73004702445184021804200ac5774021807229cc0108ac300062a5408b802515ce00c40118035072200ec51887af01e100ae0108ac3026a00e45398003152a0264011835f00560fec20480d5155a16ec0868be9090600bc1e0403980720e841cf89a91356158201cc021158600d4011402180460084539839b00f50086011864d00420fec03880690046000c54a8a31012e00e417d840915de2ab4052813f0d360eec1358af0807328c41fd802515ce000c57487af035e055a010c02500461934010834d05861eba010c0030046009454a8021157604543268a3115ce00c4078839101610086034802300062a544a78aad014a2bbc09f802b15d2008420180f30d3500ae01183790586042406e4029907a100c2e186310c4100960688023800600a453980250066008c0158ae7073a) (q (ReplayFast.packedGroup 6 0x1aac0248740806308ec3018519114a1b6c3d287a10e8900be5a4800707f603b446884ef08c61384033800707f6136c1a4853100561582014c00707f6000c14a8b490312061c26d84e101d60d2401b802900570a5c0cb840104b100a623184ef0bdd009e2708188804b1a7c103831c803f0b2c540401d8d561b7400e85f5012500761fd83cd062207ba009c6ab0dba08e40bc8866801b0a6414b83ff032d002e5168ad5074a0d445694007899a001c005812b1692000c0058543001a136c26f8903052a0a0c2988013003a007c01280750dba087c014802700620c2c01d8032804f240c005800d004a150c26d84df1692000c29882950026007c14186dd043e05e448440258016137c03389030016003400e80030506150c0bc80130c02179c0dd8211052a14c45a484df09b6007c0698313141a285c1948a13004a085450a8a0b0b162862012c003052a14c42a184df09b6004c00e801f01a605e414186010bce06ec26585111435007e0bc8283007e009c05e826512ce180426884c50386179c51389190376033c01282ad077d007600980030a86136c26f82950a62007400f80bd004f20143c683be803f00fc3968179050618042f381b90376009400f83090e7100961e7880508ce09944b3810b098a26144b0401f807e06742ae801f12ce00bc514401f8082283200ec00305061cb414a831d0e8e06b401a401389be2294028854309be000c14a82830a62004c1e7801d019602f410e80af004e033c18282ad04160efa00ec3cf00a205e418982830cee0c1420784ab1542199410e86808027000c1418b4902f2004c25586650b06090c45886a080270c2c37c888d0e89003600584df00060a0c5a48759000e003400981790df6087c11d80250c061cd428c84ab060a0c2c4b7873a8027002c26d8750801b2d2400182830016136c00380bd00260c1437d800d0ea1004e00189030016136c4b384df174e0a5446280bd000e1d641418b49003a004c37d8751043e009c1a8835506862b5200ec00b000e136c0bc8750802728b4514834f068628aa005c01309c2000c00e8013052a0a0c5a4834d0eda1bec3a9875100161d5a00ec0130a8a2d241b08088802b22a41d485ee8027004c00a84110a8a2d2403c840e802b2d2400a80e7003a0d1200ac0130a8a0d141ec84128027000c14182950eda2d2437d8013047a180c2aa87530eb6093c3aa40138ea62d2400186fb0326240c35382950eda02f405f873b003e00540258661005629d408a8013157900ae0f987eb03da00b449486d0803f0d1c48380fc802b000c48187590d4e02f414a876d017e1cec033875316921bec0c9854f008a005416d80ed0cba1d6c00f802b01ad007e00182db169214c40d1801f02a61fdc1bd84610145005600187590d4e02f414a876d017e1cec0338045002a1984025c37b12de0f02022c0030d4e02f414a876d017e004c39d402b923e170c281856f0861005605e80fb0fd9004e33e8b150c3209a41df400d843e009a005c193043e14fc248817910c2197c33286090a1615fc12e825f097e13040db813d09fe0844005400780060a543b64003808a2d24001804f000e0714270800d03d21c140b887730d0e197c28588e30efd00362b68003800600343b6800709c21dba006c04f038a05c400387bd008a124400682d50a3e1da418186b1002a1d1c23080130c1a123c36c8739028600aa00ac7bd0ed2013c0228491009600341f083c90282005439c404f80061db2025c77d0ead000e001804b16921c0a025c0031692084a024c41d115d000e0018045880e1de4203856d0eed005600384e105aa148428e83030519003600a800d05aa148405e824d080e024c1818058802b02f416a851f001a101c134801511c215e447c4015817a0b5428f800d080e09a42b6856f11bd003616a8521017a09343b6800d000713340c982850382000a006c0451692012c0068015017e0ce200ac049008a2d2400a404b860601145a4814480930b5428f80bd169209a40a28044801b2d2416a8521017a0934006804596921c12021c31f068500262168009036206ac5434041900a03e433b403f969e2e9c33b403d8e2e15b438a403b8db613340bc846300ce00ec251823709e617bc29181c309ca0aac3fb81fd052100ee29884f30a8a10ec3ca888b0a3602e42518237099a019c0bc81c310be227c0298b69082500e632f850b098100d60bc824301c6025430240338af21cfa018c6ab069a0112017c043118a033c0cd87b4805b1fac056402b80e6129a014c20702ea0c9c463402782f212ac3c8823e804b0c240bc881104e5008e08281a7023100860bb87f3104205d441c400582f6001200ac56d10b1004e21f81d1019a038400f817d08b5003e5488a97034e2862006c56d1069001636986e702ea1b0a001c00306c20032001c00f14620014561801315ce00840028ac3185600540098ae700062a54576867701dd0056011801515dd008e0098ae7001e28c40028ac300430d546158aec802b003c5188005158626a44d58015058209fc53940158eb2008457583b3002a004c57382ef0b22161c1c084750e61005600683430032004c573802115d626a44d583910726017c5394013878626ac4d4800515860e94415400f80c60036574800d001e19341bb8014801f26a44d58a31001e1ebc00983a30191) (ReplayFast.packedGroup 4 0x5c4230846501a6157426f82830a621384155885f06560d2c075838f0aa2007c0b2876d05d20874009823f08f6180c42985190b1a124c05485128017000c0b88295000a11942ae855f05060abc16c876d002a0b2401e8b65044217fc5fe82a1037a25f40134005891e13840a78b49000e0fec07684df0002002c07a802b000a17bc0d18017010600b427a40059692000c14a8007099a0fec07682df001601b400281888017000c14a800b0eda053c16f82db09be133400383fb169214c4197894d00a623540068019055609d459580090dba024c3558541032605e401c8686801b137c43680068017053c00182df1692001c1fd80ed09be133414a8bab118a01342d681a3024e01b2002cb4900060b6c16f800707f603b426f8b73005617bc0eb850f03fd000600182950eda001c1fd8b4911a2118c076800108e203d4006400191a20ef40088903005e23440148b490006001c1fd846301da133414a82830a62019c015848f0ac20b6c16f8101074a0e64036819100020fc405e80050486180c14d81b9114a0aec005400180da07cc0698047046602ec01280130f9a00040bc802108ea206a012c0d31502009407240118006001c1fd8903005e23445a48463099a0a54141853106920d0c02185430022191410e88a5000a08ec30285670062))) (q (ReplayFast.packedGroup 2 0xb9400181ed052a034c16584cd000e0fec5a4800f01da1f34011840307fa29fa004c00b000a116423084650aba137c00383fb00062d242988009034605a40b5801b0aa214ba004c0031692001c16f829501a6133400484e1003a1db2005c0050916000c14a8007000200142668b4900160b9422c83fb0402) (q (ReplayFast.packedGroup 1 0x30ac00040038002110c468400191a2000c00083c2800703d4004800b000a11842328001099a001c1fd8003001a0b6413381f9183201b2006c0011832) (ReplayFast.packedGroup 0 0x15c40ef80010aa6077c00182e303be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21474 : (runProg 6 (evenMask 217) (s21474,get4 s21474 0) p21474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h87 h94 h104 h111 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s21474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1182,Z6700,Z1182,Z1182⟩,Z2198,Z3564⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5583 u117 117) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1393,(R Z7050 u111 111),Z1393,Z1393⟩,Z2427,Z3861⟩,⟨⟨Z623,(R (R Z5872 u120 120) u127 127),Z623,Z623⟩,⟨(R u65 Z1703 65),Z7708,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2836,(R (R (R Z4809 u12 12) u76 76) u117 117)⟩,⟨⟨Z907,(R Z6284 u111 111),Z907,Z907⟩,Z1893,Z3318,(R (R (R Z4901 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5302 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1242 57),Z6753,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2247,Z3632⟩,⟨⟨(R u7 Z342 7),(R Z5677 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7167 u111 111),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2556 u117 117),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z689,(R Z6020 u111 111),Z689,Z689⟩,Z1758,(R u121 Z2957 121),(R (R (R Z4837 u12 12) u76 76) u127 127)⟩,⟨⟨(R u87 Z961 87),Z6380,(R u87 Z961 87),(R u87 Z961 87)⟩,Z1960,Z3375,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5418,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6833,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2280,Z3708⟩,⟨⟨(R Z461 u12 12),(R Z5808 u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1577 u23 23),(R Z7367 u111 111),(R Z1577 u23 23),(R Z1577 u23 23)⟩,(R Z2637 u52 52),(R (R (R Z4761 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z725 7),Z6104,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1805,(R u57 Z3034 57),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z1032,Z6464,Z1032,Z1032⟩,(R u104 (R (R Z2078 u72 72) u103 103) 104),Z3428,(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5507 u120 120) u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1369,Z6893,Z1369,Z1369⟩,(R u126 Z2386 126),Z3780⟩,⟨⟨(R Z518 u12 12),(R Z5846 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7584,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u116 Z2706 116),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z6200,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u116 (R u104 Z1850 104) 116),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R Z4882 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z1123 u94 94),(R Z6560 u111 111),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2136,Z3503,(R (R Z5137 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5221 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1197,Z6716,Z1197,Z1197⟩,Z2224,Z3572⟩,⟨⟨(R Z298 u69 69),(R Z5628 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1405,Z7083,Z1405,Z1405⟩,Z2493,Z3881⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5968,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1724,Z7744,Z1724,Z1724⟩,(R Z2848 u23 23),(R (R Z4815 u12 12) u76 76)⟩,⟨⟨(R Z912 u84 84),Z6304,(R Z912 u84 84),(R Z912 u84 84)⟩,(R (R Z1919 u69 69) u103 103),Z3326,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5307 u117 117) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1270 121),Z6798,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2254,Z3644⟩,⟨⟨(R u1 Z398 1),(R Z5686 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u94 94),Z7204,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R Z702 u94 94),Z6036,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1762,(R u121 Z2961 121),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨Z975,Z6410,Z975,Z975⟩,(R u104 Z1965 104),Z3384,(R Z5054 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5426,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1328,Z6844,Z1328,Z1328⟩,(R Z2293 u76 76),Z3725⟩,⟨⟨Z483,(R Z5828 u117 117),Z483,Z483⟩,⟨(R u87 Z1581 87),Z7497,(R u87 Z1581 87),(R u87 Z1581 87)⟩,(R u116 Z2644 116),(R (R (R Z4766 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z780 u12 12),Z6124,(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R Z1816 u67 67) u103 103),(R u121 Z3058 121),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z6484 u111 111),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u57 Z2086 57),Z3445,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5519,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,(R Z6898 u111 111),Z1375,Z1375⟩,(R u126 Z2393 126),Z3786⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5856 u127 127),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7590,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z6232,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u116 Z1854 116),Z3231,(R (R (R Z4886 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z1128 u94 94),Z6580,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2161 u46 46) u58 58),Z3512,(R (R Z5164 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5234 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1201,Z6737,Z1201,Z1201⟩,(R Z2237 u111 111),Z3591⟩,⟨⟨(R u7 Z310 7),(R (R Z5647 u117 117) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1424,(R Z7092 u111 111),Z1424,Z1424⟩,(R u57 Z2509 57),(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z653,Z5984,Z653,Z653⟩,⟨Z1735,Z7765,Z1735,Z1735⟩,(R u64 Z2887 64),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨Z917,Z6328,Z917,Z917⟩,Z1924,Z3351,Z4971⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5311 u120 120) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1277 121),Z6808,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2265 u12 12),Z3651⟩,⟨⟨(R u65 Z422 65),(R Z5701 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,Z7241,Z1554,Z1554⟩,(R u116 Z2598 116),(R (R (R Z4748 u12 12) u76 76) u120 120)⟩,⟨⟨(R u7 Z710 7),Z6052,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1771,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4848 u12 12) u76 76) u127 127)⟩,⟨⟨Z982,Z6424,Z982,Z982⟩,(R u7 Z1990 7),Z3390,(R Z5061 u84 84)⟩⟩,⟨⟨⟨Z141,Z5432,Z141,Z141⟩,⟨(R Z1340 u94 94),Z6885,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2342 u111 111),Z3750⟩,⟨⟨(R Z488 u76 76),(R (R Z5834 u117 117) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1611,Z7539,Z1611,Z1611⟩,(R u116 Z2649 116),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z6168,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,Z1822,(R u116 Z3106 116),(R (R Z4870 u12 12) u76 76)⟩,⟨⟨Z1082,Z6504,Z1082,Z1082⟩,(R u121 Z2115 121),Z3456,(R (R Z5111 u84 84) u117 117)⟩⟩,⟨⟨⟨Z247,Z5543,Z247,Z247⟩,⟨Z1384,Z6955,Z1384,Z1384⟩,Z2406,Z3823⟩,⟨⟨Z599,(R Z5862 u127 127),Z599,Z599⟩,⟨(R u1 Z1672 1),Z7596,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2816 126),(R (R (R Z4798 u12 12) u76 76) u127 127)⟩,⟨⟨Z864,Z6248,Z864,Z864⟩,(R u116 Z1858 116),(R u64 (R u62 Z3268 62) 64),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z6620 u111 111),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,Z2183,Z3521,(R (R Z5180 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5246 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1210 87),(R Z6745 u111 111),(R u87 Z1210 87),(R u87 Z1210 87)⟩,Z2242,Z3610⟩,⟨⟨(R u7 Z336 7),(R (R Z5651 u120 120) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1444 u76 76) u84 84),Z7107,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u121 Z2541 121),(R Z4645 u127 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6000,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1749,(R u121 Z2950 121),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R Z940 u23 23),Z6356,(R Z940 u23 23),(R Z940 u23 23)⟩,(R u104 Z1953 104),Z3357,Z5012⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5407 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1302,Z6817,Z1302,Z1302⟩,Z2273,Z3665⟩,⟨⟨(R u65 Z430 65),Z5772,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1565,Z7300,Z1565,Z1565⟩,Z2613,(R (R (R Z4752 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z719 7),Z6076,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1790,(R u57 Z3030 57),(R (R (R Z4856 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z994 u52 52),Z6448,(R Z994 u52 52),(R Z994 u52 52)⟩,(R u7 Z1996 7),Z3422,(R (R Z5070 u84 84) u120 120)⟩⟩,⟨⟨⟨Z164,(R Z5470 u120 120),Z164,Z164⟩,⟨Z1349,Z6889,Z1349,Z1349⟩,(R u126 Z2377 126),Z3756⟩,⟨⟨Z493,(R Z5840 u120 120),Z493,Z493⟩,⟨Z1637,Z7568,Z1637,Z1637⟩,Z2665,(R (R (R Z4781 u12 12) u76 76) u120 120)⟩,⟨⟨Z811,Z6184,Z811,Z811⟩,(R u104 Z1845 104),(R u126 (R u121 Z3157 121) 126),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨Z1114,(R Z6524 u111 111),Z1114,Z1114⟩,(R u121 Z2123 121),Z3472,(R Z5125 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5577 u117 117),Z270,Z270⟩,⟨Z1389,Z6988,Z1389,Z1389⟩,Z2417,Z3830⟩,⟨⟨Z615,(R (R Z5867 u120 120) u127 127),Z615,Z615⟩,⟨(R u65 Z1695 65),Z7691,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2827,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z879,Z6264,Z879,Z879⟩,Z1871,(R u64 (R u62 Z3278 62) 64),(R (R (R Z4897 u12 12) u76 76) u127 127)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z6652,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,Z2188,Z3546,(R (R Z5186 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5207 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1193,(R Z6708 u111 111),Z1193,Z1193⟩,Z2207,Z3568⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5584 u120 120),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1394,Z7061,Z1394,Z1394⟩,Z2454,Z3866⟩,⟨⟨Z625,Z5956,Z625,Z625⟩,⟨Z1706,Z7714,Z1706,Z1706⟩,Z2837,(R (R (R Z4810 u12 12) u76 76) u120 120)⟩,⟨⟨Z908,Z6292,Z908,Z908⟩,Z1894,Z3319,(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5303 u117 117),Z35,Z35⟩,⟨(R u57 Z1248 57),Z6757,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2248,Z3633⟩,⟨⟨Z387,Z5678,Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),Z7179,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2560,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z693,Z6028,Z693,Z693⟩,Z1759,(R u121 Z2958 121),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6400,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u104 Z1961 104),Z3376,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5419,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6835,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2285,Z3710⟩,⟨⟨(R Z462 u12 12),(R Z5810 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1578 u23 23),Z7413,(R Z1578 u23 23),(R Z1578 u23 23)⟩,(R u116 Z2640 116),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨Z758,Z6108,Z758,Z758⟩,(R (R Z1813 u67 67) u103 103),(R u121 Z3046 121),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R Z1044 u23 23),Z6468,(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),Z3430,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5508 u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1370,Z6894,Z1370,Z1370⟩,(R u126 Z2388 126),Z3782⟩,⟨⟨Z519,(R Z5850 u120 120),Z519,Z519⟩,⟨(R (R Z1655 u94 94) u128 128),Z7587,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z6208,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u104 Z1851 104),(R u64 Z3219 64),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R Z1124 u94 94),Z6568,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2151,Z3505,(R (R Z5154 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5222,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1198,Z6732,Z1198,Z1198⟩,Z2225,Z3575⟩,⟨⟨(R u7 Z304 7),(R Z5631 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1409,Z7084,Z1409,Z1409⟩,(R u104 Z2495 104),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z650 u69 69),Z5972,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1726,Z7747,Z1726,Z1726⟩,(R Z2850 u23 23),(R (R Z4816 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),Z6308,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3328,Z4926⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5308 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1271 121),Z6799,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2256,Z3645⟩,⟨⟨(R u65 Z415 65),Z5691,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u94 94),Z7216,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R Z703 u94 94),Z6040,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1763,(R u121 Z2962 121),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨Z976,Z6412,Z976,Z976⟩,(R u104 Z1966 104),Z3385,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5427 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1336 u94 94),Z6847,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R Z2294 u76 76),Z3727⟩,⟨⟨Z485,(R Z5829 u120 120),Z485,Z485⟩,⟨(R u87 Z1584 87),Z7508,(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R u116 Z2645 116),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩,⟨⟨Z782,Z6128,Z782,Z782⟩,(R (R Z1817 u67 67) u103 103),(R u121 Z3059 121),(R (R (R Z4867 u12 12) u76 76) u127 127)⟩,⟨⟨Z1076,Z6492,Z1076,Z1076⟩,(R u57 Z2089 57),Z3446,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5520 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1376,Z6900,Z1376,Z1376⟩,(R u126 Z2394 126),Z3787⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5857 u117 117) u120 120),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1659,Z7591,Z1659,Z1659⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R (R Z4795 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z853 65),Z6236,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u104 Z1855 104),(R u64 (R u62 Z3265 62) 64),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z6592 u111 111),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,Z2171,Z3515,(R Z5167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5242,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1203 u23 23),Z6740,(R Z1203 u23 23),(R Z1203 u23 23)⟩,(R Z2238 u111 111),Z3593⟩,⟨⟨(R u7 Z315 7),(R Z5648 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1427,Z7096,Z1427,Z1427⟩,(R u57 Z2512 57),Z4197⟩,⟨⟨Z654,Z5988,Z654,Z654⟩,Z1740,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z4822 u12 12) u76 76) u117 117)⟩,⟨⟨Z926,(R Z6340 u111 111),Z926,Z926⟩,Z1931,Z3352,Z4983⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5312 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1279 121),Z6811,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2266 u12 12),Z3653⟩,⟨⟨(R u65 Z424 65),(R (R Z5704 u117 117) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1556,(R Z7245 u111 111),Z1556,Z1556⟩,(R u116 Z2599 116),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z6056,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1773,(R u126 (R u121 Z2996 121) 126),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨Z984,Z6428,Z984,Z984⟩,(R u7 Z1992 7),Z3412,(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z160,Z5435,Z160,Z160⟩,⟨Z1341,Z6886,Z1341,Z1341⟩,(R Z2344 u111 111),Z3752⟩,⟨⟨(R Z489 u76 76),(R Z5835 u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1614,Z7542,Z1614,Z1614⟩,Z2655,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z6172,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,Z1827,(R u116 Z3117 116),(R (R Z4871 u12 12) u76 76)⟩,⟨⟨Z1088,Z6508,Z1088,Z1088⟩,(R u121 Z2117 121),Z3469,(R (R Z5114 u84 84) u127 127)⟩⟩,⟨⟨⟨Z267,Z5561,Z267,Z267⟩,⟨Z1385,Z6961,Z1385,Z1385⟩,Z2407,Z3824⟩,⟨⟨Z602,(R (R Z5863 u117 117) u120 120),Z602,Z602⟩,⟨(R u65 Z1689 65),Z7614,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2818 126),(R (R Z4799 u12 12) u76 76)⟩,⟨⟨Z866,Z6252,Z866,Z866⟩,(R u116 (R u104 Z1861 104) 116),(R u64 (R u62 Z3275 62) 64),(R (R (R Z4893 u12 12) u76 76) u127 127)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z6628,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,Z2185,Z3524,(R (R Z5182 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6747,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,Z2243,Z3611⟩,⟨⟨(R u7 Z337 7),(R Z5652 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7145,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u121 Z2542 121),(R Z4707 u127 127)⟩,⟨⟨Z679,Z6004,Z679,Z679⟩,Z1753,(R u121 Z2952 121),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R Z942 u23 23),Z6360,(R Z942 u23 23),(R Z942 u23 23)⟩,(R u104 Z1954 104),Z3359,Z5013⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5412 u117 117) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6818,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2274,Z3666⟩,⟨⟨(R u65 Z431 65),(R Z5780 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1566,Z7322,Z1566,Z1566⟩,Z2632,(R (R (R Z4754 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z720 7),Z6080,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1791,(R u57 Z3031 57),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R Z996 u52 52),Z6452,(R Z996 u52 52),(R Z996 u52 52)⟩,(R u7 Z1997 7),Z3424,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5484 u117 117),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1358,Z6890,Z1358,Z1358⟩,(R u126 Z2380 126),Z3757⟩,⟨⟨(R Z514 u12 12),Z5841,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1638,Z7578,Z1638,Z1638⟩,(R u116 Z2694 116),(R (R (R Z4783 u12 12) u76 76) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6188,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u116 Z1847 116),(R u126 Z3197 126),(R (R (R Z4875 u12 12) u76 76) u127 127)⟩,⟨⟨Z1115,Z6532,Z1115,Z1115⟩,(R u121 Z2125 121),Z3498,(R (R Z5126 u84 84) u127 127)⟩⟩,⟨⟨⟨Z271,(R Z5578 u120 120),Z271,Z271⟩,⟨Z1390,Z7039,Z1390,Z1390⟩,Z2423,Z3833⟩,⟨⟨Z618,(R Z5868 u127 127),Z618,Z618⟩,⟨(R u65 Z1698 65),Z7693,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2828,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨Z882,Z6268,Z882,Z882⟩,Z1879,(R u64 (R u62 Z3279 62) 64),(R (R (R (R Z4898 u12 12) u76 76) u117 117) u120 120)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z6660,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,Z2189,Z3547,(R (R (R Z5187 u84 84) u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5208,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1194,Z6713,Z1194,Z1194⟩,Z2217,Z3569⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5585 u120 120) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1396,Z7075,Z1396,Z1396⟩,Z2461,Z3868⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5960,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1712,(R Z7715 u111 111),Z1712,Z1712⟩,Z2839,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩,⟨⟨Z910,Z6296,Z910,Z910⟩,Z1895,Z3320,(R (R (R Z4903 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5304 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1265 121),Z6764,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2250,Z3641⟩,⟨⟨(R u1 Z389 1),(R Z5679 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,(R Z7185 u111 111),Z1485,Z1485⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z696,Z6030,Z696,Z696⟩,Z1760,(R u121 Z2959 121),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z971,Z6404,Z971,Z971⟩,(R u104 Z1962 104),Z3378,(R (R Z5051 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5420,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,Z6838,Z1316,Z1316⟩,(R Z2290 u76 76),Z3713⟩,⟨⟨Z472,(R Z5812 u117 117),Z472,Z472⟩,⟨(R Z1579 u23 23),Z7491,(R Z1579 u23 23),(R Z1579 u23 23)⟩,(R u116 Z2642 116),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩,⟨⟨Z774,Z6112,Z774,Z774⟩,(R (R Z1814 u67 67) u103 103),(R u121 Z3047 121),(R (R (R Z4864 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z1046 u23 23),Z6472,(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),Z3441,(R Z5091 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5513,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1372,Z6895,Z1372,Z1372⟩,(R u126 Z2390 126),Z3783⟩,⟨⟨Z535,(R (R Z5851 u120 120) u127 127),Z535,Z535⟩,⟨(R (R Z1656 u94 94) u128 128),Z7588,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z6212,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u116 Z1852 116),(R u64 Z3220 64),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R Z1126 u94 94),Z6572,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2157 u46 46) u58 58),Z3506,(R (R Z5156 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5227,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1199,Z6734,Z1199,Z1199⟩,Z2230,Z3579⟩,⟨⟨(R u7 Z306 7),(R Z5643 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1412,Z7088,Z1412,Z1412⟩,(R u104 Z2498 104),(R (R Z4003 u12 12) u76 76)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5976,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1729,Z7750,Z1729,Z1729⟩,(R Z2851 u23 23),(R (R Z4817 u12 12) u76 76)⟩,⟨⟨(R Z914 u84 84),Z6316,(R Z914 u84 84),(R Z914 u84 84)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3335,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5309 u117 117) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1274 121),Z6802,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2259,Z3647⟩,⟨⟨(R u65 Z418 65),(R Z5698 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1499,Z7217,Z1499,Z1499⟩,(R u116 Z2589 116),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z704 u94 94),Z6044,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1764,(R u121 Z2963 121),(R (R (R Z4846 u12 12) u76 76) u120 120)⟩,⟨⟨Z978,Z6416,Z978,Z978⟩,Z1969,Z3386,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5429,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1337 u94 94),Z6865,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2295,Z3729⟩,⟨⟨Z486,(R Z5831 u127 127),Z486,Z486⟩,⟨(R (R Z1602 u79 79) u127 127),Z7515,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u116 Z2647 116),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),Z6136,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1818,(R u121 Z3060 121),(R (R Z4868 u12 12) u76 76)⟩,⟨⟨Z1077,Z6496,Z1077,Z1077⟩,(R u57 Z2095 57),Z3447,(R Z5107 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5528 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1378,Z6925,Z1378,Z1378⟩,Z2402,Z3789⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5860 u120 120),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u1 Z1663 1),Z7593,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2735,(R (R (R Z4796 u12 12) u76 76) u120 120)⟩,⟨⟨(R u65 Z854 65),Z6240,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u116 (R u104 Z1856 104) 116),(R u64 (R u62 Z3266 62) 64),(R (R (R Z4888 u12 12) u76 76) u127 127)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z6600,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,Z2177,Z3517,(R (R Z5168 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5243 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1205 u23 23),Z6741,(R Z1205 u23 23),(R Z1205 u23 23)⟩,(R Z2240 u111 111),Z3606⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5649 u117 117) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1433,Z7097,Z1433,Z1433⟩,(R u57 Z2518 57),(R Z4453 u117 117)⟩,⟨⟨Z657,Z5992,Z657,Z657⟩,Z1743,(R u57 Z2945 57),(R (R (R Z4823 u12 12) u76 76) u120 120)⟩,⟨⟨Z932,Z6348,Z932,Z932⟩,(R u104 Z1951 104),Z3353,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5324 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1280 121),Z6812,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2267 u12 12),Z3661⟩,⟨⟨(R u65 Z427 65),(R (R Z5706 u120 120) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,Z7256,Z1557,Z1557⟩,(R u116 Z2602 116),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨(R u7 Z714 7),Z6060,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1787,(R u126 (R u121 Z2997 121) 126),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨Z987,Z6436,Z987,Z987⟩,(R u7 Z1993 7),Z3413,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5441,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1346,Z6887,Z1346,Z1346⟩,(R Z2345 u111 111),Z3754⟩,⟨⟨Z491,(R (R Z5836 u120 120) u127 127),Z491,Z491⟩,⟨(R u64 Z1615 64),Z7548,(R u64 Z1615 64),(R u64 Z1615 64)⟩,Z2658,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z6176,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,Z1833,(R Z3120 u128 128),(R (R (R Z4872 u12 12) u76 76) u117 117)⟩,⟨⟨Z1108,Z6512,Z1108,Z1108⟩,(R u121 Z2119 121),Z3470,(R Z5115 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5562 u117 117),Z268,Z268⟩,⟨Z1387,Z6967,Z1387,Z1387⟩,Z2413,Z3825⟩,⟨⟨Z605,(R Z5864 u117 117),Z605,Z605⟩,⟨(R u65 Z1692 65),Z7633,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z875,Z6256,Z875,Z875⟩,(R u104 Z1862 104),(R u64 (R u62 Z3276 62) 64),(R (R (R Z4894 u12 12) u76 76) u117 117)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z6632,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,Z2186,Z3525,(R (R Z5183 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5287,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z6750,Z1235,Z1235⟩,Z2244,Z3613⟩,⟨⟨(R u7 Z339 7),Z5665,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,(R Z7149 u111 111),Z1447,Z1447⟩,(R u121 Z2547 121),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨Z680,Z6008,Z680,Z680⟩,Z1755,(R u121 Z2954 121),(R (R (R Z4834 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z943 u23 23),Z6364,(R Z943 u23 23),(R Z943 u23 23)⟩,Z1957,Z3372,Z5021⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5413 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6819,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2276,Z3668⟩,⟨⟨Z440,(R Z5795 u127 127),Z440,Z440⟩,⟨Z1569,Z7328,Z1569,Z1569⟩,(R Z2634 u52 52),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z6092 u111 111),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1793,(R u57 Z3032 57),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z1023,Z6456,Z1023,Z1023⟩,(R u104 Z2067 104),Z3425,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5487 u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1363,Z6891,Z1363,Z1363⟩,(R u126 Z2382 126),Z3763⟩,⟨⟨(R Z515 u12 12),(R Z5842 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1640,Z7581,Z1640,Z1640⟩,(R u116 Z2695 116),(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z6192,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1848,(R u126 Z3198 126),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨Z1118,Z6536,Z1118,Z1118⟩,(R u121 Z2126 121),Z3500,(R (R Z5134 u84 84) u117 117)⟩⟩,⟨⟨⟨Z272,(R Z5580 u127 127),Z272,Z272⟩,⟨Z1391,Z7045,Z1391,Z1391⟩,Z2425,Z3835⟩,⟨⟨Z620,(R (R Z5869 u117 117) u120 120),Z620,Z620⟩,⟨(R u65 Z1700 65),Z7696,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2830,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨Z895,Z6272,Z895,Z895⟩,Z1885,(R u64 (R u62 Z3280 62) 64),(R (R (R Z4899 u12 12) u76 76) u117 117)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z6664 u111 111),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,Z2194,Z3550,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5209,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1195,Z6715,Z1195,Z1195⟩,Z2219,Z3570⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5586 u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1399,Z7082,Z1399,Z1399⟩,(R u104 Z2491 104),Z3875⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5964,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1723,(R Z7727 u111 111),Z1723,Z1723⟩,Z2842,(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R Z911 u84 84),Z6300,(R Z911 u84 84),(R Z911 u84 84)⟩,Z1897,Z3322,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5306 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1268 121),Z6793,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2253,Z3642⟩,⟨⟨(R u1 Z392 1),(R Z5683 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u94 94),Z7202,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R Z701 u94 94),Z6032,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1761,(R u121 Z2960 121),(R (R Z4840 u12 12) u76 76)⟩,⟨⟨Z973,Z6408,Z973,Z973⟩,(R u104 Z1963 104),Z3382,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨Z87,Z5423,Z87,Z87⟩,⟨Z1322,Z6842,Z1322,Z1322⟩,(R Z2292 u76 76),Z3715⟩,⟨⟨Z476,(R (R Z5813 u117 117) u127 127),Z476,Z476⟩,⟨Z1580,Z7494,Z1580,Z1580⟩,(R u116 Z2643 116),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120)⟩,⟨⟨(R Z779 u12 12),Z6120,(R Z779 u12 12),(R Z779 u12 12)⟩,(R Z1815 u67 67),(R u121 Z3048 121),(R (R (R Z4865 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z1049 u23 23),Z6480,(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),Z3443,(R Z5094 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z5516,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1373,Z6897,Z1373,Z1373⟩,(R u126 Z2391 126),Z3784⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5852 u127 127),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1657 u128 128),Z7589,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z6224 u111 111),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1853,(R u64 Z3221 64),(R (R (R Z4885 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z1127 u94 94),Z6576,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2159 u46 46) u58 58),Z3509,(R (R Z5162 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5231 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1200,Z6735,Z1200,Z1200⟩,(R Z2236 u111 111),Z3589⟩,⟨⟨(R u7 Z308 7),(R Z5644 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1421,Z7091,Z1421,Z1421⟩,(R (R Z2503 u111 111) u128 128),(R Z4171 u84 84)⟩,⟨⟨Z652,Z5980,Z652,Z652⟩,⟨Z1734,Z7753,Z1734,Z1734⟩,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z4818 u12 12) u76 76)⟩,⟨⟨(R Z916 u84 84),Z6324,(R Z916 u84 84),(R Z916 u84 84)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3339,(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5310 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1276 121),Z6806,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2264 u12 12),Z3649⟩,⟨⟨(R u65 Z421 65),(R Z5699 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,Z7220,Z1553,Z1553⟩,Z2596,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩,⟨⟨(R u7 Z707 7),Z6048,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1765,(R u121 Z2964 121),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨Z981,Z6420,Z981,Z981⟩,Z1975,Z3388,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5430 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1339 u94 94),Z6884,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2310,Z3732⟩,⟨⟨(R Z487 u76 76),(R (R Z5832 u117 117) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1606,Z7518,Z1606,Z1606⟩,(R u116 Z2648 116),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z800,Z6148,Z800,Z800⟩,Z1820,Z3071,(R (R Z4869 u12 12) u76 76)⟩,⟨⟨Z1079,Z6500,Z1079,Z1079⟩,(R u121 Z2112 121),Z3449,(R Z5110 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5531 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1381,Z6939,Z1381,Z1381⟩,Z2404,Z3792⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5861 u120 120) u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u1 Z1666 1),(R Z7594 u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2815 126),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z6244,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u104 Z1857 104),(R u64 (R u62 Z3267 62) 64),(R (R (R Z4891 u12 12) u76 76) u120 120)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6608,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,Z2180,Z3519,(R (R Z5171 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5245,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1207 u23 23),Z6744,(R Z1207 u23 23),(R Z1207 u23 23)⟩,(R Z2241 u111 111),Z3609⟩,⟨⟨(R u7 Z335 7),(R Z5650 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z7104 u111 111),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u121 Z2535 121),Z4603⟩,⟨⟨Z663,Z5996,Z663,Z663⟩,Z1746,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4825 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z938 u23 23),Z6352,(R Z938 u23 23),(R Z938 u23 23)⟩,(R u104 Z1952 104),Z3355,(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5348 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1288,Z6814,Z1288,Z1288⟩,Z2269,Z3663⟩,⟨⟨(R u65 Z428 65),Z5754,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,(R Z7262 u111 111),Z1560,Z1560⟩,Z2611,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z716 7),Z6068,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1788,(R u126 (R u121 Z2998 121) 126),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R Z992 u52 52),(R Z6440 u111 111),(R Z992 u52 52),(R Z992 u52 52)⟩,(R u7 Z1995 7),Z3415,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5463 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1347,Z6888,Z1347,Z1347⟩,Z2346,Z3755⟩,⟨⟨(R Z492 u76 76),(R Z5837 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1623,Z7567,Z1623,Z1623⟩,Z2659,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z6180,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,(R (R Z1839 u40 40) u52 52),(R u126 (R u121 Z3156 121) 126),(R (R (R Z4873 u12 12) u76 76) u120 120)⟩,⟨⟨Z1109,Z6520,Z1109,Z1109⟩,(R u121 Z2121 121),Z3471,(R Z5121 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5565 u127 127),Z269,Z269⟩,⟨Z1388,Z6978,Z1388,Z1388⟩,Z2415,Z3829⟩,⟨⟨Z609,(R Z5866 u120 120),Z609,Z609⟩,⟨(R u65 Z1694 65),Z7639,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2826,(R (R Z4801 u12 12) u76 76)⟩,⟨⟨Z877,Z6260,Z877,Z877⟩,(R u116 (R u104 Z1863 104) 116),(R u64 (R u62 Z3277 62) 64),(R (R (R Z4895 u12 12) u76 76) u120 120)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z6644 u111 111),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,Z2187,Z3545,(R (R Z5184 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5288 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),Z6751,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2245,Z3620⟩,⟨⟨(R u7 Z340 7),Z5673,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R Z7155 u111 111),Z1461,Z1461⟩,(R u121 Z2548 121),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z683,Z6016,Z683,Z683⟩,Z1756,(R u121 Z2956 121),(R (R (R Z4835 u12 12) u76 76) u120 120)⟩,⟨⟨(R u87 Z956 87),Z6368,(R u87 Z956 87),(R u87 Z956 87)⟩,Z1959,Z3373,(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5414 u117 117) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1312 u58 58),Z6832,(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2279,Z3670⟩,⟨⟨Z459,Z5800,Z459,Z459⟩,⟨(R Z1574 u23 23),Z7342,(R Z1574 u23 23),(R Z1574 u23 23)⟩,(R Z2635 u52 52),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z723 7),Z6100,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1799,(R u57 Z3033 57),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z1030,Z6460,Z1030,Z1030⟩,(R (R u104 (R Z2077 u103 103) 104) u120 120),Z3427,(R (R Z5087 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z5502 u127 127),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1365,Z6892,Z1365,Z1365⟩,(R u126 Z2384 126),Z3775⟩,⟨⟨(R Z517 u12 12),(R Z5844 u120 120),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1649,Z7582,Z1649,Z1649⟩,(R u116 Z2700 116),(R (R Z4787 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z6196,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u104 Z1849 104),(R u126 Z3207 126),(R (R (R Z4879 u12 12) u76 76) u117 117)⟩,⟨⟨Z1121,Z6548,Z1121,Z1121⟩,Z2131,Z3501,(R (R Z5135 u84 84) u120 120)⟩⟩,⟨⟨⟨Z293,(R (R Z5581 u117 117) u120 120),Z293,Z293⟩,⟨Z1392,Z7049,Z1392,Z1392⟩,Z2426,Z3854⟩,⟨⟨Z621,(R (R Z5871 u117 117) u127 127),Z621,Z621⟩,⟨(R u65 Z1701 65),Z7705,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2831,(R (R Z4808 u12 12) u76 76)⟩,⟨⟨Z899,Z6280,Z899,Z899⟩,Z1888,Z3317,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127)⟩,⟨⟨(R u87 Z1177 87),Z6672,(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2196,Z3563,(R (R Z5190 u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21474 ok21474)
