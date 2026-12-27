import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32913 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 7453340379872779288612) (lf 90117)) (node (lf 6778363941) (lf 918833288486420532) (lf 6778363941) (lf 6778363941)) (node (lf 15235342531) (lf 1117024657439916144) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 7305703361494888349704) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 9060483136) (lf 855780693203468336) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 8634058111277509328950) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981896882577490058) (lf 138002265882646) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175194289) (lf 7231844329804901122060) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013756563) (lf 8633895967397272535068) (lf 12013756563) (lf 12013756563)) (node (lf 7583834161) (lf 1117004865827602496) (lf 7583834161) (lf 7583834161)) (node (lf 9003002017000365523092) (lf 1130512369530224682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040505) (lf 7969741118750436147220) (lf 1040505) (lf 1040505))) (node (node (lf 1286173) (lf 9150422824656682041388) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 136347898544200) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701915) (lf 5682263782215928414216) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 6789140494130157486106) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3457387) (lf 8191120071929467584550) (lf 1204359)) (node (lf 1026919682631049348) (lf 1116991671688233012) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377247941) (lf 1130512367248523272) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 8781505937789120135176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 981902375839809622) (lf 8191246182614638837816) (lf 112710479093893)) (node (lf 26941055131661) (lf 102259413745722) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 1130522264061280282) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 7305658327697637818380) (lf 2023603) (lf 2023603))) (node (node (lf 12147925125) (lf 1080949679992602652) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 119855223881792) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568621101266) (lf 1130512370469748792) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3260675) (lf 8191327227616722354196) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939732) (lf 1116987273641525292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399583387) (lf 1026937271729553492) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181475939) (lf 909801896485765128) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 738678306798600224) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 7453340380972290916390) (lf 2483134469)) (node (lf 3288653861) (lf 837769592691966006) (lf 3288653861) (lf 3288653861)) (node (lf 98531217821735768159698950) (lf 1130507969470382092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177957) (lf 999873891047030792) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302673) (lf 125353654730852) (lf 8191327250706466537534) (lf 1302673)) (node (lf 8707709976289488486564) (lf 1053944574500208698) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1671312) (lf 134700912672800) (lf 1671312) (lf 1671312)) (node (lf 7986798679) (lf 8191237151226128269324) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139157) (lf 963856090620674076) (lf 14564139157) (lf 14564139157)) (node (lf 103915996881045) (lf 128651317035072) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601495457864) (lf 1103500669115629636) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293453) (lf 792724797103849494) (lf 3293453) (lf 3293453))) (node (node (lf 12819112095) (lf 9150611975841031946284) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244527) (lf 1080981566769725526) (lf 35738356244527) (lf 35738356244527)) (node (lf 13134550210374361710628) (lf 6125039683181291503624) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162439) (lf 882793494874718240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 981884783653765174) (lf 972868785957175334) (lf 73735)) (node (lf 3825606665) (lf 100064014368822) (lf 3825606665) (lf 3825606665)) (node (lf 99135754527523827993837576) (lf 1130507970007253012) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 69826438324271) (lf 666609717644263436) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10805715085) (lf 8633850931400998748188) (lf 972886378143219782) (lf 10805715085)) (node (lf 11879702699) (lf 1035930177333149754) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1130500274633703462) (lf 14698569875) (lf 14698569875)) (node (lf 136905573990584) (lf 7969687075554907602964) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 85231410240267290920763402) (lf 810742495222071340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091751) (lf 1053962166686400584) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 138003608305758) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 104460584468502) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 918833285130879028) (lf 2885984291) (lf 2885984291)) (node (lf 860289795624386718) (lf 1080990361923141728) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563847118798886) (lf 6272640657369000624136) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539277) (lf 6494019616045590200356) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548871) (lf 3375461) (lf 8191237164420267802660) (lf 548871)) (node (lf 99517413499043) (lf 8634031088580233429044) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1130484879457419272) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 8781442887394336833544) (lf 7584161895) (lf 7584161895))) (node (node (lf 1155085) (lf 128652189450304) (lf 972874283515314224) (lf 1155085)) (node (lf 129204227498147) (lf 1053942375477149750) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173196812426) (lf 16845176854) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 811091) (lf 720652913172807692) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 7527109337371195686940) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318457409680) (lf 1035944469373550656) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775721031) (lf 138000118644778) (lf 52232775721031) (lf 52232775721031)) (node (lf 991345) (lf 7010528441314304147476) (lf 991345) (lf 991345))) (node (node (lf 18143888187405) (lf 954857684640202796) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 112158642536524) (lf 16711622839) (lf 16711622839)) (node (lf 105785658228184424664121374) (lf 7305577260705321746440) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 7010510430214329516058) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3285391) (lf 7969786164642314584102) (lf 1335435)) (node (lf 6912663591) (lf 1026919679543509044) (lf 6912663591) (lf 6912663591)) (node (lf 1026937276964839618) (lf 137997836943368) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1630361895557480490) (lf 8191237149027105013768) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046280383705464964) (lf 117657073336406) (lf 972878681561825336) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 981886979388473402) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14832738445) (lf 1130493677161185312) (lf 14832738445) (lf 14832738445)) (node (lf 1859795) (lf 8781397853597086302220) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 1053928081825792028) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 131948912312384) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 138001058168888) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 738675003700232214) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 7896161321232462676012) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 8412697199984778100822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369789635) (lf 1071931485487022088) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 8191102054232423186464) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 85771235688476) (lf 8781505954281794551846) (lf 4630814725)) (node (lf 3825606695) (lf 9150422830154240180278) (lf 3825606695) (lf 3825606695)) (node (lf 126458200121478) (lf 1130525561656688652) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906676909) (lf 5903624713299868942348) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 126452897923174) (lf 1071961172301643838) (lf 1302663)) (node (lf 8707709976289488437388) (lf 954865384040333370) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 1130496975964553252) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 8781650055176219508748) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139145) (lf 1053928081825988636) (lf 14564139145) (lf 14564139145)) (node (lf 9002857884217955877012) (lf 112156629106760) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885015) (lf 1130514570432561222) (lf 16711885015) (lf 16711885015)) (node (lf 3260687) (lf 972868784883023894) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 9150666019036560490540) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 119855223930970) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260036) (lf 7305631303900850290696) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342663) (lf 8781559994178788212768) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 1116992772475125814) (lf 6789194546121779052586) (lf 1122439)) (node (lf 10920940896786848202788) (lf 100064014434358) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 50032947060803) (lf 1130525562193559572) (lf 50032947060803) (lf 50032947060803)) (node (lf 110621361578709332299202606) (lf 76972793446412) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456905) (lf 810733699129049116) (lf 1071965570348154950) (lf 11879456905)) (node (lf 11745452199) (lf 112155286896704) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522516036) (lf 1130511269750145062) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056429) (lf 7231844334202947633172) (lf 2056429) (lf 2056429))) (node (node (lf 120407194837147) (lf 9150395803058917769260) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 128649974775880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 5460866824533992112136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277083) (lf 118754235842582) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 1026919677798383668) (lf 12013838499) (lf 12013838499)) (node (lf 4362592289) (lf 136347898544224) (lf 4362592289) (lf 4362592289)) (node (lf 131407143526567) (lf 7305658325498614562824) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473749) (lf 6789194542823244169252) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 909817291662245924) (lf 548883)) (node (lf 125906229502117) (lf 963869282746941492) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 1130491476527284232) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161893) (lf 7969822176946659196936) (lf 7584161893) (lf 7584161893))) (node (node (lf 42333143932933) (lf 9329164352) (lf 7305766438277950718008) (lf 42333143932933)) (node (lf 129205167022243) (lf 8486529194683838267446) (lf 129205167022243) (lf 129205167022243)) (node (lf 182524098199564) (lf 1130494776270176282) (lf 182524098199564) (lf 182524098199564)) (node (lf 2023669) (lf 7231862344203410636812) (lf 2023669) (lf 2023669))) (node (node (lf 10537312403) (lf 85766739329052) (lf 10537312403) (lf 10537312403)) (node (lf 131953275011216) (lf 981902372551442496) (lf 131953275011216) (lf 131953275011216)) (node (lf 52232641372183) (lf 1130511270421233712) (lf 52232641372183) (lf 52232641372183)) (node (lf 925761) (lf 828743702276407316) (lf 925761) (lf 925761))) (node (node (lf 86322065875085) (lf 1026915279751872556) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 1117004866230616140) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610177982622) (lf 693629111150755848) (lf 122610177982622) (lf 122610177982622)) (node (lf 3309873) (lf 828747000811290650) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3359091) (lf 7231952430489609371686) (lf 1597603)) (node (lf 100617059360931) (lf 9150666023434607001652) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412670172895966150788) (lf 137998104707084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234498218) (lf 8191246156226359771144) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 385041) (lf 1117012563684425818) (lf 7969876249829001691198) (lf 385041)) (node (lf 103915460059301) (lf 1053944574500143162) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 1130500274231050272) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 8191120057635816423436) (lf 2040053) (lf 2040053))) (node (node (lf 10256777044238822162438) (lf 7896161312436369653788) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1482805) (lf 1053967664244621376) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 1130514569895690302) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 738678302235164694) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 963864886713696300) (lf 6375612447) (lf 6375612447)) (node (lf 12685107373) (lf 981902374967394390) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 6493947543058389352456) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 765699904562872352) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221568645) (lf 981879286095626284) (lf 8191246172719034187814) (lf 13221568645)) (node (lf 7046897703) (lf 963870381587300406) (lf 7046897703) (lf 7046897703)) (node (lf 40136939708425) (lf 137998641578004) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 6493920523659648335884) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 128651921178730) (lf 909834883848290372) (lf 1187857)) (node (lf 4228259887) (lf 8486484160886587736122) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 1130507971080994852) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 891794094777614356) (lf 16577650871) (lf 16577650871))) (node (node (lf 118759605043336) (lf 1026906485403975708) (lf 118759605043336) (lf 118759605043336)) (node (lf 34638441930775) (lf 1026937269984591944) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909840411) (lf 1130534361642156102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 999892582073188374) (lf 3195157) (lf 3195157))) (node (node (lf 10625612834976808796176) (lf 819754094670823476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 96114251522628260181950494) (lf 1035947769519194202) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1099008066820014244) (lf 6125057697579801018376) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244363) (lf 6272640672762163413028) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4899086345) (lf 1026922978950807610) (lf 855777394668585002) (lf 4899086345)) (node (lf 32438747504683) (lf 8486457137089800208438) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979607107) (lf 137999715434518) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411994799) (lf 6789095450437302304780) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1450129) (lf 8633886960198017777692) (lf 1071975465952804952) (lf 1450129)) (node (lf 16040452263) (lf 125351037042752) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 1130522264866586662) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 7010501419716539875348) (lf 1941725) (lf 1941725))) (node (node (lf 120407194820755) (lf 819749695013699628) (lf 120407194820755) (lf 120407194820755)) (node (lf 1107989974220161190) (lf 1053967664244621384) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853197) (lf 6051162634893771505672) (lf 14832853197) (lf 14832853197)) (node (lf 3211553) (lf 6051252716781923729434) (lf 3211553) (lf 3211553))) (node (node (lf 15235080355) (lf 1116991671687970868) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 9150666049822886068324) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 747672311913824264) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490135) (lf 7010591500505180471332) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 6789167522324991524902) (lf 1204357)) (node (lf 1026919682631049378) (lf 8634058110177997701172) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 1130500272620437512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8121098345) (lf 7453340364479616499720) (lf 8121098345) (lf 8121098345))) (node (node (lf 81000834017446539126980612) (lf 1035940073810214988) (lf 7969876246530466807864) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 9150639002936354357302) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906480331) (lf 1130507970409906202) (lf 15906480331) (lf 15906480331)) (node (lf 2007219) (lf 8781388846397831544844) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283283) (lf 85768349941788) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 117656200593472) (lf 3557187619) (lf 3557187619)) (node (lf 135804653084887) (lf 134701986414640) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195139) (lf 8191237155624174780436) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 94566456229932) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559979) (lf 1053958868151566420) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690018337) (lf 792708304429301768) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 6272631663363885400096) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 8191183122324250886182) (lf 1409359877)) (node (lf 1035923583015338118) (lf 837769591081353270) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 1130494775330652172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177963) (lf 8191264170624869285896) (lf 16175177963) (lf 16175177963))) (node (node (lf 647199) (lf 9060728928) (lf 891817186803892286) (lf 647199)) (node (lf 103915728511141) (lf 981886979388538938) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 1130512368859136032) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 828739304229896204) (lf 2023543) (lf 2023543))) (node (node (lf 12416458901) (lf 954848891365916700) (lf 12416458901) (lf 12416458901)) (node (lf 1387137825643986964) (lf 1117019159478976576) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 138001460822078) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 792723697592205334) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 981879285223211052) (lf 4228112407) (lf 4228112407)) (node (lf 12684992669) (lf 117656200675414) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 7969687068957837836296) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7305739403486046912544) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 1035926879670681652) (lf 8191264187117543702566) (lf 11074183301)) (node (lf 7046832165) (lf 1035927976698970166) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745221) (lf 1130494775867523092) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574799) (lf 7305577262904345001996) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731785) (lf 774704902110019612) (lf 8191264204709729747014) (lf 2214731785)) (node (lf 7449468971) (lf 1116994970223116346) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 1130525563267301412) (lf 14698602707) (lf 14698602707)) (node (lf 136905775325369) (lf 6789095454835348815892) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50029725442067) (lf 1053928083168247836) (lf 50029725442067) (lf 50029725442067)) (node (lf 93696104730989123407855654) (lf 117654187327560) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 1130534361910591562) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211543) (lf 101162049536022) (lf 3211543) (lf 3211543))) (node (node (lf 10805813393) (lf 837768491032854580) (lf 10805813393) (lf 10805813393)) (node (lf 105015844192430) (lf 1035953265466703968) (lf 105015844192430) (lf 105015844192430)) (node (lf 61029942616103) (lf 7305649318299359805448) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375437) (lf 7453232293481722200100) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106507) (lf 102263642112058) (lf 7305739412282139934768) (lf 106507)) (node (lf 58827831894059) (lf 8634040096878999814198) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 138001057775638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407344877742) (lf 7969687071156861091852) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1812127763) (lf 7896026204447548293148) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 8456306752) (lf 4362477613) (lf 4362477613)) (node (lf 121510330671253) (lf 1130500274902138922) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523735135) (lf 738671709728833556) (lf 8523735135) (lf 8523735135))) (node (node (lf 8043492070650799079562) (lf 837764092986343468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543159) (lf 1117019159478976584) (lf 4362543159) (lf 4362543159)) (node (lf 14832738461) (lf 7453115184498247565320) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 7305631313796454940698) (lf 3260711) (lf 3260711))) (node (node (lf 3557072931) (lf 1035926877187407924) (lf 3557072931) (lf 3557072931)) (node (lf 14161584323) (lf 1080990362862747750) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 8191120055436793167880) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 828752498369429540) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 8191210142822503530532) (lf 155653)) (node (lf 3557072901) (lf 954862083492184116) (lf 3557072901) (lf 3557072901)) (node (lf 14161633475) (lf 1103458883646619656) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 7969786148149640167432) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 6442975243) (lf 891809490222497840) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 981884782781349942) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053954476615417994) (lf 134704670638102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175177905) (lf 7305631306099873546252) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161240211) (lf 819740902544556060) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645491191824) (lf 112158642372672) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834291348) (lf 1130514568553513002) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1040497) (lf 8191102047635353419796) (lf 1040497) (lf 1040497))) (node (node (lf 18143888236565) (lf 837764097147093036) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705081) (lf 954875279644983372) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 5903624711100845686792) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 7010501423015074758682) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3506539) (lf 6789194543922755797030) (lf 1335431)) (node (lf 1368103) (lf 98964503003188) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 1130514566271811592) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 7305793433487435923464) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552966797) (lf 117657073090646) (lf 891813888269008952) (lf 112711552966797)) (node (lf 24741897609229) (lf 918836583665762362) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738501) (lf 1130525562596212762) (lf 14832738501) (lf 14832738501)) (node (lf 2056419) (lf 7453232280287582666764) (lf 2056419) (lf 2056419))) (node (node (lf 14295408773) (lf 85770363207708) (lf 14295408773) (lf 14295408773)) (node (lf 12148170899) (lf 125351037239360) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068102) (lf 1130514569493037112) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3285391) (lf 999880488116797460) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 94566456295468) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015911211163) (lf 1035944470984310868) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 972852292208476168) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 6494001599448057430048) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 7969849215037097885734) (lf 4630618117)) (node (lf 3825524773) (lf 8412553067204515938358) (lf 3825524773) (lf 3825524773)) (node (lf 127008023044291) (lf 1130512367516958732) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177933) (lf 1071931485487693832) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433745) (lf 1053968765970890854) (lf 972881980096708670) (lf 1433745)) (node (lf 8707655931444491223180) (lf 102263037689914) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16107798672) (lf 137999447556128) (lf 16107798672) (lf 16107798672)) (node (lf 7986798647) (lf 8191246158425383026700) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458889) (lf 981870487116922908) (lf 12416458889) (lf 12416458889)) (node (lf 9002857885867424759972) (lf 1117024657037197376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449987498056) (lf 1130525565414785092) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162383) (lf 828753594659684374) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 1026915281496997932) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956091) (lf 1026940568519573594) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603336999258325028) (lf 6493974564656153624584) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 8191246169420499304480) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 1026920779927552054) (lf 999890383721447462) (lf 188423)) (node (lf 7046897713) (lf 100062001168438) (lf 7046897713) (lf 7046897713)) (node (lf 1663051) (lf 1130512368053829652) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 8781316788803793485836) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456909) (lf 8855211860285916020764) (lf 8781623065464292442182) (lf 11879456909)) (node (lf 11879702695) (lf 1053944575842664506) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 1103483074916057126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056427) (lf 6051252713483388846100) (lf 2056427) (lf 2056427))) (node (node (lf 85232590831888008332066826) (lf 7822230229749414133804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505339063) (lf 119855223881800) (lf 135802505339063) (lf 135802505339063)) (node (lf 120410684874907) (lf 1130534363252768862) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 999907975236206614) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 954862082686713908) (lf 2886000675) (lf 2886000675)) (node (lf 35738356228145) (lf 126452293746784) (lf 35738356228145) (lf 35738356228145)) (node (lf 108203214755541699262988326) (lf 6494001586253917896712) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375445) (lf 6789167521225479897124) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 882795693897973796) (lf 155659)) (node (lf 125905692565667) (lf 9150539922645040398388) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 137997836271624) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032807) (lf 7010591485112017682440) (lf 8121032807) (lf 8121032807))) (node (node (lf 24740152582149) (lf 136348770959424) (lf 999895881279586352) (lf 24740152582149)) (node (lf 129205167038635) (lf 1080963973644025910) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 138004682096662) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 6125057699778824273932) (lf 811059) (lf 811059))) (node (node (lf 10182836931262867980292) (lf 8043618171436002656284) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 131953275027628) (lf 1053958868151468096) (lf 131953275027628) (lf 131953275027628)) (node (lf 52232775720983) (lf 1130534359763107882) (lf 52232775720983) (lf 52232775720983)) (node (lf 991329) (lf 8191120062033862934548) (lf 991329) (lf 991329))) (node (node (lf 1279038238836817932) (lf 963864884029161516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622837) (lf 8634103159368411021388) (lf 16711622837) (lf 16711622837)) (node (lf 105785658223678075989245982) (lf 8191020976244990836744) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326251) (lf 7305658335394219212826) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3309935) (lf 8191147093527231856678) (lf 1597579)) (node (lf 30239724199971) (lf 1035926878798266420) (lf 30239724199971) (lf 30239724199971)) (node (lf 954875284410613892) (lf 1130534357481406472) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355938164155175485482) (lf 882780300735184904) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046286980976582794) (lf 1035947770123173978) (lf 999900279326097464) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 102261024358458) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906480269) (lf 1130494776672829472) (lf 15906480269) (lf 15906480269)) (node (lf 1859763) (lf 6789167508031340363788) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 1080949679992668188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 136347495694400) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 1130534360702631992) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 747682203089190934) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 8486457131592242069548) (lf 2214846491) (lf 2214846491)) (node (lf 9224218816401005428890) (lf 8486484176279750525014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369789603) (lf 5903651732698609958920) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 747685506053357600) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 1035913685531148316) (lf 882796793409601574) (lf 9463472261)) (node (lf 3288653833) (lf 837769594705231926) (lf 3288653833) (lf 3288653833)) (node (lf 1035945575395639430) (lf 134699570495500) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906480301) (lf 6051198665889813790732) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 126452293746699) (lf 7969885260326791331908) (lf 1433735)) (node (lf 1433647) (lf 8043744288718243676218) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1130500274499485732) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 1071933684510949388) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165808386184) (lf 85770363469852) (lf 101165808386184) (lf 101165808386184)) (node (lf 9002857885867424645268) (lf 112158642372680) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885013) (lf 1103500669249847366) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 91266444738582) (lf 3293455) (lf 3293455))) (node (node (lf 999903581619609754) (lf 1116987274044571692) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96111964126363120197550110) (lf 1026940570264436826) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820260004) (lf 7453205256490795139080) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457353) (lf 999887085186564128) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1368199) (lf 100064014286859) (lf 828755796904312874) (lf 1368199)) (node (lf 10920940896786177097736) (lf 918834385984782390) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 58829040083011) (lf 1130534358286712852) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192090855) (lf 6051225687487578062860) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187977) (lf 7822230220953321111580) (lf 972888577166475338) (lf 1187977)) (node (lf 12819226795) (lf 116553870278720) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522515988) (lf 1130512369261789222) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056413) (lf 7305631310497920057364) (lf 2056413) (lf 2056413))) (node (node (lf 102814874558611) (lf 810742499382820908) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974287311026) (lf 136347495694408) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224362949183415074970) (lf 630578716099051528) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293467) (lf 122052770775062) (lf 3293467) (lf 3293467))) (node (node (lf 15235063971) (lf 1035926877187342388) (lf 15235063971) (lf 15235063971)) (node (lf 35737953509409) (lf 8855473108646722584676) (lf 35737953509409) (lf 35737953509409)) (node (lf 127008828350631) (lf 7453232278088559411208) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 7010555471708161441828) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 972867686445547556) (lf 548899)) (node (lf 125905692565637) (lf 8634040095779488186420) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 1130493675550572552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738633) (lf 828737105206640648) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42334217805837) (lf 119856096297032) (lf 855785091249979448) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1026920779055136822) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 1130496975293464602) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056437) (lf 7305649320498383061004) (lf 2056437) (lf 2056437))) (node (node (lf 12147925139) (lf 918820090991345692) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 117654187327552) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1130512369932877872) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 794689) (lf 7231979442191768993812) (lf 794689) (lf 794689))) (node (node (lf 88521223348365) (lf 1035922479140831276) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629418) (lf 963886874932985940) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967062686) (lf 738665108095549448) (lf 14967062686) (lf 14967062686)) (node (lf 3375413) (lf 8191210137324945391642) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7305739406784581795878) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1080962875072053300) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026937276964839556) (lf 1130488178260787212) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9224444023324234301610) (lf 891787499989942280) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 647185) (lf 119855828156506) (lf 882809987549134910) (lf 647185)) (node (lf 95119232770189) (lf 1080966172667019322) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1130504672277626912) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 765688909446594572) (lf 2007269) (lf 2007269))) (node (node (lf 10256777044239291965446) (lf 8486457122796149047324) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387139475112869924) (lf 1080989262411497536) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526963769431) (lf 1130522266477199422) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 87967909806102) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 8486484153190006341676) (lf 2080595991) (lf 2080595991)) (node (lf 12685107357) (lf 1026938369496318038) (lf 12685107357) (lf 12685107357)) (node (lf 15772442819) (lf 7010456377123196321800) (lf 15772442819) (lf 15772442819)) (node (lf 3244351) (lf 6789194540624220913696) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 1026915282369413164) (lf 891803992664358950) (lf 10000375941)) (node (lf 7046750217) (lf 981884780365217846) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745223) (lf 1130488178797658132) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574827) (lf 6789068428839538032652) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 128652189614186) (lf 8191327254005001420868) (lf 1140957193)) (node (lf 7449485359) (lf 8634058113476532584506) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 1130511269615927332) (lf 14698586323) (lf 14698586323)) (node (lf 1117028512710705334) (lf 999880487445118996) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118759605141640) (lf 8634112140179386712092) (lf 118759605141640) (lf 118759605141640)) (node (lf 31339772698647) (lf 1117009263874179144) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224275530) (lf 1130522267282505802) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 93465468026902) (lf 3227925) (lf 3227925))) (node (node (lf 10625756950164884652048) (lf 8412535051706494795828) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911309487) (lf 9150639022727563657306) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 6494001601647080685604) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740205138888510980100) (lf 1035930178205564986) (lf 882798992432857130) (lf 9740205138888510980100)) (node (lf 58827026571307) (lf 954863185017077814) (lf 58827026571307) (lf 58827026571307)) (node (lf 99739700883462732043010058) (lf 137999849668630) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436268774) (lf 7010456379322219577356) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1204243) (lf 810733703289798684) (lf 1071978764487688286) (lf 1204243)) (node (lf 16040583343) (lf 126450682888256) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 1130525563401519142) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941693) (lf 7231862348601457147924) (lf 1941693) (lf 1941693))) (node (node (lf 120409073901723) (lf 819749696624312364) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 1117018059967332424) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 6124949611188743929864) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 6789122479731647971354) (lf 3244321) (lf 3244321))) (node (node (lf 12013887651) (lf 98964502741044) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 1080989263351119972) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 8781397851398063046664) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277145) (lf 7231952429390097743908) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 7010528451209908797478) (lf 1335429)) (node (lf 1026915284114751620) (lf 981883683269722164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289283) (lf 1130504670667014152) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584161865) (lf 7969849198544423469064) (lf 7584161865) (lf 7584161865))) (node (node (lf 81000834017453136398098442) (lf 1117004867103031372) (lf 8191237175415384080440) (lf 81000834017453136398098442)) (node (lf 8633913991695749628042) (lf 1053942376819408950) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980237) (lf 1130511268944838682) (lf 13758980237) (lf 13758980237)) (node (lf 2056439) (lf 6494001588452941152268) (lf 2056439) (lf 2056439))) (node (node (lf 10537312389) (lf 1026906483658850332) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 119853210615872) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 138000521297968) (lf 135804250415303) (lf 135804250415303)) (node (lf 3219847) (lf 8191246162823429537812) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 954857684640268332) (lf 121506572181645) (lf 121506572181645)) (node (lf 105016045559963) (lf 1117009263874277460) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338081) (lf 855758700152012808) (lf 6510338081) (lf 6510338081)) (node (lf 3506485) (lf 6493992592248802672672) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 828753597881057318) (lf 2483101701)) (node (lf 1035927981061849222) (lf 7822257256844736544822) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 1130496974353940492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726117) (lf 909801898499457032) (lf 15906726117) (lf 15906726117))) (node (node (lf 647215) (lf 8456503307) (lf 8781541996272953114686) (lf 647215)) (node (lf 97318390243469) (lf 102261024423994) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1130514567882424352) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 855760901994168332) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942549) (lf 8043744272225569259548) (lf 14563942549) (lf 14563942549)) (node (lf 1387139475112755220) (lf 126452293746752) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426865737) (lf 1130534361105285182) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 855774093314916374) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 1026915279752134700) (lf 6375596055) (lf 6375596055)) (node (lf 851282596235411612) (lf 1026938371241181270) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 57731139018789) (lf 8191047997842755108872) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 828750299346173984) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 1116991672963498036) (lf 909818391173873702) (lf 13221666949)) (node (lf 3825508361) (lf 1053942375476887606) (lf 3825508361) (lf 3825508361)) (node (lf 48933166948361) (lf 1130496974890811412) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324327) (lf 7453151215494289850380) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 7895981168451274506268) (lf 909835983359918150) (lf 3288473609)) (node (lf 4228243495) (lf 102263037886522) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 137999715991588) (lf 14430134467) (lf 14430134467)) (node (lf 136905708437720) (lf 7010456383720266088468) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 50031738724379) (lf 1080949680932519964) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104703966975552176150) (lf 1117010363385823304) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510733373595) (lf 1103503968992739416) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227927) (lf 891817184522125334) (lf 3227927) (lf 3227927))) (node (node (lf 88521290514576) (lf 837768493180338228) (lf 88521290514576) (lf 88521290514576)) (node (lf 105015844192414) (lf 1053967664244621408) (lf 105015844192414) (lf 105015844192414)) (node (lf 57731273252903) (lf 8191093033839028895752) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440973) (lf 8191102056431446442020) (lf 3440973) (lf 3440973)))) (node (node (node (lf 221195) (lf 102263910547514) (lf 7969822198936891752496) (lf 221195)) (node (lf 58827831861283) (lf 963870384271835190) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410282221763) (lf 138001460477974) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 6051252709085342334988) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 8043600157037493141532) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 954875276826345536) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834406084) (lf 1130504672948715562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735103) (lf 6494001592850987663380) (lf 8523735103) (lf 8523735103))) (node (node (lf 8043618172539944263818) (lf 837764093523214380) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639543) (lf 126452293746760) (lf 8120639543) (lf 8120639543)) (node (lf 995415378645057692) (lf 8190984947447971807240) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3309863) (lf 7969714100451206758426) (lf 3309863) (lf 3309863))) (node (node (lf 6778298403) (lf 1116991671688036404) (lf 6778298403) (lf 6778298403)) (node (lf 15235326147) (lf 1117019159881777254) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 765686710423339016) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473755) (lf 8781478931584518651940) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 855774096133701668) (lf 286725)) (node (lf 6778429477) (lf 8412670159695316156468) (lf 6778429477) (lf 6778429477)) (node (lf 15235375299) (lf 1130480481410842632) (lf 15235375299) (lf 15235375299)) (node (lf 7047274597) (lf 8191147077034557440008) (lf 7047274597) (lf 7047274597))) (node (node (lf 1400971) (lf 125353654517824) (lf 7969903263730184568880) (lf 1400971)) (node (lf 102816082665643) (lf 1026920777310273590) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173263995018) (lf 138003205521430) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 132507124990128) (lf 7453205258689818394636) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 945853788618653843) (lf 837755296893321244) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 132503030849709) (lf 116554675683392) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 1130522265135022122) (lf 1761367) (lf 1761367)) (node (lf 1040481) (lf 747678908983590932) (lf 1040481) (lf 1040481))) (node (node (lf 18143888236557) (lf 94562832351276) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 1026932871938179148) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 6124985639985762959368) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 6272640667264605274138) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3539307) (lf 7010555472807673069606) (lf 1597575)) (node (lf 3691307043) (lf 8855464075059188760628) (lf 3691307043) (lf 3691307043)) (node (lf 125907840311429) (lf 1130525561388253192) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 7453367386077380771848) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 1035945568885194763) (lf 8781541992974418231352) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 954865381221597242) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480325) (lf 137999044902938) (lf 15906480325) (lf 15906480325)) (node (lf 2056403) (lf 8191102043237306908684) (lf 2056403) (lf 2056403))) (node (node (lf 14295670933) (lf 918820090991411228) (lf 14295670933) (lf 14295670933)) (node (lf 12550856883) (lf 126450683084864) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568621101254) (lf 1130525564609478712) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3293443) (lf 8781650059574266019860) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 918828888426643500) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150620029098) (lf 1053958869493825620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504023779) (lf 999873890375352328) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 6789149504627947126816) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 8191210143922015158310) (lf 2483200005)) (node (lf 2617548809) (lf 8486340043499488362550) (lf 2617548809) (lf 2617548809)) (node (lf 117661100425350) (lf 1130514566540247052) (lf 117661100425350) (lf 117661100425350)) (node (lf 16175177901) (lf 666609712141336588) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302667) (lf 1080990363735162982) (lf 999903577860980798) (lf 1302667)) (node (lf 8707709976289488486540) (lf 8043699252721969889338) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16107798672) (lf 1130534359092019232) (lf 16107798672) (lf 16107798672)) (node (lf 7986667575) (lf 891789699013197836) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942537) (lf 981870489130188828) (lf 14563942537) (lf 14563942537)) (node (lf 9002857885867424759956) (lf 131949851967552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043093) (lf 138001863475268) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211535) (lf 891803990382395414) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 9150620983040286703660) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211759) (lf 1035947767908532314) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603338648727093284) (lf 6789122469836043321352) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227975) (lf 891800694129475616) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 1035927979182309430) (lf 8781650069469870669862) (lf 319495)) (node (lf 7046832137) (lf 1035927976699035702) (lf 7046832137) (lf 7046832137)) (node (lf 50033081294923) (lf 1130514567077117972) (lf 50033081294923) (lf 50033081294923)) (node (lf 110620845065368920025317422) (lf 738667307118805004) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187981) (lf 9150359765465805717532) (lf 999907975907491910) (lf 1187981)) (node (lf 12819243183) (lf 1080966173606936634) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 1130504672680280102) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 6789122476433113088020) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897477251082) (lf 810742497369554988) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135802102669479) (lf 125351037239368) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 134706147213416) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195163) (lf 108858631045142) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 963869282075672628) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 128651317035104) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563297027211302) (lf 6789149491433807593480) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391829) (lf 7010528450110397169700) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 891802893152731172) (lf 548875)) (node (lf 125906229436579) (lf 954862085505450036) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 1130488177992351752) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274569) (lf 7231952413996934955016) (lf 7047274569) (lf 7047274569))) (node (node (lf 24740957921293) (lf 9060728896) (lf 1071953475720249392) (lf 24740957921293)) (node (lf 102816082649251) (lf 1116992771199860790) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 1130491477735243802) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 6493992581253686394892) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 8633913981795782049820) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080961229026328720) (lf 1080980466318344256) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 1130504673351368752) (lf 48934106488855) (lf 48934106488855)) (node (lf 991297) (lf 7969786154746709934100) (lf 991297) (lf 991297))) (node (node (lf 88521223397525) (lf 981879282807078956) (lf 88521223397525) (lf 88521223397525)) (node (lf 136351858475188) (lf 1026932873683042380) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610245099679) (lf 666607518621007880) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457325) (lf 7453232287984164061210) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3342703) (lf 792724800862027814) (lf 1335443)) (node (lf 56628540137507) (lf 9150639001836842729524) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026932878448541828) (lf 1103463281961631756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407411765419) (lf 7453376393276635529224) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980775231620) (lf 1035947770391609434) (lf 1071957873766760504) (lf 7527046286980775231620)) (node (lf 103915728511147) (lf 1026922976333267002) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 1130496975696117792) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 7010528436916257636364) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 1116978477548503068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 8456503360) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603593) (lf 1130511271360757822) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 855768595756695574) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 954857687458938924) (lf 2214846487) (lf 2214846487)) (node (lf 9224227823600260169882) (lf 8634058128869695373398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772475619) (lf 6125012661583527231496) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 7010528447911373914144) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 819749693805658123) (lf 7453376409769309945894) (lf 10000343173)) (node (lf 7046832167) (lf 100060390490166) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964805) (lf 137998105378828) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855504637150434525356) (lf 6124985642184786214924) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1433759) (lf 126453166358630) (lf 891820485338775620) (lf 1433759)) (node (lf 3288719403) (lf 963872583295090746) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 1103483074781839396) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 747678904554274836) (lf 16577781975) (lf 16577781975))) (node (node (lf 118757994430600) (lf 8634103132980131954716) (lf 118757994430600) (lf 118757994430600)) (node (lf 1499191) (lf 963886874261880904) (lf 1499191) (lf 1499191)) (node (lf 136354006221012) (lf 1130525565549002822) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326223) (lf 1071947978161569814) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 819754092523339828) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608856825886) (lf 8634112174264247173210) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1099004218327990436) (lf 8191075019440519381000) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162443) (lf 8781650066171335786528) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1630343) (lf 102263910039610) (lf 7453340383171314171946) (lf 1630343)) (node (lf 10920940896786848186376) (lf 918834387998048310) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 58829979623499) (lf 137999044263958) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 6125012663782550487052) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879587985) (lf 7896017197248293535772) (lf 1071967769371410506) (lf 11879587985)) (node (lf 16040452267) (lf 117653516124224) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 1130514568285077542) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056381) (lf 7969714097152671875092) (lf 2056381) (lf 2056381))) (node (node (lf 120407060603027) (lf 6863008545114027376684) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107986675685277862) (lf 8456503368) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956382669815962) (lf 5682227753418909384712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 1071978764487606294) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 1053941275965259828) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 9150621013826612281444) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 7969741112153366380552) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539285) (lf 792723701350400036) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 999889284209819684) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 963869284760207412) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 1130494775062216712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032805) (lf 7231979435594699227144) (lf 8121032805) (lf 8121032805))) (node (node (lf 80999653353768227677749252) (lf 126453166161992) (lf 8781505964177399201848) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 8634112154473037873206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980293) (lf 1130500273828397082) (lf 13758980293) (lf 13758980293)) (node (lf 2007267) (lf 7969732107153134878732) (lf 2007267) (lf 2007267))) (node (node (lf 14295408787) (lf 954848888547180572) (lf 14295408787) (lf 14295408787)) (node (lf 3691421747) (lf 1035945568885194816) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 1130514568956166192) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 7453340371076686266388) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 1053936877918748716) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414164371814629402) (lf 9150548947436481200212) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967029918) (lf 747672307484508168) (lf 14967029918) (lf 14967029918)) (node (lf 3391797) (lf 972862188887408666) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3424627) (lf 7453313359374526644262) (lf 1089541)) (node (lf 127005875364007) (lf 1116991672091082804) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 1130491476795719692) (lf 1630279) (lf 1630279)) (node (lf 9224435015574619766954) (lf 8781541966586139164680) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 253963) (lf 119856096591962) (lf 7969885257028256448574) (lf 253963)) (node (lf 130303739125925) (lf 1116994970222854202) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 1130507970812559392) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 6789194529629104635916) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546408279781031942) (lf 8855392004271011168284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387139475112869908) (lf 125352782102592) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426882121) (lf 1130525565012131902) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 747687700647411734) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 8634058105779951190060) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 1035945568885276758) (lf 12685058221) (lf 12685058221)) (node (lf 15772442787) (lf 7305604282303086018568) (lf 15772442787) (lf 15772442787)) (node (lf 3277119) (lf 792721502327144480) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 1035922481624170540) (lf 8781541983078813581350) (lf 11074117765)) (node (lf 3825606693) (lf 100062001102902) (lf 3825606693) (lf 3825606693)) (node (lf 48933166964745) (lf 1130491477332590612) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929871) (lf 7010429357724455305228) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731789) (lf 136348771008632) (lf 972885278631592004) (lf 2214731789)) (node (lf 3154468903) (lf 981886981804605498) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1130512369127571492) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 81370839957524) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1035913684658733084) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 116556688949320) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558295504352788506) (lf 1130525565817438282) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277077) (lf 972874282441244694) (lf 3277077) (lf 3277077))) (node (node (lf 10625756967207516225552) (lf 9150404814656219037748) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015911309471) (lf 1053962168028708954) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273482311) (lf 6789140484234552836104) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293515) (lf 6789149506826970382372) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79174032212100) (lf 1053944576715079738) (lf 891806191687614506) (lf 79174032212100)) (node (lf 58826892337187) (lf 8043744286519220420662) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291179273090748661770) (lf 138000118136854) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436268718) (lf 7231817308207136849932) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1543675923) (lf 6863008536317934354460) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 128649974579264) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 137999850209318) (lf 121510599237829) (lf 121510599237829)) (node (lf 1810621) (lf 7969732111551181389844) (lf 1810621) (lf 1810621))) (node (node (lf 120409073868947) (lf 8412535047308448284716) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558581) (lf 125352782102600) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804045) (lf 6493884492663606050824) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 7010483408616565243930) (lf 3277089) (lf 3277089))) (node (node (lf 15235113123) (lf 954862082686779444) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 9150639029324633423974) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 7010528434717234380808) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342681) (lf 7305739405685070168100) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 7305676356389798494246) (lf 1597573)) (node (lf 1026919682161262724) (lf 1026919677798645812) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840311491) (lf 1130507969201946632) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032777) (lf 8191210127429340741640) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000834017453136196747268) (lf 1117009265149542484) (lf 882806689014251576) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1080963974583681078) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1130512368456482842) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 6789149493632830849036) (lf 2023651) (lf 2023651))) (node (node (lf 12147990677) (lf 1035913683047809052) (lf 12147990677) (lf 12147990677)) (node (lf 12282405043) (lf 1053962166686400576) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 1130534360165761072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 891794097059708948) (lf 3227907) (lf 3227907))) (node (node (lf 6936696433977169445004) (lf 963864884029227052) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399648939) (lf 116556689047636) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859683) (lf 882780298318888968) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 6789140497428692369440) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 8781478932684030279718) (lf 4630585349)) (node (lf 1035927981531652230) (lf 7896044233139708969014) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821732469624815622) (lf 1103478675124649996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726093) (lf 8191327221019652587528) (lf 15906726093) (lf 15906726093))) (node (node (lf 81605370723245044590002182) (lf 1035953267949748324) (lf 909831585313407038) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1026922976333332538) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174915729) (lf 1103500666699710496) (lf 16174915729) (lf 16174915729)) (node (lf 8523800663) (lf 8781505939988143390732) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416360585) (lf 963856088607408156) (lf 12416360585) (lf 12416360585)) (node (lf 103916265447589) (lf 1080992560946430016) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769417) (lf 1130512371275055172) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 90166933094422) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 1035922479141093420) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 8634112172065223917654) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339076) (lf 693629116385280008) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195205) (lf 855771897110446112) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 837769590141796359) (lf 8781559997477323096102) (lf 13221798021)) (node (lf 7046897701) (lf 1080963973643763766) (lf 7046897701) (lf 7046897701)) (node (lf 57729259970569) (lf 1103478675661520916) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076833871) (lf 7969660049559096819724) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288604689) (lf 8043555121041219354652) (lf 8781560015069509140550) (lf 3288604689)) (node (lf 7449468967) (lf 1026922978078392378) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 1130534359360454692) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437688) (lf 7231817312605183361044) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50031738740763) (lf 1116978477951549468) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730988573316399126) (lf 117656200593480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245066955) (lf 1130525566756962392) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 972881979022753814) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 837768495193604148) (lf 1335331) (lf 1335331)) (node (lf 105015844126878) (lf 1117018059967332448) (lf 105015844126878) (lf 105015844126878)) (node (lf 61029808136231) (lf 738665112659066888) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 747687705076613156) (lf 3457357) (lf 3457357)))) (node (node (node (lf 352267) (lf 119856096297024) (lf 828759095439196208) (lf 352267)) (node (lf 90067113590792198824411146) (lf 981884780768084022) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 138001863180310) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856913457) (lf 6789122472035066576908) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 8412535038512355262492) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 112156629106752) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406036) (lf 1130507971483648042) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523604031) (lf 6789149498030877360148) (lf 8523604031) (lf 8523604031))) (node (node (lf 8043618171440365453450) (lf 8043618180232095678508) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543157) (lf 1117024657037197384) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 630578721601978376) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 6125057707475405668378) (lf 3408169) (lf 3408169))) (node (node (lf 29140078338083) (lf 98964502806580) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 9150666053121420951658) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 6789194527430081380360) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490139) (lf 7231979450987862016036) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 7453367401470543560740) (lf 548869)) (node (lf 55528894341157) (lf 8486457135990288580660) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1103463281693196296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 792708308187611144) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1663115) (lf 126453166161984) (lf 8191327243009885143088) (lf 1663115)) (node (lf 102815948431523) (lf 1035927976699232310) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 138003608223766) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974899) (lf 7969714092754625363980) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 837755297430192156) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 1026937269984591936) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106587159) (lf 1130525563669954602) (lf 48934106587159) (lf 48934106587159)) (node (lf 1040449) (lf 8781397857995132813332) (lf 1040449) (lf 1040449))) (node (node (lf 15944730714125) (lf 918828887084367916) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614297269) (lf 1053954470105055308) (lf 136901614297269) (lf 136901614297269)) (node (lf 105784551419033653416149022) (lf 6493920521460625080328) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 6789149501329412243482) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3244399) (lf 7305703377987562766374) (lf 1204363)) (node (lf 6912598055) (lf 9150611980239078457396) (lf 6912598055) (lf 6912598055)) (node (lf 125908377182341) (lf 134699302060040) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 7969876220142187741192) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7526974222789667537028) (lf 1117010364661170262) (lf 909828286778523704) (lf 7526974222789667537028)) (node (lf 1351106279510458404) (lf 963872580610555962) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13758931085) (lf 1130534358689366042) (lf 13758931085) (lf 13758931085)) (node (lf 2056371) (lf 747674510937079820) (lf 2056371) (lf 2056371))) (node (node (lf 99516339626117) (lf 954848888547246108) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 128649974775872) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568553951430) (lf 134702523285560) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 1071938082557460500) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615890572) (lf 918828890439909420) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150620029082) (lf 1080980467258097748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772459235) (lf 74773770190856) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 7305658338692754096160) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 136348770959367) (lf 855775195645329446) (lf 4630683653)) (node (lf 7046750245) (lf 8633913996089433210934) (lf 7046750245) (lf 7046750245)) (node (lf 126457193447558) (lf 1103500665357533196) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676941) (lf 5682263784414951669772) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433739) (lf 1117019160754192486) (lf 8781650082664010203198) (lf 1433739)) (node (lf 8707709974640019669132) (lf 8633995063081749282874) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1966224) (lf 1130494776941264932) (lf 1966224) (lf 1966224)) (node (lf 16712130791) (lf 999876090070286348) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139169) (lf 1035913683048071196) (lf 14564139169) (lf 14564139169)) (node (lf 9002839869819446395028) (lf 136347898544192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384981) (lf 1130534361507938372) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 909818389160312854) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 1053936879261270060) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956087) (lf 1117012562409160794) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 7231844327605877866504) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 8781541979780278698016) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 1053942377691824182) (lf 1071947978162110502) (lf 581639)) (node (lf 7046897673) (lf 1053942375476953142) (lf 7046897673) (lf 7046897673)) (node (lf 58829174317131) (lf 1103500665894404116) (lf 58829174317131) (lf 58829174317131)) (node (lf 110621361578709332567638062) (lf 747674506507763724) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805715081) (lf 774704906270769180) (lf 8781650087062056714310) (lf 10805715081)) (node (lf 16040468655) (lf 1116994970625966138) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 1130507971215212582) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 7010483405318030360596) (lf 2056379) (lf 2056379))) (node (node (lf 85232590957989897410068490) (lf 8633886968994110799916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855785096552530086) (lf 126450683084872) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224371956933029675162) (lf 138004682096744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244315) (lf 1071965570347876374) (lf 3244315) (lf 3244315))) (node (node (lf 11476967587) (lf 98962489475124) (lf 11476967587) (lf 11476967587)) (node (lf 4362592305) (lf 131949851967584) (lf 4362592305) (lf 4362592305)) (node (lf 131407143526599) (lf 7010510420318724866056) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424597) (lf 7969759141945038684196) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 8191264186018032074788) (lf 286739)) (node (lf 99517413499013) (lf 8043744285419708792884) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042054213) (lf 1103469878763061256) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 7305739390291907379208) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217707533) (lf 8456241163) (lf 7231979461982978293816) (lf 42334217707533)) (node (lf 129205167055019) (lf 100064014630966) (lf 129205167055019) (lf 129205167055019)) (node (lf 182524098199620) (lf 1130493676758532122) (lf 182524098199620) (lf 182524098199620)) (node (lf 1666396739890462770) (lf 6789140486433576091660) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182981059645083369476) (lf 837755301054070812) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 131953275027600) (lf 116556688949312) (lf 131953275027600) (lf 131953275027600)) (node (lf 47834326425623) (lf 1130507971886301232) (lf 47834326425623) (lf 47834326425623)) (node (lf 925793) (lf 792714905257377812) (lf 925793) (lf 925793))) (node (node (lf 88521223397517) (lf 94564442964012) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 1053954471447314508) (lf 1531963) (lf 1531963)) (node (lf 14967062742) (lf 8781316786604770230280) (lf 14967062742) (lf 14967062742)) (node (lf 3178801) (lf 8191102050933888303130) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3482023) (lf 7010591501604692099110) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1053941277307781172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276495052932) (lf 1130484879725854732) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234498250) (lf 7969885227341442498568) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 253969) (lf 1053962168901124186) (lf 7305793463174249873470) (lf 253969)) (node (lf 97318390292621) (lf 1035930175722225722) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1103478676466827296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 7453250294686092181516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777031044682629126) (lf 918820094346887196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 6863008549520194945170) (lf 1035953265466703936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882133) (lf 1130512370872401982) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 999883785980035094) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 8043744281021662281772) (lf 4228128799) (lf 4228128799)) (node (lf 12685107381) (lf 9150566962934502342742) (lf 12685107381) (lf 12685107381)) (node (lf 15504007363) (lf 6272586614173472079880) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 8191120068630932701216) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 837764092583575559) (lf 7969885243834116915238) (lf 11074084997)) (node (lf 3825524745) (lf 954863182198341686) (lf 3825524745) (lf 3825524745)) (node (lf 57729259987013) (lf 1130534357749841932) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 6272559594774731063308) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245867654) (lf 1117021359777448042) (lf 8781541999571487998020) (lf 783713206245867654)) (node (lf 3288719399) (lf 981886979791339578) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1130504672546062372) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 855765297221779476) (lf 16577781943) (lf 16577781943))) (node (node (lf 118759605141652) (lf 8855464061865049227292) (lf 118759605141652) (lf 118759605141652)) (node (lf 34638441930791) (lf 116554675683400) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 138001997692998) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 855777391849848854) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293661) (lf 819754093060210740) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251527134608588390430) (lf 8855473103149164445786) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9003074083391570215076) (lf 720650714149552136) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195211) (lf 1071944679627227168) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 981886982677020730) (lf 8191210146121038413866) (lf 1122313)) (node (lf 1400875) (lf 8412670160794827784246) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 137999446966294) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058031) (lf 6272586616372495335436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1319057) (lf 8412526031313100505116) (lf 999917871512141912) (lf 1319057)) (node (lf 12819226791) (lf 6443040832) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522401300) (lf 1103500667102363686) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007229) (lf 720657311219318804) (lf 2007229) (lf 2007229))) (node (node (lf 120409073885339) (lf 819749694476828716) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107989974287311014) (lf 1035953265466703944) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832853205) (lf 5903588682303826657288) (lf 14832853205) (lf 14832853205)) (node (lf 3178785) (lf 130849266532374) (lf 3178785) (lf 3178785))) (node (node (lf 12013854883) (lf 1080962874132135988) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 1053967665586847844) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 8191102041038283653128) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359063) (lf 8781442902787499622436) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1071946878650482724) (lf 1138821)) (node (lf 810742502000967812) (lf 981883681256456244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 1130496974085505032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258185) (lf 7305766411889671651336) (lf 7047258185) (lf 7047258185))) (node (node (lf 81000833945388945089052676) (lf 136348770959432) (lf 7305793459875714990136) (lf 81000833945388945089052676)) (node (lf 8633913991695816810634) (lf 1035927978309894198) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14832738507) (lf 1130504671874973722) (lf 14832738507) (lf 14832738507)) (node (lf 2007251) (lf 738667311682322444) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 981870486714056732) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 1080981565829988416) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 1130525564072607792) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 855765300040679444) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 1116987273641459756) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414162721943142426) (lf 1026937269984690260) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610177982622) (lf 765686706262425608) (lf 122610177982622) (lf 122610177982622)) (node (lf 3424565) (lf 6125057710773940551712) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3506547) (lf 7969822193439333613606) (lf 872488965)) (node (lf 819750800901554310) (lf 837769590544482358) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56630687899719) (lf 1130493675819008012) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444022773874507946) (lf 7969903241739952013320) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 647179) (lf 136348770959456) (lf 8191246185913173721150) (lf 647179)) (node (lf 130303739125901) (lf 102263037624378) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 1130511269347491872) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 792710507210866700) (lf 2007221) (lf 2007221))) (node (node (lf 10805747849) (lf 9150539909450900865052) (lf 10805747849) (lf 10805747849)) (node (lf 11363446580124630417428) (lf 1080990361923141696) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53332287332425) (lf 134702925938750) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 765702099425329174) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 9150566939844758159404) (lf 6375596059) (lf 6375596059)) (node (lf 12685058205) (lf 1117010363385905238) (lf 12685058205) (lf 12685058205)) (node (lf 8634112179769926238370) (lf 7453178234893030866952) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 7231952427191074488352) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 1026919680415924276) (lf 7969903258232626429990) (lf 13221601413)) (node (lf 3288637449) (lf 1026920777310011446) (lf 3288637449) (lf 3288637449)) (node (lf 57729259986953) (lf 1130493676355878932) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574823) (lf 7231790286609372577804) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473613) (lf 6641602571436743295004) (lf 1071964470836527172) (lf 3288473613)) (node (lf 4228243499) (lf 1053944574500405306) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1130514568150859812) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543862660726840) (lf 6051225691885624573972) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 32437539397651) (lf 9150638988642703196188) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307581975) (lf 981902372551442504) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 138002266128458) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 96764002959382) (lf 3162391) (lf 3162391))) (node (node (lf 10805829789) (lf 819754096684089396) (lf 10805829789) (lf 10805829789)) (node (lf 860289795624386718) (lf 1080983765792981082) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029942616135) (lf 7010501413119470108680) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 7305658340891777351716) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 1116994971498381370) (lf 7231952435987167510576) (lf 1138699)) (node (lf 58827831877675) (lf 963870382258569270) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 138000520839190) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436235950) (lf 7305604284502109274124) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1812111379) (lf 819740898383806492) (lf 1812111379) (lf 1812111379)) (node (lf 4362477615) (lf 131948912115776) (lf 4362477615) (lf 4362477615)) (node (lf 119311307415701) (lf 1130534359494672422) (lf 119311307415701) (lf 119311307415701)) (node (lf 1126034063100707004) (lf 8191093040436098662420) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 6862900449933387776138) (lf 819749698637578284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825655861) (lf 1053968763756265544) (lf 3825655861) (lf 3825655861)) (node (lf 14832803997) (lf 7010393326728413020168) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 7231844337501482516506) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 98962489540660) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 9150666050922397696102) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 7305676339897124077576) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359067) (lf 7453313358275015016484) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3441003) (lf 7453250308979743342630) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1053941275965521972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 1130511267736879112) (lf 125908377182403) (lf 125908377182403)) (node (lf 1925227) (lf 855758702970912776) (lf 1925227) (lf 1925227))) (node (node (lf 112710479126669) (lf 981902375571374166) (lf 7969885253729721565240) (lf 112710479126669)) (node (lf 26941055131685) (lf 1116992771602710582) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1130514567479771162) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 7010510422517748121612) (lf 2023635) (lf 2023635))) (node (node (lf 14295474325) (lf 1053928081825726492) (lf 14295474325) (lf 14295474325)) (node (lf 12550840499) (lf 1080983764853276736) (lf 12550840499) (lf 12550840499)) (node (lf 999917878962176198) (lf 1130507972423172152) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3252619) (lf 8191264177221939052564) (lf 3252619) (lf 3252619))) (node (node (lf 8117288054694580748428) (lf 1035922479140896812) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399648923) (lf 9150611997831264501844) (lf 103916399648923) (lf 103916399648923)) (node (lf 6913040483) (lf 891787497707847688) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 7010501426313609642016) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 7305766428382346068006) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8043618185729653817398) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 1130500272888872972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906726061) (lf 972852293282758664) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187979) (lf 1117018061242564708) (lf 8781560010671462629438) (lf 1187979)) (node (lf 6936768500368374268044) (lf 1035930175722291258) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1966284) (lf 1130525562998865952) (lf 1966284) (lf 1966284)) (node (lf 8523800631) (lf 7305793435686459179020) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563844233) (lf 8412679153700431380508) (lf 14563844233) (lf 14563844233)) (node (lf 101716973625493) (lf 1117021358502264896) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438565960) (lf 1130514570298343492) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260685) (lf 765703198936973334) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 94566456492076) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 1035945570495938646) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727339044) (lf 6051252706886319079432) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260741) (lf 7305793446681575456800) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7231862348606289805445) (lf 837769595577647158) (lf 8191327237512327004198) (lf 7231862348606289805445)) (node (lf 7046733833) (lf 1116992771199598646) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745161) (lf 1130500273425743892) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324303) (lf 8191020978444014092300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 8412490002516081475612) (lf 8191327255104513048646) (lf 9731940489)) (node (lf 7449600047) (lf 8634112156672061128762) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1130496976098770982) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521802424) (lf 7305604288900155785236) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 50031738707987) (lf 6715425585324827770924) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107957927) (lf 119853210615880) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 134705073422430) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 999903577189629974) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 98960878862388) (lf 2617548835) (lf 2617548835)) (node (lf 105015575691422) (lf 125352782102624) (lf 105015575691422) (lf 105015575691422)) (node (lf 108203214782563847118798918) (lf 8781388844198808289288) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490125) (lf 8781397866791225835556) (lf 3490125) (lf 3490125)))) (node (node (node (lf 614411) (lf 6442975239) (lf 7969849220534656024624) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8486484158687564480566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 138001997414422) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584210993) (lf 7010483400919983849484) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 8486322014807327686684) (lf 14161191059) (lf 14161191059)) (node (lf 4362477585) (lf 1026932871938015296) (lf 4362477585) (lf 4362477585)) (node (lf 9002984002601856041108) (lf 1130511270018580522) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438225983) (lf 7305658332095684329492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8043618172539877081226) (lf 8633913990591875072044) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 66524816023605) (lf 131949851967560) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332690034775) (lf 8781280757807751200776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522857) (lf 6493992588950267789338) (lf 3522857) (lf 3522857))) (node (node (lf 3557138469) (lf 7822338320538517733428) (lf 3557138469) (lf 3557138469)) (node (lf 14161600707) (lf 1117021358905032810) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 7010555456314998652936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244383) (lf 7305766427282834440228) (lf 3244383) (lf 3244383)))))))
set_option maxRecDepth 524288 in
private def p32913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46d406481c9038a358c6458ca70346061407c806322fa461c3719191017a0b5467b8237069a04b43ab87590e2e1c6c3b7876503a6058c0b0858104f225628dac0b5234a46ba8d6c0b5235e0b948c68c4f016a46bc8d38cc5005a26bc65381852362342c37686e9058e079467b82d500ca00c406a918700f21b9437181c90912358c6458d5922fa03e42a891aca36721043b251b1989e02d48d791a7198a03548c382e500f20a7437386e50dc60aac14d8cdd005a00c402089af194e061404a87390e2e1d8c1ee81c90912358c6458d5901f215440b151af8dda1ba437386e3058a0b2404282eb0441468e373916c84e30b24110c1e7053502d63fe8d0b016a09c48d38d1d0542313c07087fd1a1609c48d38d1d016a0a846278081053e337402a80a5031e329c0c080b50ffa342c13891a71a3a0a846278081053e337402a80a501521b948d1849b1ab2154411047c1907e1f028d1cd1d0542313c8d1849b1ab146b60b180bd23571d948d4c8410e89468e68e82a1189e064c63580f700fa468a004c1630eca1da438d87230e8a1f4c05e800908e5468e24586e52216129c6b18d4722fa06dc8d151a78382469637389a185ca0f72138c0b50ffa342c03e8cc5230e268406080c5039207146b18c8b194e45f48bb80f904e2035406c8c4f1856012c054848b0936129c6ac8d470aa2468e1f8816308e609ce3b488290fa509c607c806300fa1b9c37286e3232202f4138827315c6058456987630b021c5c3b781d2a32303e40319190934326841ed86e70d4e1a6c1b691a185de0f728cfcc2b233b012c03a519b8dce1b948c0c08302f545de8c081850102313a4d0c6e7134246648bb8d1d07ba030418451998dce46560e083dca2ef1ff468580b5053e33741508c4f00aa02044d08851198a460c6159195030202948bb8361232f092c67b519580c203748c382cd00fa46340e481c51ac6322c653917d232703e405e91918e861d143a387170e361c7c3b787650eb6074c0b1857f025d463637383dca307015404086ed0dd6037c10b80a5005a04f40d089af838a45824d0c0c3018e1ff468580b505ca347414f8cdd0542313c02a80a505de33dc066885100aa085c01691611342092c09e8c2a93431bb437581a10286092c61548db8eae20fc3974851870a0f6a3a8c8410ea102d605a86e707b221441ee40b5816a236c8c6485193420bbc1728cf71a3a09241208d2b19ba0e1410c40b58dca214405a86e30d4a1a6c06081c9038a07046b18c8b194e03e48c18d59226e35442938511135d463e4228830a31b1b9437186a50d3607240e28d631916329c2a88d59226e3544293851113611ff637386e3010a1ff28c5c49b09094626043848891b71bb437586e50dc61a9434d80c1018a07240e281c11ac6329c66285850aa246046ac9137090a149c46d849b0345461689b85268ffb0bac14b4221a216358a05ac0b5230a329a10cc2190036088205ad187198a06a405a80af13421ff437386e5010605ec0bf818d0302063c00c802d01e631ac627803f012a1cf438f875304363374102810aa30f06b464551858366322a8c1cca7198a46048be807b0dda1bac372855111ba058c0d181a10ed2014c054872309161f4c23983f1094e351a8c0c181030606146358c4f22ff014c052517d8dca1b8c25b84b322f7354489b8d58a2f345cc66e51778dce030406183e0a2eb01ac177917383ca08da4d0c6e707b2268434d869307121b728b8c06b05de079411c516f8dce01d48b6c0c101860f724e2c70113471c344cc49a19342271438089a2938b18746b349a18d461a4c37485cb0b9201746b3869b1342443c3068c2b138a099c2fb916b86c234aa8b4c01d0062085a8b3c051221d45964e58707132d458e06f8074a2c31b9c372915f810605fa1edc6e707b30f6c06683d88f470bcc33c472d8e5a1e8a8a9d1530f4907c635a85450dbd07be0f781f10d5d1e564218794a2b31adc8ac515d81de076a8adc6c1086e144a8acc31d0689455e0f58032a2ab0ecc08e91548f3f21143cf51558d620c7c1c58344a2a721143c951518d6a0c7c0928344906b20d434747e790761f9a3fec9c30e0e26423d6c7fd100e1eb28a7c7e30fef21143fb46db8d621b6a8a6c0ed06111fbe42287eea2971b9c1d383a906560a523cbc83b0f2d45260fa82ed0529451e1748294a28b1afc1e38358a28714b48a0c4cb09d144fe00c802f085544f60f481e7226944ee1d39135010a079c1758294a273079c1588292a26f021c1fe848887571b9c1d883aaa26b1b9c1d5513380da111c3668444a2631f1c897c8290eb944b61d7831f068507ae0f481eb0d5d147e366851f225701b4223512980da1112893c6c90b1d3c8607f84e29da73c84769850d1e3544960e18590a24726641d88ab68dc31ac43705121819a076a88fc6e30dce2b8a88ec069223703a403a511980d201d288bc113041200ca88ac2e70ced120604384808a4b149434f851ea227308c2a88c24842b021c1fb8214a22301b41fa8446a21f01a4886c0eb00e9442e0e18592a21301a42234215892a1202106c215041a00ca883c64b0d4a1a5c882c57922070ee437b51018af21bda405c843101543fe2368554a1fb040c0bc44d789aa135c01950fb8afe133c2a950f98a6614d453150f787060dec528853314a943d6114837904d1) (ReplayFast.packedGroup 6 0x1b9c8da49cb84fe02f48d4878293471b9c1ec83891346272a61bd241186e30ea926c04b22c51c7e25a84b924611c6e03280b505a601f405e87470e3e1ddc3a2871b0f06078c373827f0c4248c42ee91b5045d492e37286e31a0644dc68052498dca1b8c242921f0916491e01b8096a48b036c06b8c04a437036c90d86211845490e120824b1825490615282a1199148fe1208ca8a47b20e4399523b83060742918c6e50dc6308c89b8c20a30f00248f6922d0dca31cc8c381ad037648c465551ed8dce1b8c03b807b00fa324466f81c523d948b606e922d1955461e0048c732442018c05a923505a61b9c8c352398c4233b291bc18103a148d637286e3096a12e4919cced226e33aa918d10b19e548be03180bd23ae04d2916c0db02863052910c0f301f24882915c6e50a0a14442cb8cf2a4530ccc8a98394a44f21143d252258bb217746a7522381b6035c8c58c04a44326bc648521f8dca1b8c0439137090a126c621521d81ba036c608521b8ffa037406d8cad2433050c60b5217835a06cc6464c37853e30da90acced0bba3522909c8410e7548468c58c38a41f1b943718c91193e177489b8c9c97a71c045e9520d8b7e463e347918f1011482e37c8bd4a4130394903c055014948164208782a40706ac0c29201817a025c8ffc743107e1ce28fec081009602928fdc6ed0dd6012c02681a4a3f312d425c8d488e571f2405e872b0e9947de38f91f58e8e02f28f9c8390f8947c6032806719d5462e04086e50dc6462a8f7c3f30a2211028f6d16105d647ae016829aa3b3464465851c98dca1b8c25a84b911bb345489b8d1284e744dc6a64009801246bc3fe82ef016a1b9c1398c3b232a23728e0c06323b132ce07980f9135e324a46eccf901ae01e416982ef0dce32b41ee81a90392071463a8d072382324a139c0b5001209cc8d782ef0dda1bac373807d05b223748f583d907ba0d340d481c9038a068c8f682a123e212ec65980d7054247246378c6d07d647ba8f8ccbf1946472c8f7c18511b1472603182d900fa02f43a3871f0eb604b48e480f91945472603186e50dc604b4099800f01f214448e48c9d226e327a8f6cc351862312461980dd00c612ec8f051eb85de46628f4c04f221d479e02791188e4f1c9c05e51e5809e01d246ec0b500120bbc3738c3f232a23728f1c6e52215478607c91d8a3ab1d6c09651c780c604b28dfc087019d237616c807d05de1b9c65883dd01aa06a40e481c518ee345c8e08c9484e746bc3fe82ef00d61bb437586e70dca1b8c1b0919907c208dc06281a90392071401881dd03ca068c2448273237e32c464a8c3f199633e468b8d15030a154415188dca37f018c8e291bf238e472414f82a1186d471e1698cbb188a327c6aa80dd2383061425d9192a37f1bb437581a30dca30ec6648c93195a340c68382a5030a154446e4273818a1ff48e08c7480130bbc035800903ca09cc00482ef016a1b9c8df91c7035207240e281c107b20d348ea51dfa3ae02f28ecd1d90179477641c875aa3b732e41f58d20a39732fc1f58d2499670b4c63c8cb3192e018c07c80dd025a472c8ebc75b10721d1a8eac0811a56015403591d723a947663918748a3af01d43c8c7911836098c61451d5a38a32c464a8cf918ee345c16c806301f212ec096875b0e3e1d1c05e80d91a5301d460c479184c2099469447278e960c0c3938790a3a7474465181bb18d947460d981b7190d473e3108c80a38b01ec03e8c9280130bbc373800907b9064e040819322fd470e41f87568013002437686e905de020469582c100d602d406081a9039207140e091c300fa0b648e7823706c246748e251cf999631c46478ca919b2037425d9193010206040c180a500a6315a8c9c063232547362888134a39731e46928063097602f28e1c1c1038a07240d486e719f2324c63a8d07195a0b4c03d80f900c612ec06e9187817a1d1c38f875b230e0f628cfc2ef00d609ce1b0823680131bb437482ef010234ac16080b50dd61b94371801b005a00c44d791c7018206a40e481c10152029424481a1091606048cf802d135e077437686e905de34ac160807d05b2470c03180092396325468b8d1501f212ec2a8862108ee09cc0b1476990521da28e5c25704aa0a7c8e48d23027a308a8e4c2d900fa1b9437184b50c4226d413f87830e361d1405e80dd191a154465f40099996323c6548cd919ae03e406e8008a38f0bbc8c651c5a38a306412d8d0ca38b095c12a8c1aa3871bb437482ef1a560b0437391c107c20d8463c8c7704aa31c28e0c02d135e00c437286e30392122463b8c7118da3204643829f0c4215444da519fa33e31d28dfc6e701820f72669ccd31826114466a519f995a33e46498d071a060374169807b01f2002625d8551001134ae37386e303da0a6a024c1e100fa129c24d8d471ab201241f880148e2f174c22040b5816a46ec8de8d2b00d6337438b91a304b6467a8dec6e706c20f628ddc0b519ba1c5c8d18cf7048a30ac034919ca3730bac1ee51b78096443a391c7230eba04b28dac34d07b146c611b9187869a04b28b5c6a70d360db41ed40b58e2e02d415d8d1d230e30ac1ed824b04c245ac67b51ad836604b28c8c18f2335461e38b805522df01a48b747178e2e03148da4717989e02d48d791a7198a035417280790dda1bac8d88d0b235a)) (q (ReplayFast.packedGroup 6 0x20fc39789b9192a03b41718309143201cc0698c330576323c12f8ca49433117c65248f186c2469c93543038e460c0c64a86ed0dd6041c0d08a130f4a0e24478884d240e323c0718081069a28b464c925d05c631b4695830900c6494464991c5053a1d7416b81e110522862516c303192a1bb437581070342284c3d2838911e221349038c8f01c60d341b082e5192231b4184806503be494414e82af0eba324c8e2882905aa28663c3827e91e31b8c3c7c91f0e1a255a181c6ed0dd6041c0d08c8d0f4a284c1c283730dc61b9c18188f1123e24341f28c57193209041b08c908607323437581070f4a284c1c286930dc61a94426830309fa1e3c1f28c9906c232440a6824101be27b68f38c8e8f1f49cc4f64303820e213464680dd0f4a284c1c2834d0dc605246368723181a018c928825704961d5c6478c91107e01541b081e50f1e326410b82d107ca0a7418187031681284e08387a50dda1bac3718c9714260df41c08a19145a068459f891f0a9649ce0848b0aa40f020490352718dda1bac0d086e3119e255c426920781c60aec9034a2d992e1a9c34d8145181a0dac13091a719292866349869b0dc61b7c59f4a13820e1a9c3768693068a1b8c5098a2d0e0228ba509c6e50dc6286451786930d361b7c2a48a130b1e1614651526f83da0ba414d526b9922092c64a47258f1200544018724a4d30b8c11b5259a3ba04ba914c0190096069c0be47a58f4a495c92f51a39916447e340867496630b8c8b94a7984ae323a444c6ed0dd6033406081bf24d60c223d2c6e30dce1e9488f870715611e9637187a514b61e9437186e7063629e459881f707b222241b991a3245227b28d1c8890dc60e2c8d1488999321b8c44486ed0d261b9435386e71a3e49649348344a4db07048d386ed0d261a9c42889af23220d140168019235e085a935c2bb034d461e8c38ce096631e9437686930d4e2cc41a486e50dc61b9c1ec8889193249a6089811d02f92cc63d286930d461ba437186e707b227b466882050b962cc292cc6e306ee2fbe3828a1e94f31e943718b408f4b1a4c35186e90dc61b9c1ec8a791a3e496418d83950f4a21143c9870d24d20e2c3838a2f066607dc10285cb17dd49a6371870717fd499e3898be4a4b31b8c92c4a798dce0f6434986e50d361b8c1b9838306f22a6454d8a810dbe152453c858f0b0a34d2932c74b0179498e8d391ae8fcb210c3f25261891234c292dc29b19f9495e37186e724b6495c88f525f8dc61b9c92d8ab0a4bb324464c86a70d361b8c3738c6d06e20d5c523925b8dc6496c1df83c91681496e3718a9b0786296a92cc7071535495e1e38a46a4ab0c5c1995253a43e34c2927cd31096a34ea911c0830dc61b9c9115233838a0f82911c299052e00b40669160a3b7494463651cb837e46428d1c701167d444e5a0870d17fd262e04186e50dce262a4c6c0830dca1b9c01b8039188231844c5c0fb032205f20c9c0e103251c6e6498621193d0bfe17a82ff00121c6c124825504c2331c4c58c148e370bd417f80090e363394120824b199e306c4c5d1a323cd0bfe37382f305fe0f721f5d11318190bfe179871b0ffa1a6c37186e70d4a06a40e281c9038219e48e2916b0be20f64293834d1316476c8e584b705ee0bfc1f58c79192e144407c922e87d7098c1f58cc293171b944cc898d1316161490dcd2504c635828e6c0631a0e340465981bb239945fe25b84b3246526de12b8cc691cb037c8fe485181f626ba38dc2f50e36461c17991990dda1bac3718967231a07140e4867910a2068408d813d05ea461c47289b704ae30a24dbccf505e646340648361046e079466d48e584b2099460a8c1303ca1c7a428c8e501820314428813d130226dc8bf81851822460e1328cc2a2ff30344dcc265194926de60289b584ca31324c0c0c1018a45fa428c6eb0d261a6c352884d014a47f402b814d0a02153429385f1195632440c18c58909b21344288c2f030630ca428c189030a314a426cc55191a061c61a471b86e61bb4375871b05e64664426813d10a2259c8c681c50342260447249a381ba30d24c0c3bd0dca1b9c12089b5136e26044d18968936b1b9437382410e02260c4dc896b1347056c62b48e591ce1c0447249678dce0e241ec471f867e085a38dc84d02861c6c42689a30352458401780830dca259c05a87fd0dc61c7c3108489197606b46404967909a1c6c0d486e50dc61b9c4da897f048205744b389a382861c8a4b3c6e70dc625fc1b983bd0dda1a4c3539161005a006407d89a30692259c62bc3172451268e3738217070a0f62426c24b049a30a2391d21718da06ac637471f995a06b463a471b816a0b3c03287fd13464904125871b028604e46058c17181201f40f180f5025a1d7441487870cc609fc911921a8e37092c12080b50ffa493c3918c170e3e1c6a391c241249e49044d180b5059e01943fe813d109a33246388c5700fa078c07a87230cc5213692087fd24a601f403c884d18760e148c152538482493c92080b5059e01943fe925318ea32cc096875d10521d2405e84b50972492a929c04f0dd604f4120824d249e49044d180b5059e019437686e50dce078c1ec83852306085c0d38029005a05f433188290eba3224928c12d01f203d4629466380ca1d243bc80bd0cc608ba927c0d1243a03748f38ca8a483) (ReplayFast.packedGroup 6 0x1f416b80d901794aee67e835119f54a7669883511a4545ce1a6846b019a032494e92bb22e64afe062806100de1b943718cd7226e122466a83ed07ee14446698438a57b49cc94f8cc8a5774a7495c4717819a032406286e50dc634c489b84891a5e00c41f685110e2e08fa95cc34d019a032406286e50dc608dc018848904be355a95bc51115994a76939834d02aa234494e8621253e4ad666492b184be342294fc0cd019245ca94ec34d253a11aa8bcc34d019a03248bc529d819a03240308237047a07942e991ef2536337412f8d66a53717c466a825f1a9d336e12b826519b5468e228843a9113174c11c446b88d631dc1328c8888d7071c643929b038a31ec1128c7324e631d416b81bf18de03640d4806100fa02f43a588031056033406486e308d631c40f282390ba6468c06080cd0dfe19a433d830e88d7097c644422582aa23440df81c7038a06a406680c500c21b94353869b0dc61b9c1118371044a4a7c6378c7b190e036416d929b25624a7444480bd18621d0c3a28747006e20fc42088390e721c643bb824518e249b463a81e308d608bc0be85d3030219e404a8c8b04ee1bfc52552b1a53e092c63b529f837e01bc94f92b12567036490e8cb0a5634a7c11281c50d4e1a6c111837102aa23440df81c703520334030824b048a343c68b8cb104424a54414875d0eea4a9c9559298a55f12ec8be52ada23e331294fc1c504a634e494f80cd037e091412992a1044a0714353869b04460dc40aa88d1038e06a403092a5252a20a495581bf038e330c9538d60a5571b943738a83078628fa954ccbb226e32e2953c7750eba06a406280610dca1b9c096813301e615fc0be818103a54a7e0df824504a64a8494f92a599b649b468452a3995a49b465452a181b2330a94fc22502aa23440df81c703520334030929510521d743ba8cc3253306a406280610dca1b9c09681d101e64a62112c1c5044a0d5c1298d38844b0714112824b252d08964448c31006e071c643929b038a31ec16d81bf18de03640d48061019a4a7405e874510821c643a1883f0e72055446880c1018a1b94373822508d605f40c08095053a0c22235c1bf18de031437286e3005e03cc07d8489002a3144640846b0312025a444c98b048a31c44449206a53b01f403c8c7524fe30c294dc6e50dc612cc25b8c81226e31fa94cc18102f94a5e687835718ed22264448c70a52b0b540f1807d0dc61d243bc80bd045e174c32e867922fa358a949c0f9036601f41c8835725230584889928fa3ba1d9a946d257156146a600a80bd23521c62665c74b04fa1e26401878884431b8c3738ccb19f202141105289a512329a936c1e724d94a2e2448cd6a5130e44685528789123452942c1e705894a0e1708cdea5031d3421f87c98f6e1f2293fc0810dc61b9c1578296a3ff47fc05e527d83ce085a93dc745017946ae1c880bd235605828e5c0d901a632ac8e58c38a4f303d4639527799f20e446875273810a3282936c6e30dce02141558298a33f07948cf52638722058290bc06101a6485a92ec0d901a632c465492071869485e04a8073223748f439e511381f204b2695c39104f9333e2bf8bde943303b450c4a2f8dce28ba629c06b166128be0e289a0943306fc8b0802101061a9c34d91a724ea0dc24e3c07d04f923464e387a50606234450c80830dda1a9c34d86e9037e45848c8802124c649da50cc7011431271e4688701138d05ee04186ed0dd61b9437382e306120304071817b22c203ec0d349c7938e485c3d286a70d362864517836b199e469c1308cca945f234488d87a4938f234418180830f4a1bb434986e50d4e1b8c37389c718a6085c5178a19037e05ec0c68345070e34aa629c6a70d3600b40f289af06e128be38088d0938f020c37686eb0dca1b9c00c805900aa05f40bf81bf034d234618180830f4a1bb434986e50d4e1b8c3738c53037e05ec0c688d1145e0d141c3911291a30c0c62981bf22c200b48c886e311a21b9c571921701061e94353869b066249cc4e3925d24f249b41b552798dda1a9c34d86e906e6315c1de927786e2328416280ed24eb0b8c0675273837e458400c802d23221a9c34d829d2446085c61b8ccb234e03b41b8926f85c60c2290bc30301061bb434986e50d4e1b8c37381f7242e314c0df817b22c246440c6802d0692497451781ff138d485e38081f70606020c37686930dca1a9c37186e7143206fc0bd9161232206340168349242e07fc92e8995938e1c1c4ca525d8dda1ba437186e705920b1c928c2e10535485e3718bef97de28ba50ccc530f4a0c0c0378a1922370e243718d2b8e0e2cfa650c6e30dce49ba629c7a5060601bc50c83890dc6444a50cc6a70d36052c428836a8f4f210c3d3478180c203640d681d1025a47743b943038f0232541818c531432303409e8c9704c6329250cc781137326e464a47818606314c3c08069009a446a3c0cc0d0f020c0c6298141192e099c6524781994228643c08ca48e831e244018740945b323c509c0e305760c223c0c0610606314c3d2834d04ce097c1298c97191e324419f805903ca0d8410b8c6d193204e414e82bb0556485c6468c331926471406c803705ae01cc397883f0eae1e04478c12d001e09fa181c7a5069a041c50983030286051c6368c0d1942018c01c88f1193249740dc92510eae))) (q (q (ReplayFast.packedGroup 6 0x1b9c1a683d906ae32640e5857d01b20184039803b0496263494b517f8dca1d9c41c875b22d704bc516c5050b1d0bde3738225069a0f6406c81cd016e06a403086ed0dd63244673807b01f20d441df83c719ca0bdc0c081a102c2047c0a087670eca2b24678883910821d6c3b8812f0a56074a17bc0b71922030406286e7121e060c0c28c591872014c0a080a719e2129c674845b1585089606c80b703520184112865d192201ec88987570eba20fc41487390e9228b405e82f7198e097c67a42f7816e324403d80d90182033417b8ce1240e0c2461c829d006e45aa516c0cd0dca1a9c351869b0dc648d48b98cf719e619e40e4837119ce4aac92b846f19da44dc2fd465d816e19741298ca48cbb06a412580d900c201ec889875d10521d243bc865d048a28b232ec65d22fd472e2e98678a2ff091412992a4a2d7061404a4cd39a1649b466e465d80c206a4889875d10521e1c3bc874900f6036406080cd0dc6078c16a80bd045e174c1848679053a09fc13e92950cba0e440e48d3a945b06a406686e30442078c16a80bd045e47242e983c18cf23472112c1cd016e1bb437581a3044a11ac03d86ed0dd6073405b81a300c206a42359113048a092c3ad88390ece03e40c080cd0782058c0b08551131a088468b826f039249da4c6c0cd24fe284c66c8cc903924a4c668446b816e0334125824513190f0605b81a900c21b9437183c110521d748898133193e141489b858f193a144465143c18dda1bac0e680b70346060406c81a9019a018439a846b049609144c683c101f24a424c6ca2d192911ae37686eb039a02dc0d1918b0076033466b824b08d50f0637686eb016e068c0d080cd00c201bc039824b048a0f0466b846b942634521e0c053019a031437286e30dce44dc2428489093e334c051803114260a5c38f916b24ed089637686eb039a02dc0d1818101b206a40308c9100f603e4889875d0eb620a441c87490ece05840b18225231633b2112c07b03521a9c34d855119e607241b88ce724ae0f0423780bc816f06a406680c50dca1a9c34d86e30dce07140e381bf044a11ac05b898d06e2472c6738cf319564b048bf8cdf24460a6c14e802d006205f4244818119da01fc8ea83e525563384953927f105230e439f8094a3ab4b048e581d10f021dd493c882918b21cfc4c58095187126360df81c5019a031437686e50dd21b8c93992c923aa263425984bb096e45f492586790cea17c46a78cb91a5e35243408485243e462c24a82c51a2634f41f282a108ba26128eac07d00f201fc61d8c55a316340a4c6d273016e11ac0df81c5035201844c68cfd195a036494c80bd0e8e315441c800323a94a6693980cd0dc60b7c1688d0b23bf447c67c4c5588d606fc9398cad01b2071467e80b70352030406680c500c21b9437387430e8e20fc41c87390ede1d6c096929901e60f940be8cf903020c2462a829d0129263695680b708d607140d480612566000c4c6812d05ae477a959d2ad259202dc23581c50352033406480c500c21b9437186e7256605f4016802f01e61224096875d10521d243e380bd05ae0b6411c8d311a76174c2f891ef1a5d4ab60df806f01b2487406992ad19614ace0df806f259a4acc0e292cd259e060496480b708d6055446881bf0352018405e87430e8e1d2462a883f107220a4965876f0eb61ed41508277026632c468781d30b060f42967c2d7059a343a966c181038a06a406680610dc64b349568c55017a0b5c16c911f1a75315605b846b037e06a403087430e8e20fc41c876f0eb604b407a8c5525321c4c0e94c55986a262c62a52ad82aa23440df80cd0dc6036461a918b255a32ea966c181037e4b2c14e817aa597034c96480b708d607140d480c900c2025439e873b107221043ad8745026602f4282851105ae0b646978d3b0be21122964d273016e11ac0df81c7038a06a406080cd018a018437286e71a6a32fc68380d900fa0b5c96480bd0e861d1c41f88390e721dbc3ad9299025a0f94079800301ea345c0be8c69061206044c5829d012a3122964d273038e341c03e80cd018a1b9437186e7258e355489b84891a9a00bc1fb84b902fa350c6b18181007a11448c5867518921a0490b82a11a2d4b1e06686e3096212d46a68d63258b17c433c40b7816e071c1a6822519e64a7c66c825f1ac14b0e3108d54816f08940df81c50352033406280610dca1b8c37380b72396339c6559173258245fc66f922305360a74016803103ce05f42448cc7030233b403f92c310821cec04a8c3924fe095c67052c38e8a1dc405e83c503a145fe1129173038a339c8e5815511a206a406680610dc601f416b80bd0e8e20e43e2917f19da188467b867519ea09943408ce0a58300dc01c8c3913163162958c061007a1174039517f844a45cc23580c500c21b943719137091233ac1f683f70a2210e42288ce8a2e71b94371917e816f033406286e50dc61b9c9399173016e12cc25d84b722fa492c33c86750be235246a784850912487c24a8681005e00dc69e8d1302fa11741508181242d45ce0e292c122e6097c69c5173a58249cc8b992b0a5730b7c6855173a58245cc3e288390e8e055446881bf03520334030806f0dc601f416b80bd01b2487465892b9255b188495652c1a2e61f1441c8747069a06fc0e281a900c24a7c95e8cd11952) (ReplayFast.packedGroup 6 0x14449174781844a49cc67e80b7238a031403086e50dc600ec0f0801504fe0fb432cc62124c119563c083010f22089437180cd0cea0024376878105f649cc95480b70dd21b9c32c8655194e342c95582c103ca089493980b72512329c0d480cd0192018411b834d0796322c62c87b28cab089406680c9018a1b9437182570caa08dc95e925f00620794310928a8cab02dc1129273238a06a40308655017a1d2441487b50e8620fc3b786e50dc60d341e783cb0ca60c0c58e815b03a1196605b822524e647140d48061193234ec8fc86558dc6195432c8b408f03089437180cd0f2219d40049273016e1b9437388e305f22d1458f8ab3167a09dc6498cfd02be056c1e4878118e9238e11292730dc603343c8867500124aa437681cd016e06a403086eb0dd24a9c1f29253193202240c281a3058a238a953d1c50dc61b9c3938b4515662cf432f92891a75494e1f28d3b254e12d425c9252a54f0f9405b8c99044a49cc8e281a900c247e605e82570e8e334441c929f18f61d6c1a691128f231ba43c8868499b747e46a884b11ab131363a180bc8f234a9c96582a1053a0894037826519b61e4462681e5253e01541c28216a59b462c69852cb844a4ace93992b2a54f089493992a72567099468452a78dd20894376927325660b148c580cd0dc619e42f8867b039a02dc8e281a900c20b3495381c9255a4b2c1f28c9d193e12c439352cb859a1ba411286ed24e64acc162918b0dc619ec05b91c50352018437286e7255a0f941c8872715522ac423792c984ca355a959c22524e602dc37382ff255a099465292ab1a114ab61328d38a5570f941c88978a5534b3c1688cfca54f089405b806f19b61e4494f836103954a9606d868119614a8e37286e3096612dc69892a1a26e34ba94cd29905ba0b7c673529999ee0b6c69d525ba316313a139c2731aa9468e8d18d42a4af154468a52418bee11222cdc6ff0aa2166c2c4522180f633a461c803d030a025a905c5dd234547b637f839107d20f32421c62115a5198e06d868118ed11ae2a883518c42482a112c22518e6094c64442258d4e1a6c112835108d6210c1de83710cc5472e37286e3096a12e49545173853a0a5a331c0b704a63294129824504960d5c16d81a9019a018437186e700f645cc65892a12546078c1c88a4b07961ecc3da883910521ddc331822f239633128b9c357038645cc4c68a610b0229528c2c62119f945ae0e181c9196911ae235884386a2089406682531a7246646614833908620cc347446b86a2089405b86a70d360ef41b8846b10d645ac8b9c2531ac145ae03d835705b606a406080cd00c2070c889875d10521e1c125824519624a8c18481e3072233c614e827c98b320e43ad911290d7328c0e18c8c88d7495c1ab92ab05b61b9c678846b07863162235c46b0afe2a3a235c86b0afa02dc0d480610dd61b9434d86e90dc61a9453d8527226e327c259846d14da45ac05e922f0e8e003c41c8777045e11ac2e99111095d45ae37186e5226e02dc06080cd01b6034c64a8c3324fe1c6c2638681194d33c61de80b70afa072c9558cf10786056c0eb890299e31b9c5258c598b0229021a8c225016e033406286e50d4e1a6c37186e70d4a3244655919903860dc46738cf306a2294c2a88ced226e122467585270062144414d8cdf072228f41e38acc94a71b9437392ab077e0f1c56a4351844a32ac0e18cf3019a466467386a70d360dc405b8c91018a1b9437186e706a2337c14d8031091233b42a8898d8dca1b9c5298b2107922aa21a8c2251956070c67980cd2332339c05b8c910dca1a6c37186e70d4a0e4455b8aa90aa216146769185154d08961a8924104491d5e066865d8dc6447a112c757044a0d4432e81c919e645cc91091ed016e324406c81a9019a018437191130f021d740c2882918721d2493f80bd19be0b6488f8cf68eaf0d4494a865da48219721a8c75706a219723abc351039a02dc0e58225035203340308c9119ce03e4889898d0f021d6c61c8181030620e462c87b3130245ac66f82d70e670e441e54351839a02dc0e5822501b206a406680610eae3244673807b01f20d44672898d1872496c0c0818318b2260414e916b19be0b5c1c89295240e331c0a0803b03c233c413e87850f0620e442087330eb61dc4039812f0a62075294acce104ca33d28b5d27f056645aa92dc98d187202dc64881a9019a031403086e30dce0bdc1c88cdf053649fc0f3916b936e33824c6c0b7192201ec11280d90352033406280610dc61b9c0c281d105ee1dd41c8882919be1cfc14b829d006e025217bc0f900f645fc0b042258dce08941a683d905ee1d5e1ab898d23aa02dc64c80f9039a072c06c81a900c21b9492d80730e5e20fc3ab916aa4b703040628035006e00f462092791a59491e06680c50dc61b9c0ee81e324b547560e680b703961b948ea8d2d08a2116c6978d330a2e163a8eac0b7193203e403d81cd039603640d480c100c247540978757107e1ce494a84c10916129c9238c40a52b03040628183030a3184620805324f3129c05351d58dca28b24c6c6ed0dd6073405b81a30dce0d341ec8357193203e40e581a901820184372858f0a0a04bc3ab883f0e5e263493c8d330a2e34bc22891d4a523129c26052798182116c8eac4c1094e34b24c6c6ed0dd6073405b81a30302)) (q (ReplayFast.packedGroup 6 0x49cc8e28b3d035201842cd87571a7633f416c80bd019a032406286e50dc6122444483f71a59055e2cd8757086a02dc1129273238a0184372869b0dc61a940ad8157258a07340e081c3079631ec2938cfd1a76144416c8bad0c421c5a962c78103921d5c3c080b5086a089493986e50d361b8c3528527257a4afe16c8c751a0e14445d6866117614af63c083c1044a46f40c0859b167a02dc93991c50352018405e874710721d6c95e818518f231642888d251892481c12d8cd898f331e4618920704b631c295ec1a900c20f2c63792b98a2204ba3c0c1810b362cf43ab83c1016e089493991c50352018467e8d3b196a0b640c18185017a31846208745240e26044208cd1053a1c643c18780a56f02dc1129273238a09f414081e119ba336431092bea54f2cf43ab8225016e033406480c50dca1b8c943848911120fdc64d52538916121262dccad0306316a8becc75186231c44c08cf183c233c262cc061025d166e05b822524e6471459e81a900c21d5c66180bd0e9220a4400874710721d6c3a1883f0ede316494392a71a16340c8be8cad23f2166c1f9874510821f3c38c8743107e1eec59e83c1016e089493991c50182031403081810306481c62d8cc900a600ec92980a719fe122c2288473082a05640fd8014a54f1d5c62c9287016e089493991c5167a06a40308cc3017a1d14420878307224adc13e829d254d4ade3ab8225086a033406481dd0d461a6c2fa8238a54f0f0494fc0c1019a0c22945c6a50afa1a6c21a85270dca1b9c56a8acd0aa214446405287844a49cc05b928191a249e638d8ca688f3188423c52538182031493c459ba396166c68351cb816e08949398c93035201848e551f9844a49cc65680b7192606a403086ed0dd630ec0d181852306341c8e5cc7522260bdc8d1c3bf03a1460e37286ff0aa225128bec1a9038631d468385110dfe15442c54cc385ae4ae262ccb3d0eae02dc1129273238a06a406680c9018a018437286e308c6121424484952316122c62c8d0b19fe0b7c44480bc98b300c459e8757016e089493991c503520334064806105ae02f462c88891a8e326c37f83910afa10d434d86e70d4a149c95b8c7c91131d1c41c87c507da00c40308451111210ea62cc0b7044a49cc8e28b3d0352018416b80bd0e8e20e43e280cd0192330c0e1888918b1330e05b822524e6471459e81a900c20b5c05e8743107e1cbc661917d196d330e16b8b3d016e089493991c500c2330c63e8c3118da00f49014cc3816e089493991c5167a06a403082d7017a1d1c41c875b0e8620fc39780cd0192330c64d917d807a11440394cc3a2260d3411b4b3d8eae10d41129273016e06a403084b9096e336c6538d0b016a358c8c58d3b0386313c1c88cc51916061417b47578eae0f0253cc505120f03e4097443f8912340a1e5d16b1a6a070465f43c1844a02dc0d480cd00c21b8c1e58c950782343c0e4800918ee345c33c886b01f2174c68d8d1308ae12dc288812f226210fa1e0c22524e60f2c67c80b7192a033437686eb0dce0e441e091c91a3a21ac68d8d1308ae12dc2588d171a2a070c8c58cb1034630fc0c289068783089493983cb19f202dc64a8391019a1b9437186e70782344c89b8d1510d634744bdc6210df62b8a435c6e325891ece16b83910022004c0b3847105050f0605b822524e647141e58cf905ae06a403080bd0e8e20e43e280c50dca1b8c68d8457078210ec1f683f3250d0f0606686e30ba6175c1e04655806208da235c5110dfe2b321e5c0b7044a49cc8e281a9019a031403086e50dc619541e586790ba617c423582d114f2070c3d980bd0e8e20e43e2886b04ca358464491ef0a22355c22083ed091121ae1328d4e8f671ba41129273016e1bb437286e70f6632746a68d011a9e12cc1c88d49243e462c10a82a1058a34f422e897a8f671ba41129273016e1bb437384b7096221ac6838d611aaa0e4422b918b18920b143d94a798caa460a3d9c2a112f511ae1e58225019a1b8c33c85f10ba6195405b9273238a06a4030916b08d632b46618cb9197e0b3422b84b718de02f4288928088d719548b583cb044a033437186790be2174c05b9273238a06a403081c118f64aa469c8d2f1a6a115c28884b70e5610fa1e5c655016e089493991c500c21b94371800925520f2c8b58c991a7633f469a8c7b01f211ac38b43cb8f66089493980092552195405b91c50352018437186e722fa0f3c05e83cb0e8e3234656883907222adc55887c50c42468a1e7c4b516790f2e0e18655044a002493992a90f6645f405b91c50352018405e874910521ed41e786ff10d6341c1c883cb069a4a7c12b8cd8879f02dc1129273238a002495481a900c202f43a488290f6a1ecc1e7834d079a29e412b92bc94f302dc1128391253e29e28bec0b7044a49cc8e281a900c2331494481c31ac645f405e874910521ed41e5825722f11ece03080b7044a1954004927325520f9c3d951a3967a031403086e50dc61bfc32d8c59038632ec89b848919720fb41fb843b08a232da62cc0c500c21b943718d55226e12246a683ed07ee468a59ec6e50dc6472c25d84b9038609ca471d1371aa91ece93991c50dca1b8c8b58c991a7633f469a8c7b01f21c5c31085510f231c1c5ea471783524a8c05e874710721f1437286e31a621c5c89b834d1a5e) (q (ReplayFast.packedGroup 6 0x47140d480610dca1b8c05e874510821d943e7874d237a02d46218163002203e463f8c75226e3352621c0b7044a49cc8e281a900c202f43a288410f9e02ec1e086e50dc647e4621913718f2004407c8cd588f2320263cc6e30dca310c89b83c123f202dc1129273238a06a403080bd0e8e20e43ad874510821f3c05d8c7918de32ec23c812f0a0a335263cc6e30dca44dc0c080b7044a49cc8e281a900c202f43a388390eb61d1442087cf01760f040c28c7918b2141466a84791a463114903825b19ad335606483ed0889310e0c08157078232e469081851886481c12d8cd4a3f306041129273195a33ec8e7c1851876481c12d8cc88e9b1d2441488010e8a21043e787830eca47140d480c10dca1b8c3a6816502c600448e783911a5e34ec89b84791a61473e3a288410f9e492c23991cb891613023a6c1a90182031437286e303021d348bb91cb1a5e32d489b8183030a34c46308c410c42014c23b848b014d472e37286e30dce0e446318ad515a644dc8bfc6ff258545de6628d3b22ee0e4414e8167001e09f23a6c6e519fa32b46838d0b0dfe16240e78b208cab1d3405e40bb82ae0f0405b822524e647140d480cd0192031403086e50dc602ec0e081c30e2e28b42cd865d017a1d243a5882910061ed441587570caa44dc4c0839112f6355437f83cd07a20d34388823d0ba619a24bdc3910dc61b9c4bd4b3d990e154464049819ac615443c04655a4e6166c1c886e50dc635446a685510dfe35241e88489069a195205dc157044a06a406686e50dc62cf40e480bb145a26046328281226e21ac17bd24f07220bdc8becc8b096a320217bc06105ed0a060e48157016e089493991c50352018463f828101f245fa632d2731a0221ac6784a2d945a0b5c16c8d2f10d634ea516d27319fa34044358cc2930302ec59e81c902ae02dc1129273238a06a406680610dca1b8c05e874510821d943c18281226e21ac1e7898102c2003c07c8283239e322a4c0cb3d01760f3c3a388390eb607240d486e502be0e4496243cf8e8e20e43ad8743107e1dbc0e4822524e633f48e58cac850331fc6808d2f01f2498a05dca2d0eae02ec1e78cc481770894939815719e202ec0ac815b03020f0405b91c50352030406480610306061414084b5243e32046328c451a92481c4c08cd7053a00ec0f0827d0f0a20e438e875b002a31641f684658a0a1112140c185017605640ad86e30dce1e048bb8c4f08de119414e82bb158e0a0466e80490f0a45ee41c871c99e3492c25a8d0a945b2cf40e4822524e645ec5168c5199864b4a516cb3d039245ec0ad818102ae0f0405b822524e647140d480c1018a018437286e3017a1d143a3884110721d943c187cf0eb6464c6319137145a33148b58cbb0f66188423a82810916024c14e80ab186928b60ac815b03020f0405b822524e647140d486e5030606145168c511862481c8be4c63830232e40c1818518c6310c903898119e233528c9c0b7044a49cc8e281a900c202f43a388390eb61d0c41f876f02ae0f0467e924b1a1647e490392b4a2f706040ab83c1044a0334371867910d632e40c28c43240e4a6a59ec157078202dc1129273238a06a403086e70b3619740e58757016a0b6405e874710721d6c59e91b5190d2cf659e822524e6055c2cd80b703961d5c05a82d9078219748e281a90dca1b8c2a8917b226e32ec8c98c80a2f7055c05b822524e647140d48cb9232631fa59ec0b7044a49cc8e283c102ae19740d480610b36072c3ab80b505b202f43a288410f061b94371818102b645ec59e8d4ca2f7056c0c080b7044a49cc8e283c102ae19740d480610b36072c3ab80b505b202f43a388390f8a1d1442087830dca1b8c2a8917b226e32ec6408183030a3194622920713020a7495b517b8aa232e46a48c7d830a487a32ec0cd0dca1b8c32e92af1a9a4b1c4714b3d997e44dc0c181851aaa31a4624862113020a7414047818dca1b8c8bd47178dca1b8c6978d35226e1544698459ba49615446834157816e089493991c5035201843ab8b3d02ae329c64992a705b202f20abc59b0eae089493986e50dc61b9c95f81570f022b4c63e81c919fa34ec38b92bd8c4234c263ec6e5257e055c37186e70f022b4c56a8757086a02dc351869b039602d432d85f515a11e0695f81570b3606a4030878118fa072417b8c7a98fb4afc59e8757016e089493991c5035201840e580b518fa02f416c92d101f231d263ed2bf18f91e0695f8b3d0eae05643c081c925a24af295fc59b0eae10d411292730dca1a6c37186a5039a07040e183cb19fa34ec38b8c7b0a4e144469886210aa22eb20abc1570b362cf43ab80b7044a49cc8e281a900c24b2c96b80bd25aa10d4372869b0dc61a9429381cb257e02d296bc0b7044a49cc8e281a900c21d0c3a2883f10821cbc3b28163000603e4039845719114b2e2cd8b3d0eae02dc1129273238a06a4030815f259602f496892d583924b4e67e82d91a754b461129273016e06a406280610dca1b8c0e580b505b231d468385110aa23164681875d091220a41f683f70f8e10e42288cfea597166c0d486e50e8e20e43ad8c7d03924b1663d8a2d945a316263ec74710721d6c05b81a900c21b9c0e58c7d236b46d48894c7d967a089406680c9018a1b943718c870aa23204244888907ee31f238bc0b7044a) (ReplayFast.packedGroup 6 0x31168d38d1496c3154402486e50dc619d45658acf810e1224012828095971b8c33a868125923452112c6e30dce021414d802304492b1e68a8d030dda1ba437380ef01ca32ec32ecc45058a0bde15092aa85031b94371808705ee1212112c6ed0dd21b8c3738085052e0a6c06781e704490576001807282af055c0ae80cb05e60a0469a415d80921b9c0ae83dd1a69057637186e707220a046838023003e0a6a0abc15b02ba01ec03081570cba0b2c17382f305da1d3467e92a31a1e034c01b82a123fe025232ec0490dca1b8c33a865d010e121424484bd0fff0094067465d82ae154402486e7087f0f7469841578aa21b9437186e70722055c011801f004a032c14d843e8503012437686e90dc61b9c1c882811a0d111617983dc85ef12f4067415780921bb437486e30dce0e440ab859b0503021417682970536079c33a80cf0d02089607282c882af0e442a8815b02ba01ec02480610dca1b8c21a84b702ae03bc05d8d030cc6021c24280d3006e033c2458097059647fa0abc4b7086a154403d80610dca1b8c05d8d03195a198c043848501b200dc245920305960b448ef40bb8d461a6c3718085194202de17680b38bf619e2024c6e3019a02dc02480db01a602cc64a8c332316447c94340b38092034c06d8225019a1b9437186e7017607040e18157243e0bdc23580b3050234d46aa8d630722210a140c0b305ee01240698157243e02ec0e086e50dc61b9c2228ad315aa0a0437f92bc85030bdc37386e5088a2b541408acb0b062b3a140c1a9016e089493991c505ee02ec0e080b3019a012406d815708d60a043b388390eb6322c07c80610a0a04ba222c0bb03820334112804901b6055c23580b3072234ec069921f1a62188462082f701821b943718b610982129c696845d1a7102ce06682250092036c0ab846b05ee02ec0e181c124e603243728cfd1a02341c68586ff01662d8c22283f519fe117468440b3819a089402480db02ae11ac9398d0b0176070467e81c31a0e1bfc63a80f905ee02cc0d480610a0a162c92c87fe88d71b8c33a886b0d02344a17bc1570176070c06682250092036c06982f71302070438b921f08d6355437f8c4524e6166c1c880c10dce2b0c26084a71a7e11746ab446b82ae02ec0e180cd044a012406d80d305ee2604939859b03821c5c1c885510c4201240e180d31892030437186e7158213042538d4308ba358217bc6e305ee19d20abc0bb0386070402480d3044a49cc372869b0dc61b9c35284350a4e19740ab872518aa0e445698acb15aa318c31086ff158e11ac6434c639ac614446454c558d4a1a6c21a85270dca1b8c69a8c7b1a763104288918b257a2eb2392c6a50d3610d429386e519fa31d46838d0b0a221bfc5d841578cba1a9405d81c30d3610d429381c10092034c06d822524e6198c392874d072211ac563855102ae345a235d25b08d6310e8c58c4888d71b9c2354ac79ab2355437f928a82af0894939804901a602ec0e1866303821d341c8872501f2197405880b7238a03341f985511ac631243108157142633623a6cd35188215449664725967a462c61846639a0e30ec2a88c548cbb1a9405d81c30d3610d429381c10092036c1129273019a1b9437186e70cea198c32e868124ee345c38fc5111595197602480db0dc6033433a80bb0386034c17bc681187e345c8c592568177012406980d9044a49cc37286e3195a30d48c58cbb0176331431082f7077a0f2c2a883c180e22d8217bc04901b2034c61a918b197608949398cad0176331431086e50dc61b9c65a82f707220fc45698cb708d2129c56342f7809203640698c35231632ec1129273195a02ec662862101b632c405880b7238a032437686eb0d4e1a6c65a839118de03e40ab925d195206840f282bb00aa2cc438f836a82af018401d81e10e4a0a0a05dc04901b2033437192a50ce9012611280b7019a1b9437181570092327489b886b250d01260ab83c1016e089493991c50352033403080bb009207040e18a2d0cba02f43a28749108220a43b287830f9e200417b886b0dc61b9417b91370e9a0a0465980f902ce0e4469a875786a234c2140cc8b050234ea3a6c6e519fa341c68585898dfe16241e7c71316410bde63f8d011a5e0a0607c839102cd012605d8157016e089493991c50352033403086e50dc61d340e48a2d0eae01241409137079e310c3b288410e8a0bdc05e4c4382c6059407c839118f50f3e066822502ae072451680b724e647140d4806119e20f3c05e40498eae1d340e480bb02ae02dc1129273238a06a403086e50dc61b9c0c08c4318c631f489b917d249e03e41c88ad515a6059c32f8767198a1e0441c818508ce1c743ad8c4f22262b14024917898fb32e463e8cda98c706046218757019a08940ab874d039228b405d83c1016e49cc8e281a90182018437286e3017a1d0c3a2883f10821cbc3b287830f9e45dc6319137196603e40b38391196a34c48ea847919ab001c0394cb398f6320463cc7b308f1318e697839118c5310e3ab80cd044a055c3a681c9145a49cc67891928e9b02ec0ab80b7044a49cc8e281a9019a018437387570e9a28b405a82d918ea32cc62181630ece20e43ad91b498870894939874d0eae03340ab8a2d016a0b6465683c1237a33ec0c091ce8e9b1d5c11283c102ae197405d80b724e6))))) (q (q (q (ReplayFast.packedGroup 6 0x177456f422d85c249fa0acc1570076358c6aa84b500f6055402480610dce056469a822d1a0e0b641f38cf305de0f841a691d323c22cf21f3c03b07a3057c17ec049234908b602486e7237105660ab803b1ac60564939897b1a0d05660ab803b1ac612d403d81b500c20b7c05e874510821e0c67981591a0e18841c881e30505056601d8cf302ae358c25a807b036a018416f80bd02b2057e1258d1682b302143a288410e321d0c41f8739007601ec03086e30dce0b8493f82970536312414e81dd006e0f9c04a846902b2005201dc1570092057c01d822d05fa0f44069874d05de105400443d18076055c0af822d05fa0b7416c8087255e06dc03d80610dca1b8c05e8743107e1ce41e880091a1e1ffc3a643d182be08b41e6c04905c6105217ec1b700f60e4421f82e316c2021c37286e3087e12241fb83ed00620b8c16b826f226e4abc03086ed0dd21b9c05e88890e8e1d243a586ff107220a440187c50f6a20ac1e883cd23160b144c18acf0cd22aec17e8d12959f0d3403585d304752aee030866908760bf42288d10887f01ac0438049087e0344067443f85ae09bc37186e5226e4abc02480610dda1ba437380bd0e9220a43da843f11121bfc1e6918b042a2b3c1628ae513060bf46888ac308a2344a444d2af05ae018405e8743107e1ce468e80870dca1b8c92d87ff8542494c1f3422d8076057c0ab87ff045a2224069874d05ca2d82444c15702be00ec3ff822d05ba021c37286e309120fdc1f682cb226e4abc0db807b00c202f43a388390f8a22241728d2119e21774670918704c23392444c15705ba018438b8ce7241634b2116c0870dca1b8c24483f707da0b2c34d91370d4617fc95781b700f601843738391045a02f4069921f24b61bfc57085dd242108b6165869b0d4617fc0db86e70e9220a43da822d0dfe0f44570822910f333ac2eb8cf4845b1d2441487b50e8e20e43e2869b0d4617fc957806119ee35446a3822d08a2161421c47ff82be01243ff841516c11ffe01d81570ffe0b7416c86e30dca057c89b8087255e06dc03d804900c202f43a18747107e20e439c88791a42462c10a84850912122c01283ed019e336407785dd244232aa43cc43f02bd105604386e50dc610523ffc1570d361b8c372815f226e1a8c2ff803b00921b9c1c887ff0dfe2b845718651159e2b923ffc889087f1b8c37280870092105607887ff091108b63738ae104520f4201dc0490dce00ec1169273234233f2116c03b045a105417582e119ce092c6874415845a057c04386e50dc61b9c21f42dd816a34ea116c03b0dc61b940af913702ae4abc0db807b00c2342c66f8cfd05ba105455d91f70459105601d8cfd05ca32e2116c75b00921b9c1f0834d239a31d201dc15f010e055c95781b700f6018437686e50dd21b8c01d82cb090a12242458031003a0fb41fb822d24e60b8c2cd8cff19f200f422880db0cc602f40448743058a20fc39c87bb0132105461b85b9043508b60af80870dca1b8c01d848900620b2c373822d05c20a6443c8b61a31633a243cc29d02ae1a6c37186e502be44dc95781b70dce1a9444486ff231621e456d857f0a4e2b3243cc07b00c202f43a1883f0e721b8c04386e5090a122c0ad809b249230e461f85dd10f1222667b824b1a3908b60ab8d0b045a034c331403b82be021c0ab92af036e01ec03086e50dc62aec01d806b24e6166c66180bd042a33fc44484889577021c02486e30dce034406986630536008c067403b82ae0ef494c86e30dca057c04392af036e01ec03086e7017a1d0c41f8739007608b421fc29b006212221f3c037013108b637f8157255e01ec0db83bd2532018405e8743107e1ce434d86e30dca057c89b86a30bfe021c373859b19be1774570815b0cc600dc92980968077021c03d86e50dc61b9c685829705360a7401881e7090e3374245849b00760264627415f8aa210fc0af8d3105de0b9463e415f8aa2057c681843f0596055c6ac92af036e01ec03083910dfe08b41718d1501b602f43a488290f6a0f9c1e6422d82ae15446ac86ff02be340c1c88ced16c20ef4353869b0dce0dc4525415f887e0b2c06381570aa2356495781b700f601841758ca105c234c46768d150dfe036c05e874910521ed40af8b6107a1057e0ab92af00f606dc21f82cb00c215441708d1501b602f43a288410e32031c6508ced1ab20bac69886ff0196057c43c85d3242a444469f803d0892111c28283ed002a08b49178b3c90f302f43a58803105619fc334443f82ae15446ac92af036e01ec02480611576340c16c88791a622b1c05e874910521ed421f4ac781b2036c6228cba90f3340c37383910dfe21ec43c80cf01e22b1a55dc551157510fe02486e7087e0b640db86e707221bfc8f6887b10f20f3465d80cf01da0f9c68a4abb8dc61b9c0428aba96c30d5c59e4abb99420a6c67681e7048a335a140c0870dca1b8c2448025050219d20abc15715760b9c1788d17049633ca55dc1570dc619d43408d1704ca35820abcb61018e15440ab86e50dc632a489b8485092a2aec6a28d3d08ba353a6a2c45708a23512690cceb0496344a678c061096e47dc66c4ce981b6034c61f4cd980c21f1421d845119d2092c6884cb999f232de1258cde99530bc41738c7d9a2a31561258cec959f1b943718ace95771b9c56185811575) (ReplayFast.packedGroup 6 0x1ec0308d0f036a057468e82df017a1d143a387490e96210441c882910061d943c187cf0eb6200441588b51a262374516927318f233e2516c06d1a1e347416f81b5007601246708a2d1a2e0f448c986ff19f2141411280c3179f131c33d86690ba6112245ac3511a1e06d403d806102ba347416f80bd0e8a21043e7803b00921b9445a927319f20f448bf48b582be22d20aec3511a1e06d45e7927305e211ac67c815d08ae346a5e7c3511a1e06d401d807b0092018437286e71112338405e874710721d6c2348a2d24ee474c68b4bb187220d5c51f48dd8dca1b8c46e4bad84c2092c8c38ce4945b012437285970a0a32a2471c04908d122d621a869b0d4617fc3728d0f19c2347468b86ff0bba2f420aec07b00c20d4496780bd0e8a21043b28743107e1cbc137803b24ee0572457cd170a2231da1e8cd0f0b1234721a8c03b00921b9437182f506a201ac17183d1145a319423588e305ba03c406788b50cbe22ba471c03b0092238a516c2e3086a10540ac8cda87a30f446a391a723c61e021e8c35105c6012437383dd07a20d44171927300d60bd401d807b009201842358a2d017a1d1c41c875b15763534471866095770b74078841522f2033a471c6e50dce2f3a330c6e51a1633f437f80f1116a033a2c4c6e50dce0e4437f8ad487a30d44171927300760124373858907c20d340ac80b511c6198466983d08cc310d434d86a50afa149c33048e386a201241719273007601ec0308c75082a0b6464080bd115a473c3a2466180f61b9437180f90a222eb45d88661245d16261a882e324e600ec03d804900c2056462880bd0e8a21043e78abb0b12238a8bfc5930799162603d806106a249cc171815918a202f4035803b00921b943738bcf0b112aee67e82dd082a22b469845898e9220a4400803b0dca162455d5179916634c26a6c2e324e601ac01d80490dca1b9c4218597120e2f3e1c8886f1885241e2828061120e31d2421c6e50dc61b9c6a68d071ac644dc1c888431aa9238e3a288410f9e0d44939815f079b00ec03d8d631a0e0f346aa88ad87e611e21e8c3d11a0d1e060da81b71a690d4602486e7134200ec02486e50dc61e04078835102b2493c45692a086a31e0403d804900c21b941a88d351aae06ac0ac85972532141405e8747107231ec3ad917886a31e04078803b00921b94371815905ba22b4697806d226e34c445980cf05c20d42459c6e50dc602148c288ae915b0b7467386e50d461a6c37186e7086a17742ff88ab115a2f345688bd1019e194c1708bcf19fa0c1413b89b28f0300ec02486e50f02164c37286e302b24abc6b184b9096a238c8de478182be00ec02486e50dce05643c08cf319ee1bfc0788ad5116622d4067839125051e060da807b00c2056494c80bd0e9220a4400803b0dca1b8c37391b5086a44dc3c091d707222b4c8bf8ad4a3af01b402491d723c3341c07891cca3af01b40da815900761a8c34d91930a0a49023d9c18523051e060da807b00c202f43a288410f9e1e0c3b2803b0dca1b9c55d878101e20e440f187b308e621bc0b2827d0916024c0c0829d0156313a8dac03b00921b94351869b0dc61b9c2ff91bd23ae17744558bcd15a22f441c886ff0ca6341c8da8bcea3bf1bfc8c98bd1086e2d8a8ebc03b0dca1b9c6b18abb23ab0e448e9c6fd15a947463e191cf90821f3a8e6c08505c2033a242c087090905760ae8166a37b1b94351869b0dc61b9c6a68d510bfe1bfc5e88ad517aa22cc328839117ae34048dac2e10dc61b9c0428297234b0c1c067435186a233f28c9c6ff0b15463666f822d187145f6620822d19f945e607c8c58a2ef0bcc024918ca23f02f48eb812e9ac302f43a18747107e20e439787c500e6001c21c4d578dca353a059c4350165353e8858cb481671a8c34d86e30165351e0aa87229a8b03c469d4d438dca1b8c8c44d3f86ae34f63108a469a7701ac93a4d218dca442c6584d118dca442c656822d186933fe685822d189d3356351869b0dc63352678c2f1050121ae178886a99b30f945584cd78496094c68d4157836a01ec0ab4cd585ce02ca488c0870dca1b8c24483f70092118c0aa86ed0dd6492c67f84b908a2342c8c58281221630ec0d182e7195a061467c83e51221334e372859294f3012403086e518e629e42cb4ca980c24a5c0998c76988b0b8414d8023188703c40674b61888214142cb403b82be00ea567c505245d2aee6858085194233dc1228cd2817710d425880ba91130b4416d8ce088d30bb4112415f8dca01242c940bb8176340a0acc6e305ce447a0abc0f906ae48ba01dc6e50dc6055c01d8159226e35340af8469079a34d48e883d19ac60b6425c807b0092018437380bd0e8e20e43ad83d119e60bbc1f0834d2226321a1e6c46900f606d41e6446981a6310a1e6cd6305b21b8c37291371a9a12e40438061017a1d0c41f8739079a345c8c587ff18910f3637186e5226e22246b18d4d09720b6403080bd0e8620fc397874710721f141e68d631a9a12e40308cf30bba335421d415f807605646838087194233cc234815e91131b8c37291371a9a114410a8d4288d30124170841482b3055c01d8d631aaa056406c80db01a632fc68b8c49234e34d41168d070c420e44234474d8bae2b7a234c6e30dce01c4560443f99e6358c351869b0dc61b9c6a685ff07cf)) (q (ReplayFast.packedGroup 6 0x31d40dc884288d701846458d0b19ee35440dc835703c61f3c223c75d10521de411785d3088d09ce17086e50dce020c024817f01e6004c4688061007611ac421924b04e633b464081e30dfe0d5c525812d04ee1d744bb8829060a1de454e8651045d210e37286e7010601240bf80f300262344030807f096a188466f8c7506ae04b43ae88290e9202f406c80d3195a464461d446b80761b943738083009205fc07980611a16358c3e7807d255e1d74414874908d602f21e8c6e50092164c34d81590d4610d42ff92990026012403086e50dc600ec1e88463010e122401783ed07ee458464d8ca71946483c22884b90dfe10ec46587c510721d1c05e80d3231630ca1e8c69b02b21a8c21a85ff2532004c46880490d4e1a9466d88ab05020dc429382e107a201f44568621242a355464086ff108522b637286e7010601240bf80f30076322c6318cf706ae48bc235c0d901a611aa455c69b0d4610d42ff80130092329c6488ca30e3603c437f85dd010a0b8446480ce85031bb437586e50dce0a0238dc0132501105600988d10092329c20a871a908714445df43d18d361a8c21a85ff1a0e119c1e847ff802623446538c910e3649b41228c8e8f9f0184645866119ed1d5e0dc8c8b190219f63108c748cc30d5c096446b998a464462744679a16177466f43d19a16337c63a86ff06ae2a5a1e0c2db19bd0a06041919b02fe008407d80cf01c603b40d3415f8f821cba0aec01300921b9437186e7193233f404191eb02fd00ee0dc81bd190d004e02486e50dc600ec00980d901b605740af8ce91962462c5638281016a26cc67c862107810a06179919882bf0bf40aec01301b6036401d815d0502057c69083d11a2d057e01d815d02be012423382e300d62aea0afc15f0501119e140803b0026034c0ae80d90dca1b8c33e8d5718820b7469a918b0ead0d4667382dd0dca1a8c34d86e30bfe34bc2ee8bcc8503004c06d815d01b20a046908d0f1a3a0d4468b4281809200ec00980d302ba0364688917d050201ac93982e30cc2341a140c01301a6463406c8d1102ba33fc024803b050246f403691e106a31bfc009803b0dca01c45b142818dca1a8c34d84350bba17fc4558bd10dfe47820aec01301b601240ac815d1a1e057e1c8801300761b943738071157102ee8d987c280270d4400980bb02be02d40048221049648d20afd1770177004c1a8803b0dca1b8c37380bb05024abc110815f07222b4c56a865f1ac6442c66283e51551057e0098281255e057c69a42818176004c024846b00d621ac178828108ce34bc2588d3088cf1b8c33a8049050200ec37286e707222b2c569886f08ce033c25e8ac488d711ac33e88e28e4b0a844be446b80260d44024872505e211ac14084b11a291c961a88d0f0cfb00ec23cc6a70d3611a61b888b48177004c1a880bb255e088411284b9096a057c13943cd87ca2632139c6e50dc609ca112cd0b010a32848cb4221a392347205dc01306a201242348cfd0176492c259815f1a0d02ee25b80bb1222341a0aec46919f1004e1a8815d002608840048bac844345dc009c15d06a200ec03d80610dca1b8c3c0822124e64aa405e874510821d943c187cf044a19f41e6872505ba34bc89b8d311166188423c84770022004c245816304fe060414e82a1188203940554725a5521e0403d86e50dce0e44437816702ca003c07b80f9030209f414e82a1053e487c6598724879b19f4112878100f601840ae8351044249cc95480bd0e8a21043e78743107e1ce401d86e50dc60f3416e88ad1a62021c8c587ff18810f3633e82250f0201ec030815d06a2088493992a9017a1d1c41c87c50e8a21043e787830eca00ec02486e50dc61b9c1c88ad315aa21bc0b381650022003c07b818104fa0a74150829f0e4a162432d8b6107991c966358c4f19ba01645e9467d844a1e0403d806102ba0d441109273255202f43a388390eb600ec02486e50dd2342c67e8725120e165c42186ff0d0a342433e8bd68e4b08849398cfd044a1e040ae8351255200ec0248725116b294c4c64725a4e601ec372834d0e4a31d42cb80f9159d08963c0807b00c205741a8822124e64aa405e874510821e0c3b292b3255a0bc4035803b00f6012437286e7072221bc0b3800f04fa0a8406780e5136908863c0815d00f601841109299017a1d1442087650f0628b411288e300764a643c0807b0dca1b8c373839115a6059c007827d0542487c125923919ed08960ae88e3145a1e0403d806104424a6405e874b100620ac3a4882910021d1c41c875b06a200ec02488b519ee33ac66f8a7900da33cc11291930dfe030c2828bce97a703940524a2d82ba238c01d82210d361a8c21a85ff0f0201ec0309299017a1d2441488010dca22d467b815f23be33ca45ac24b02b908863c0815d06a222d4967822091c7092c67348b582ba0d444718cb68f0306d40d58d570f01088601d807b00c21b9437380bd0e8a21043b287830496339c1c8886f02ce0594007818104fa0a74150829f18724824663415d86a200ec02486e50dc6057445a8d1d0012338411088dd136633e43108bd5049e34344b38bd293670bac11242218012338468e86ed0dca1a8c34d86e90dc61b9c21a85dd0bfe2f345688245044209bc31082771a2a26cc8c582c4844333e41758220916b45dc0aec3510076) (ReplayFast.packedGroup 6 0x111a235c0e9087f008c21f408b8dce022c3718085188910fe00d807486071a6c35185ff0dca0c0c67b8ceb19e633d42a885d714fd0c0e352869b0a4e1b941818a7f14ea48946318d50860715446b19225060505768bd873c816747fc04c408b81161e043ff8c988117471400486ed0d4e1a6c37486e306e20564140843f02ba01b40458c1d1a62339c16e8c7b01d2188405983531a3e050c03a804d009e012c8fd884d058e334462082a311c102ce0048c1d00da1b9437186e7148e2a040ad846b1201022e353869b06e202cc37286e30dce0e440458ced1902356403281e301f20d5c5258a470dfe196c6aa822f0b2e1dec282846590061d7c09a408b8d4e1a6c1b880b30722111c074808b08ca0d5c4bd8c8a891322d4238c551167a0d5c679408b87221b9437186e710ba217c51f8a4708de154433e862108e203e467b8d6303c6165c2828157026a1d743ad882910721c843c38767002a09f40b0803501160a740c080a5189d057621f815905021a6c00486a30dc61b9c2ff815d183a34c46738d2f05ba01a407485dd0c420d4456f815b12a611ae8fd807482bb1a6c0ac86a30bfe10fc14086a706e21b9c1c8815d19da32046ac921506ae29120aec43f02b20a04669815c88cf23d41e3890487cf1b8c373835718fe322c33e83e688cb25ec67b444780121b8c3738c15181634fc615443f82b20a04353869b06e202cc00486e5182e33f46818cdf18ea342c03480e906ae12d41e08435082a165c2828157221632b406a919d187510563728d070b360f4637f8a828783342c351869b1a0217fc23383038df62a5a17ec6a70d360dc400486e50dce30546058c1d07d62ec20aec3910dc61b9c0ae862115c61bfc21f415d8d361a8c2ff8d511ac615440ae4281a4f20c0a0aec6e50dce0e442c48ad119ee176c6b340b58aa2002437286e723aa3072059c0b305ae0b5467340b3878233f2024cced069e348a01dc27d001e078c0b38ced0aa233ca009c8290ea9002601d8049002602cc0ae8cf1001102ce009808700921b9437186e701660a02009c03b00921b9c8d0801311a2057401d82fd05d60bcc32c80b51972188462a42fd8dce01241ee803a85030a040aec2fd0077004c02486e50dc61b9c01d8c99010605fc0179261002600ec63d8c990dca1b9c041804902fe03cc010802d02ba1de4468807f082a339c9398cfd04e6188416e82f1044a036c0dd81ad1a9e34d206dc06101b602f2112c4b110d634ba06dc0610e8e20e43ad91b080770574024803b044a49cc1398cf10f9e1b8c3729137010e004c02486e7088e1b8c372808700921b9c0598013009201843728c9518da471465380db097202f43a388390f8a350c1f683f71936114421c85050a22165c651422582ba00ec37186e5010e01243738281016705fc01784888077004c46880b3007649cc3ab80b3007649cc38d86e50dce020c024817f01f603cc017815d0ef2330c1e8806100de08946a48c811a0601f423280bd255e11ac6aa446580d601843a388390eb61192112c0b3007649cc38d86e50dce020c024817f01f603cc017815d0ef2004c468865919860f44030806f00fe089405e8cdb096612d46b1846b8b2e442c28b814c844b004c46892730cfa01ac030874710721d6c11286211a021196232812e844b09946b3403b80921b9401d815d07a2089462a88dc844b02cc94c815d07a20a04235826f0cc2088425a82248cc3488c14e807f0dca1b9c041804902fe03cc8cd81810ef2018405e87430e8e20fc41c87390eb6198412592c1012a30e415989b68cc3018463b866119c111ae37286e7010601240bf80f3005e0084421846a8fff06e463643d18166057400988d107a249cc38d87790eae1b940248cc30b261ffa452c3e503a11ffe38d86e50dce020c024817f01e610d466d801311a201843ff807f017a1d1c41c875b0cfa22943108c63025d229603092b91a0d19f633e8c8a8fff01846818c811aaa01f4288911e8cb3345467c86211a390f463e786e50092164c059929902ba0a0404187790dca1b9c024817f01e610d466d80610ffe02f43a388390eb61964059815d25320a0437286e7010601240bf80f30ef210d466d824b07a11ffe352869b086a149c35185ff00fe35646408d55242a144445243d19a2a4a5c63b88af00fe48ba059c01300921b9437380b30ffe01ac178886b193a020c8cd817f019e03ec1e847ff82ba4a5420ac15d19ad0f4637686eb082902ce02486ed0dd61b9437383d10106466c0bf802101f602cc17880cf082b03bc07281a681670f443e7815d0ef202cc176841518f91f3e02486e50077164c01d47798092036406d91d919d110561f984b100fe222437286e7010601240bf80f300c202f43a28747108220e438c875b1972105432ccc73245604ba20ac6e50dce020c024817f01f603cc03081e3002a00e41258c5e87a3057400989b88503004c9354273a59e4aa467c415d8026234402486e50dc61b9c0ac827319320b74041817f005e1964139815d05c233f2139c159009209cc93982e305021052139c01300921b9437186e707a209cc0439137088f122464e802f02fd09ce1e881592532004c468804900c21b94353869b0dce1ffc041817f05020dc4010802f01e60b8413985970a0a11ac3bc862119da352464081e306ae111c09847799a06))) (q (q (ReplayFast.packedGroup 6 0x1dbc0e84157811600ec0ab8cd302b909c61ab82218df629820aec03b02ba46dc00486e5185630441f58c2507ca1bfc590415d8dda1bac0d182710dda1bac0d18221198a32fc2a8918302ba04f4426427187ca09c40e58c49030a1bec49142718dca358c6278551030a245a110c009185630441a88c2482af22240048c1919c232c411080690396345c92686e5187e03542cb850502ad08be04286ed0dd21b8c3738271052d037e3828922816b002437186e71856305c60886210722336201dc08b0dc600ec04282ed0dce0a6c0f38023003602d406080df00ea08ba06fc0230036002469440b58dd21bb4371808505da1b9c14b829b03ce0b2401180df016a08be00492431829037e0048c19016b037c067403b836a022c353869b0dc600ec06686790ba608bc6768d03016a070c1b88c810606355205ac009184603040648cbb233a02d2117c03b0d4e1a6c37386a5045e070c1b8827d05060e4417e81450db6148445a855108e2357452490f914790a0e06080c90012467460b427d811611941e08488845f00ec06080c901161a9c34d8371045e10d41c8919d00121b9c60a8c191822302c1f28357146d08be376808b0d4e1a6c01d86e3019a19e41b888b50ba622240da807b0dd61ba437382c5034610d41c883d1045e32ac17b8c38845f01940f1827d045e09341ab8c8884fb078c032877b0eee200c41c874b0f0a0a0c13e846f0542268c05e43d18d4e1a6c1b886e719c232c494b83d1187d10d667c8cdf049a342220ac6ed0dd20b140048c17082a30620e5c55108f100ee04580090d4e1a6c373803b1846345468183910396050c1b48d2300920f2e1f18a36839700246118069032732ec92680b59a06345437686e90dce197201dc08b0dca0f2c885846909120f0405a81cb09120e4407786e5221622240da8551007621043d8819307c6050c69241938dca442c0da8434807701ec3b28783032600ea05ac6e52216002405a8c2487830e440458889036a01ec37686e50dd21b8c37382c50cc20f0415080d712fa213c4bf855108de33cc05e81e31995198600486e50dce0fac3928c0489131b94885846b8012306413f8d1688d31b9488584659a0e15440ae8447801248621e5c08b0dca1b9c1e58cdf19c232ac1c883e5155215442c98cf287971b942c983ca882b00243738c1105ee30120abc15718ed0f363a480bc879701940458889036a01ec37186e707960f341c8841508f2154465f83e501ba2ac423780bd0e9220a43da843588e21cca20ac6a70d36345c2a88468879b0224353869b19f232b4331837107990f2e37686eb0dd21b9c16281a307960e4420a84350aa232fc17b8c48886b1b943738aa912fa0f941508c34882b1b943738cb1187e345c0c2855112150f2e3728cf9187632b4683818507ca154448b4193853a47f40c9818118d203dc0b043c1989209fe2a881cb82860576353869b06d222d2045c6e30dce022c06280cd02ba0564140829b003600248878c0c82bb022c06680c500121b8c37383c1183a057420a8cfc82bb0f040ac924f05ba4a640458ce7248e34c40048c1d02ba10d40d480c101921a9c34d862106e2072c8b5919d00ca002460e807b1882035405e874510821e0c03a827f009e0a8c66841cb98f6002460e86e50dc6072c38b8a8106a6050c68f43c18116033406280090d4e1a6c37186e702b20f046118ced06e232041ab83cb1a061056235829a87973564351869b0dc61b9c1c88a4b148e196c2fb8a448783056494c808b019a031437686eb0d4e1a6c37186e706e20f040e183cb24da08b414d81a308d601ec00486e50dc630546058c2b1822304c602806506ae12d4020818501aa2404901846d11f50f2e04583c103861a9c34d837102b203040648447233a0f2a1f3c06525250f2e353869b06e21bb437586e30dce068c1e5839107ce188494643e78dce33dc6628c4f19160d5c1e8c18511e90f2e6858cdf187631d46568357030a1bec48143c18d4e1a6c1b8815902ba10d404580cd018a1b8c37383c1053611ac00486e5182a302c61583eb184a0d5c1e843c187960e4424483c08797342c66f8c7506ae10521e0c6e50dc61b9c5238a3f0c4226021a8c7b318090c0e1ab80f905b6019437286e70722078c51f8a4b045e1614232877a82bb01ec04581a923e2335466d929902ba34c467382dd1a5e491c1f985dd18f603e4181862119fa45f49368cd10082005438c88410e8a1f0c05e91ef01aa0f2a181cc7b0d4e1a6c1b88ce719aa0b7469785dd0012307435185ff0dda1bac37186e706a22b7c54a855102b60d4c69a89531a3e070c09e81a082bb1a6c66a86a30bfe1a9c373815d19da356490a866082bb022c66a869b0d4617fc8f8807b019a031437686eb0d4e1b8c37383710606070c38d83c104de49b411682970536068c14e81dd07ce1d346758c731956463466383f301f2061402080d5002a057404a474d86ae31c41238c8887cf0f9c43c922507cf1b943738a4514fe056c47f43c18d361a8c2ff86e30dce0f041f38ceb19be33d41c886210e991c6e34d86a30bfe1bb437586e50dce33dc6458d5106ae359c2ed8a4514fe4a240ad822d034623fa181c6a70d360dc466a8489060519861b88c8106ae291454b83c314b10f9e1ab83e7072231d21e0c6e30dce0f042cdc3911a79111e0048c170722) (ReplayFast.packedGroup 6 0x6040e887730eea20e4414875b0e9204bc05e85050966165c612417b8012305c60c86ed0dd2262c07d8c05058a458415081c713321bf4612408b809600ec004808b02f631ec60e8d3119ce32d468781ad016a04f403f80dd059e318407a81491a6609c48cd81c71a6a4a8c13ec50b223d09c63758009183a01a43768225a2c6069a0bdc03b001205ec61180b5221d05ee01d86a70d360dc402588b5111205543d2808b00fe11bc0bd8149044a06e413e80c101a209c405e427d8076012c353869b06e205ec05a911884e3022c04186e50dce466c0bf818101e606e43a18747107e20e43b7875b025a0d5c6708cab245a2292112cc6f18ee06bc06e83e5017a1d0c41f876f03aa074464285990302321c0e3919a82f722d40aa87a508de01fc444808b0106002437286e7182a306490e8c0b18220d5c0dc83e5017a1d0c3a3883f10721dbc3ad8157181203ec91b817c82af03d4096404b809601ac01d80830dca1b9c0ab81bf02fe00b450c926882af012c035803b0012055c1128c1c82af012c035803b02aa05ec3d29269003600b48b080c100ea012c939815682f7012c035803b02f6089607480b500e905ee1a6804b05c649cc035803b0012308c6088c0b182e01fc0d7806305ae056461584b50c4203c40e58c250dfe05ec187829d0cf6199c413882d10721edc3ad878b11e1072e04181c71885012e01d80830dca1b9c02581bf02fe00b40e582218dc61b9c92841cb8076012c353869b06e21b943738083037e05fc00c802101da05543d2807502af002461180e7982e18840ac8c2a809700ec0258d310012307465a8ce718f61a9c34d837101061bb437586930dca1b8c37386a501ce08b4170829b005a45840be81c7034e34d409e813f1a3e34cc36f852106a643dc2cc8a8c81cf0554353869b06e21e9467e862102b20b72025c03b0d4e1a6c1b8804b223a02d602680830dda1bac37286e72451022e031806518e5012e0aa87a50106002437286e30dce30546118c111816019416d807f035e0d5c0ac8c2b096a188460b922324da08b4170829b053a304c602802d01aa0104059916108da071c54186ff184900ee01d92730096327c14082f110d6327425880b501ce325403586a70d36022c64b836b046e079412a8c8e81cf49cc8e28c99191a06bc4358c9d00ce324c16b8c9501ba02f43a388390eb60bc403586a70d36055c0f280e706d608da0abcc95191e096465240e790d6327403382f10012303403581e5046e04f41a691da816b012c01d927302b20a02025c1cb0076012c05a8d0f02ae347c1108009183a039c03591e48443095466841578396055c02540b58012307405a806b01ce1bb437492730442467416341cb844a0e440e5804b04e2050c353869b0dce0dac45a91e3167a09f468a8d23253a0f2a13ec5512436345a138c2250722012c01d927304fa00243728c2b221609c213ec00910d63084372869b0dce1a948f18c0b07d63094293871e844b012c004803b24e6305c0e58cf90dda1a4c353869b088e33ec1f18c7506d6051409b92bb0dbe0d1452f838113990886076926e816b050c03586a70d360dac598404b807649cc8e2806b00121bb437486e3044202d460e8d311a1e33f411282dd0c4203ac03a804d009e012c8fd82c1186e213447042259a1e32d406e81ab0012307493982730dc60bc443582251a5e019c1f980bd0e8e20e43e286790ba634e421d844f22ce34b20c9cbc90e0e2c6a05ac221007649cc0358009016a064c61140b58076088405a927300d603ac13e8391221a1bac37286e90dc61b9c026804b23f6014442684af12162434236890884fb33e4684825923ca332205ad27300121b9437186e7182e30646088415072202d41f2886b15622aa4610846d154630a42538aa1089e307a110c03b00d600240e582211839072e01d806b0012072c1108c228397056401d806b0396088607486eb0dd201d40258051095e13020e5d273001230ac4bd8c16811700240a18c0c807700ec648808b192a002460680eb048227b20abc0090286307201dc03b0116343c6738009183a03ac0ab415d85da19e20abc009183a01a41208075009e334201dc6e502ae442c01d404995662d141e48a5c8077055c01d808b00121a9c34d815d184634546ac8d550dfe050c1b48d2300920f8c530415d82ae00ec04580090d4e1a6c0ae846b03963094679814306d234941f1834f044109c60048c1707d61624612415d801230ac13f8d6282af00ec0458889036a01ec353869b0dc61b9c0ab80c5019a05746768d151ab232ec03283e501ba0dc4640925f06ae28dc53083910cbe194c68191730e4d05760ab80cd018a022c01d86e30dce057414b822f056609c4655923f196109c614e86a70d360dc445a8889036a01ec13883e501ba497c237827d050631cc031867f0e4d0a0e92f80650e4e194c1208a6106ae31c213eccf704823372138c6a70d360dc46708d1d252e0fa4110415d8d4e1a6c1b888890dc61b9c0ae8271195632b46628c6f06ae166a138c8b5036a01ec1f280dd24be11bc33e8063017a1d2441487b504fa18841388cde84fb06d467b8d0b06ae1cca0aec6e30dce196493b928c82af022c01d888902ae33b468a8cbb00ca0f9406e815d19a635520aeccbb1ab206d403d86e50dce4abc37f80bd16422adc3a1815b107e)) (q (ReplayFast.packedGroup 6 0x1dee17980ce8ef3169c27f47778e421cf23bac5ad0bf51dbe31c84fe8edb03ac2604393862e0e4a0e8c71303a11d96097912f0ba11d8e1fa842a8ebf00c4216475d8d621bda3a7d1c30e9d1d6e89e82168eaf0fd40734755869a48ba3a9c5750ded0b0e3178792857f0b0c37982be8e9b0bcc1ef46fb8df618c23a5c0e50149065e1fa842e832b06540cb86f687f70fec1fc86ae8e931e7c3c9436f81de13021b3c3670d420dba06dc06b01b502ce03c80b28a3f147c29047478242445a3a2c07d1a551d0e25991ee8e7701e490b47338dce44ea0abc1ad02ad1ca60368c428e4f06b462c43eb80120faa039c06100e5058603d8160813301e404c409d80f202720b1c07b02c5059e03d8166887b019c21e443b80ce10ea04ac079012911d603f84748873019c21c444180ce11020b2c07b02c904d60318134825f018c097413180c604c2099c063026511ce03f847288ef01fc23b409780f2025a04dc07901351c9641d88348e4720ec40645cf9072173a390c8390ea51c7e41f8c4c8b9720fc2e5471d907e1f3238dc7b90f5d1c663dc879c8e2f1ee43bf47158f721db237dc8070fe11ba640387ea8dbf201c3ef46dd905e2082349c82f10311a3e41787dc8cff20bc3e5467d905e203a317c8450c5d199e422881c8cc7211440a46618f6e201232fc7b70fe91976401882a8cb320a4400463790521fca31ac8290ee9173642085cc8c6721043de4631906e1a3a317c8310d1d005639480148ba31c8400a45cf8e3a00522e6c7190029172e38a80148b9303e403191ac8b3701ac93441f18d9207c22c4c3af22a115b604291488ad702148a34569810a44e22b3c05d223102b604080ac8153020405445658d66172a1a3c6b7068d0d2635b8348846f01ac11b4483810e120a243c087090d140e3718630847f01ac11f423b80d608ea11cc06b047108f6035823c8537021414d4293810a0a4a14ac08505290a660428298874f1b9c1d344fd8d6a13f2280c6e50acd13fe371863489f71b942b444898dca15aa23cc6e50ac9029e04080a6814b020405240ab810202aa238c6b30b9111be35985d088d71acc2e644698d66173a232c6b50a05112e35a84fe88931ad427d44478d6a140221ac6e30c651056371863687d31b8c31743458d6e0d121a5c6b706950d0e35b834287c71ac436e43d18d621b7a1d6c6e707590ea637383a8874b1b9c1d243cb810643f20bcc08302f105de041817682fb020c0be43c18dca15b21b4c06d0891012e231804a86a7002491843518d8e1b6a1a7c6b722590c0e1fe912885fb013c88e42f78012309216ec00918450a5e0048c208507002460f42818012306a13fc009183109f60048c1684e7002460a42718012302a116c009180908960048c0c8443002460e41d5801230a20cfc63d0ded06763cc817f905e1e320bdc6470ded05660cf86f5033904b63c288390eb606d403283572225039e036844a817b164c2ca84d90ad5012e01d8a2f0096022e1ed803a80eb1edc3eb404b8d361a9c1b6803b234e0b9403f86ed0dd61b8c37383dd0e4607240258075011649b411687fd03460a7405e8967027a21343c7408b80ea1b9c01d82e507ba0304064808b233a1b9c01d82e507ba030418491a70dda1bac37486e303460b1c4b3813d24e22134386891e811701d401d86e705ca0f740e480090dca1b8c1f5808a80eb012c01d86e705ca0f740e480c5234e1c8c03f807524da08b43fe8221053a006c88780bd8012303460883eb1826301407c8041030a035404a81630e7202d641f876280eb1b9c01d82e507ba469c03a81c9016a18840ac91ba816b1bb437586e5192632b46838551029204f468281a118b616644a140758012039a025c03b0dce0b941ee81c90dca1b8c6368b3d00ea012c045c791163901d601d86e705ca0f740e48c6d167a469c63786ed0dd61b9411681a31862061448b87071289012e0ac867c8077002437686a70d361ba4373803b02aa012c045836b0f4a01d46118d311a2a348c640929d00d20f8c51b80b524e6340c13b812d249a0b1205ac08b009601d468a8d23049233b203ac0bd0076002460e86e50dce020c03a81bf016904b6373896f12da0f0c4bb40bd8076012c03a81bf017a1b943738083016b05fc00c910e80eb00ec025808b025a00ec05a806900ea00ec05a806901061bb437586e50dce466c0bf80fb044904b60418009183a306460d82d1025a32841248c148117012c01d80090116050c6118c1d017b01fc0df919b031a06048c880090dca30646059245180a30241688063037200fc0bd80950e7621043a280bd0966442c612417b80120a741509223182d022e025803b0012022c939827303aa31ec60e8d31196a343c03181ad027a01fc06e8c6101ea0524699817b038e34d4138827c82f700ec0048c1d016a01ac0bd41d5811601ac025803b00121a6c35281d51846345465d8c81027a0f940a48d5304fe071c6aa85210a161664589427f8012308c05a817b8dda05ea0eac04b011649cc139806b007604b405a813d03aa01d6060807484e312cc96341d58076012c376927304e604b405a806b02f71bac112919a825b01fc0048c19243a302c608806303720f940bd8c0901ea09c40e38c25096602f43a18747107e20e43b7875b03aa04b4097834d0afe22d2138c0091816018c03f86e52336) (q (ReplayFast.packedGroup 6 0x432c22f90cc992f116c22e90e0992b114422b845521a9324e1229060992341841259088991f2b7c2e24c8d9c6611347154c8b9c5e389c2278e3e991301a413f806b00d200946a1804b80960b72635c5a50ac917f66358df08bf317f434e85f8990f11e40bc4c85990a3de40c38e82990b06240c18e76990311fc1f44c7f87e611ca63ec20524a931ee63d8d831ad206146c04c7b98f635bc0c38daa98f706240c18d6c8eef1ddc086496792ce01ca37dc5a30df531e62a4859498d30ecc6344c778c8211c263ac6490ded31ce1c483d0982330444804c71862a08142cf89010d86463a637c38b043931b645c906320a2175c83248b9917243942ec90e69173176c2ee90f2911b31b445c8713111931b63828707110131ae1208e06920f0ee44834c698ae605bc0d04c65849a374a631c3af0ded31866e0824d1b85317e12982651f45316e7d48dcd04a63f2a62cc2ab061131562b986f698a33c3c6c382531df5313e1ab8800989b092c1228fe89893192410888a506853116324846e988716942fd46fb8d821bec8ad4c4185360a541928c3f87620e9a61dc3ef089a10e261cc577089130de00e8025005600c426b844a986b3ed41258faa8ed7030c33c474187ee1202332c0f7030e058a32ec1ef046d001623a86650cba1f52001c391054200140b08003001e1d02002c76b0ed21e2439f8745000a0252619c3b3220130c62a881668e830b343a04135836603e409a4c2b880a1aba614c4050905309636586da86230e141884c2389b211e42198526931707044c54c218de61bc40d181a100a602a22b4c5a70bda15a41f44c1f88fe12ba60ec48f18371b7c40848af8aca11c402e88ae82330c8c08c83489833199c3114c179bca40c42289032982b406481a86212079304e2d085bf182322ac4094c0d81020214605c64904220b1a604c54b07a122a68358eb9054241f2451c0c7010e021434e86c70829228645088a30b0222a2602c6c707c52f560638bd3805208da5e7c571017e13025e6c2011d212ec6062808701061a7c5d6c59507812d8631886e909d12cf637486309663190437b441589fe105431c8676963b3b9476c81851ca52aa6554879a95c716fc56fc67d0f312b5618a83348cd319a432e926495a73b8c0c28e4a95a30314043808315462b3e2ca84fa90af07fc100885695973f9479b83571fa12aee04380830ade2aea563c335158b1c643f64abb89a6122255ccf7d06ae3ca253fc201120129e653f8a791dce061c73f47a78f4e1e8253fca7f1ee92aa637484ea9547021c0418a9589b21222448c70d0e022242541c88b0e2622da540c6c907a129fe76d81891ce529e60c181851ca929d60c38e8694bb1b242a483d090f70f1c43d4a5385d207b411c48dba562236c8e34a4785c628ba51fc1f303ea1aba518c6af03ea44d2517c1e50471077e03281df0b9528b613289ed20750b6e16d81bd23e92896090834a943307141d1817681db03b40e180ce85270b8415581e7052527b64f68e07049e40b24f6c263049209846f847098e1227b43818707168527b66008711168d1c2638487010e1a2d124dcc4d9107126de2d085c28fe31fc421c401580ea00524dacf651ece17647a249b38aa211ca3a0c2a1012a1d044e349a38ed21cfc04b498d836603e40b0498b810a0bac06749818c7a140a4bfc2151cb525f607a80f91c8d25ee17283de92cf1734398495380c6447a48bc1b302c24a3c097491180ba00ca486c5af12171b3c357443f887e08e2484c51706d10c4618e83b706890c2e18880c30615241e2bc80a3034d184648386190c22289a483ca310c2a2892482c38b068924062cf85be91ff132c29584ea91f7198c40448f18b3e4832471c6cb07c5238626c850091bb03ec0bb48d18d5211c2465c2eb07bd232626984488ad30bb42b448b58c721bda219c3fd225510a6214801d086522ce07280a8915f0fdc21548ad8db61a742b248ab8e320cca452c6ab08d112463478490911315bc26984fc90f30c7c89a486b89a6111a42ec2110691213e3688526909b1aa42b2847100ba0fe4215484589a213f2421c31d068d2106368836a8f531f9c3d4483f8ae211fc23c483b8ae620e60b78500906f16ac01948358b5616a4019483189a611e2417c305234920b61d886f6831704240c5482b87361bda414c5a70ac9209e18b83969043079c14a481d8b4218a22aac4cd0aa9206617583a32465205600c8216901f15c4244480d87ea44a2403c057014d0cfe19f80590439201640381b31009201e4038f2d03763e4a403c1b9036a06f47974805836e06d47af480381de033a400c03f00c603543fa81570fff470c39c47f5831202523f9c5ad07d11fc60af80728f6f01143db47eb8fd6372c0698e848fd7036406a8d788fbf192c25743cb8abe0f2a3c0c0950f02074a3eec0e90faf014488c477983720d5c8e345ed8c761de22f3c5e70bda1aba3e7c5770ded1f3620083ff0d5d1f2e03e82d723551f163fc85528f7b123c36f879a8f730c741a147b783fe042a3dac2e506111ece88d80968f6318f427f47af802e44623d2c5a708e11e2e1ee83df07661e2a3cec04d22311e4617383088d071a0c37b478f872206d40b0478d87be1e2e19291348f0b0b943c2477b83921dea3c3c3ef08711e160e48c428f07074c04b8781a4261dc23bfc3fb085d) (ReplayFast.packedGroup 6 0x86010894f126a15c428084e10d521a7c34b84c911c211ec372826f010e118c4958ad7016e307c1d189290196079c2348409225217fc14e86f7143e1c1c3818af715662c5c3d48b370a5a0c5c37e86fa943f287c599871115f22cec594912296672b945bf8bf916530c5c8a185a30d822cf250fcb190e222f02315c5a30cb618aa1d1c26f053a1bdc59487110e0e2b945e08bf3062e287c2d08bf90c521b041d14b2996521c0c5598b1716660c5c35e85a10e4a207c3144b29966a448c58c85a1062e18a450f881f16761b0439249db96521c4438989da96532d04382870316512d065a2870f165902de3728571126a11ec37b82ad225202dc3424ad996321c145894ad78a3e288c38389e68f532acc57b83930f52450a519c40f2285287e89485fe925724ac383926681970a6c0658032925724ac59349ef8a520f424a7c5711293140434b86e5105924b61ba8ad492571c145a04929884a2096109846887471c9440f4397872e1c0c38889f2872f28cc38389ee81a306fc0674021874615c437280d100421acc37b82b1072d1c6e2a6814c8ac72b6c3838aaa872f12542374021810e24ac01084630ac612541378155126a0e5c496892912921c6c5ef870117b91c6e2d08629104a1c6c4138adb0e022b624a4cb9912922f945ed8ad716d22c9c084840f07863c4a2b1c6e50ae2158c50f86b10dee0ab44a786c716b705743424a1f93b61c0c3888b2c93b72f9c3838b28872f276c50e8a1f0b4218a4412871b072e0c4c18d89d106e21b2c62645398a6e14e45b9494d994213ba1d1c3a30e0a1c4c58743a381a224d4495892d092a24a424d857108f61b9424583a30d221bdc15682b10c22147c4a687130e0a1c2c5a3494d8d922d6c389894d01be04247808f0d04823bd25adc6d912af44640a5494d8a6e14ac576451f8e261c144f943a38dca0e8c35986f7056211ba1d1c92b098e24b449485630dca18444a7851f07461bbc4a643a3926a1b9437b83a3225215346a08c67188e352c6778d5b190632f403383ef096e08aa1d1c6e50dee1a5449a8c2307461a042fb451f8a52147c309494f8d621bdc4a6ca3f055a0a6c49bc2ed0d0924d60f682e9053524b600d8019053603340bb492b8186030414d802d02ed24a607d812a8c2714dc29c852b16b518460df81da87470b240f3821c81a3126c2b8847b0dca09bc043846309160a741d8817507460a1c37b86b10d66223461a803301a200d407880ef01d612f41648c1f03ee016449b8611129a184c494892b031224d2495ccaf04ca303a494cc0304ca30f2309c6b10212184c49485a10c52207c39185c3081e24ac30c892c929b301c1328c5c926f330469b8d5f189634646138d6503620b4403084bb016524d649b8619126924a635986b119a6253a309c6b30d622534494861312ad31365108701144530d61428173019d00861758a19038a00840674c3189d60dcc3468334983f0bb433a4bb18a6e14e44fd4a2d93e21c044f94005896a0012001c2d1000526e60378a2c8f0303543c047cb836a1f2a04ac0dd01291a9606a86a4922f317c61a42db80ca0b6a2b6c6ab0ad9043607b810c8133010404c489f849e3132414cc95192d15a63798568836f06dc61847f58ae2307a3aac1c30b291d3607c89168e8b00fc3fa474385ae1d1239dc0670e85165e01b873a87d715cc67b43e1838e32fa16ec03f113d0b3e3648bb084e707243a642718ae626e2112c1c322b9055e320882880db018c0ab40258dce008c37180cb053600840649161238a01a4138822501f201b414b80250dca462416e84b1191201ac13982cf07d60bdc2cb8505036600ec8cc921d0eaa0f8266fc31f19bd30361da8c0c8623047418843cb838e0f2a056c6450c72190c67a8485090633c400e80ac99eb33ac67a4839890a120c018840310720a6267bc16f09f533d60548cf3803a120a678c6f30de233b60b785010d5a44d2675c0c3052a00c42414ce985da033a673c51710190aa610382a899c3079411b4cdf875e0e9253fc60514fd1fc6171823c801b00b400c821c80033584000800d0fe115b61d383ad076215b266ec1e50475336e2d3863b0ac93366356836c887b0fbc21e40ab81ca02aa66bc059025532d620889b694eb32d453a8f7a99ab1b4436780e68c1318643048b7899a7186c30c8b7299a3079c10d4c4989a614022d8c5b1006515ae0f6856a91df0ed462448df87160f8a1f4c63d0b6611f41f448d791de235c10288de91df07fc10088ee9997294452a852b149d33261258f54998f15e40d3409583120252662c4cd09d11a9601f86a4998719ac2fc4cbf8ac205e265dc21708d132e603c807f1d4532de2a7847289c7138c3574cb58312060c73c4cb38d3e1b6a658c69f0d5a0dc2115c03f00f203d40d6889f01aa1cf439c91dd0b9e1c7c11591c6995b06ec288812e9957092c8294889892a0854444842a812b0a9404a4ca9881e14b48654ca7958a450a44fc18901aa025a3c1c6d106e1043601f818702191d9e39087668d4b06243c143eb8afa03240368069004a0084352869b0dca09c46a191610a4e14441f5889e81330a9404c46618b4a11c22c3c5870cc21d82652c3b302f1328e1298f1c99431fb438c833a993f07340a54c9d8946130264dcc9b1c1e116c84b4c9b88aa11347064c9988a611647114c97992e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81c1be833b12931e6433e89b7081e2db249cc9df13e2103c1a891430a922792497c6ad0759247e1c483e2922b24544b54823904627ca48aca7f1455244e18a83750665239e2498c1b0b85199e20880930315156649c8707122902ae2ff8b01092202ac2ac855b92b21c1c48f455980422b940108b01092202ac2ac86670ab523661038411183a32d2333c4630dfa2364383891b0b42081c2088cb509062024018801d07ee199c10f90090df2188a46cc9230f7b1c4c4a546fd925e1c1c489455b91ce1c1c46c455991e61c1c47444918ae60ecc67640ab815624aa19ac403185502ae0108ae50156042458084a10042118c3de84910e0a1bf437a855b075244d41de83130d421aac19289490126156454286bf06ee0cd43cc87930dba1e7c327835917b2088c2fd49498e0a2ca44d282070f3219f44db840f16911bf601080ab09221c1c3de8463138a04240c086fd012615640c5840b15e11bf63838aff040e1bec01086e712921d742418031003a100c095821f0a023bdc1cd86fd1de112463de846300422c040558109134e1bd42ad913506260c9451680930ab22a4c1bb833509221e62516cb8d14da081c3cc867d130e26da4d3c7bd08c60084055810903021bec4d380930ab2062c2058b74934f2e341038483006200741fb812b043e3bcc4c3c40f16951ef62318021160202ac0848987134e1bd42ad913506260c943de8705137625cc1bb83350f3219f41028cb48f7b270c4bb841106ee1ef24d3c0210156118c4e28987021206044d387071322104451647bd8f7a0cd2516c7070df6008437389970eba120c00e840307ee04ac2808f1907361bf478949a780421f864cc87158e2626fa0c5c10909261f6c3f087e70e2a13b40c584c902aa14024c3c9a70e0e261a4e2c70d0e0227145818093166a156610384110ab102ae0108ae501550a1e018801d050d193e2d1865b0c4502ae01081810942118c5168b870b4228042088b8f0126124c3ed87d90e46199c2de86230c9e02ac2418429080a3afc760894f0bae1be45154b8f92d61c1c4b04a0194021c1c4f04b8793d21c1c5144b8581e20c225bfc50116d31a5c37b4a6b970e1c145c749a594da1c145358b69134929b64d38a6d16d3081c18a833896532e143828b8c9603008467584c095cb33cc2418031050f10141fb8cba80430ec43738ae500420a1c315875d0ab60ea489a86ab06560c945948b0107bd2ca60608483003a0fdc05382c708e2087236fc81110261c6437486df06712c06061830509060b1400e80a6926b0b04162892180aa16da411c65b13d51b7e34684ec8b6f03940534559996a306c24942878bfe2b9401083b10dce18ac3ae85590ab62484495826f08c62b5c585881d10461b7c580828712961c1c48c428788c609bc585881d103e1f9c3cb8109050e1b1c1a883e30a5230c2143c10908c609bc585881d103e1e5c14385b7126a2c7c52a837715a92c7e383892d151d24d61438285064a31041ea89348b6f10142db4b018e261c145818411091d25265808707172124864908b5b055630a42b249218b4a11c43c6c3f709051bee27081750a0112861fe8482804315cc0b78948801b00343598497105900360108ae512420ec437d84a1058a0b1c182800d0f191bee1d886fa92430ec41d286990d5620b4250849d058e11c44904ae587621b9c2b886268f1b1e340e29189227a2cf23c6c1790f1924861d2832b12420872559c3a5038a05e2447c7130e0a223a416c6e71059256e2c18ba8924300748c4470387ee0e5e2a58448804300841cb87031652276a381c57907721bee37386278dee1556358862a872f2da437d8b690c4e09bc231839712421c443818b211246155455b492192b61c1c5598b1f0aaa24824adc95b17ae15545724b699652189e2ff826f15ae44dc49586270c5718ac591c70b0e1a1c04596462b8c561c1c3898be88c572d1c3828b2a8c4f0ec437384630eba12745b486270e0e1c4c5e48bb912961334084862b0a5213ac3f486dd103a18a4585859d08e118ae1a88be30b4618a440f87e709d614b45b6462795b2132c5918b2d12322c6c2c286270212154c27587fb0a521b741a8862b16492c8e38289231642042459146278fd21f8c36e87f70c4e1be42a94b698a9214925a6c2e105352d160e283dc967b007410e482789b600ca3d6c40523111476364851c8aab056c2aa87ad104d2ca659e868505c22ca25a0c6e910212cf61768b28966f4624599c40507ee11c20fac1f503ce1592594c29b00624622591d0fb229e23fa58bc0ef098d2c362d2894e95ef03c4187494f8d8e17d249ac6b10dce1abc61f86cb07bd1eae3cb833a8a6714cc29e8b4c8f5300cc196870989ba1aba348c4cd0aaa453c27441698b0a2ed2065c6910ded0086372857100420ee406586f70d621c22065c0cb0ae21ea2065c08708f624d405183b90ae21b94137846302aa05b40b4894f0536032c17082c90426440c358892b145a2bdc41387ab0dba18a42d08b0b960a1c1c3898bde960b2cd43828b2295ef2bdc383870d15cd2bde55b8705155528b6516851f0e0e288a50fc82722a649524a7c02303ce20bc16449358ae205bc3d4d1070a01008601085fe8df71bec587870316191bee3838711174d17fe2ef87070e262e722efcb050e0a2c3a1d1cba50e0e2c2a05bc4370bbd) (ReplayFast.packedGroup 6 0x2a3a4fecafd0e0e2e2204fc8e90bfe124404f87130e0a068649580ad1606068457c494985e219723c5c47100ba085a054c6c109962d8204fc62b076605bc2b9809f0a3a02a446586ad0d42122425085950a92148a399c4db0d5d156618a81ff0ab102a60b786e7076618ac2b988d9013e22344a483250d961c54399801b0f1602a409c83e2919744d446583a68d7b0c5436f8558891f1af424785649293191c1d986bd084a14cc4a4478b8766147437381a318420204061914b0f1633d405e409f82de15cc04f84fa93f7079c479446b8b4a11aa4fbc64118d51d6e320846e891f01743ad41a1899a11b429b840b09d20386247868f0fd102a60d081a501c202a24e2c01b006210aa399c9870e661592485c6b30b4a242a4d6cb8908162db24a4c3b3130e191c2388565083a44f44a449a5883a11a24cac37b070627324c3c6ab0b561c5248dc91b13f6288429b8a0a9237246c5d8853d13e9246e4fb853b1405184e1bb891a8a3b031428e4533817e131a032c0650c2614cc4c3498992720e92032c99500ca26224cacb93173614d45a7498ba25217e24c4cb6b0a5a2eda4c3cb950a622d4a4b1c963143615fc50a49638b061604507495b870627ca4a8c083010a0ea24a4c3b3127200cc0b5871492730cac196803292370df452f4915a31212ba479c2e105291c463888a5491d71acc59848e98d660ecc37385770dee190424884be91cf11b424748e18b062c4246cc6410eb9220634f84f10db520de0ff83328d7b11c435e846e904713442a284488e0744a42fd451d819a07248a544918d66191c2494405880a11c204fc573092220e4323809e890b134428e43978c8a20b2006c62b001a0e5c3818484903f16044ad47038aea46242018702872f0034269856f0c560e5c3818482872f003431584950ade134c1cb464f8e0e193c592481da232054a28ec5450a391f8633785f90fb30b8c34247ab8b0a16045db4715a26a0e9c17582948dfb16145d946df83fe26fa333c6410cc118c636686ae815702ac4db4623864a0f4c1d242878c820a1a006c00d0bfd156e35886e7064a1b2c35743cf8d4217ea115c32507590196386852f16250086032822a801b00340108643090902b61e78bc8801b18ac358800d015a124c3de455986ee0cca249c6e718650e8e5c0870516d50036495800d00420e8c14391888747003456b810907461c1c3828b0b0c56263c1038a2d067229b418a86cb14a90e8e056800d16462b5c24b8b0b0fc226941038949138a1b7a006c18100420034242418b8d921aba056c4850043062c1d180210c8a190c318818b0ab202b4010818b08c6124c2d0855b040e188c04988e7081a2d543838aea8c47190c5c1870715f5156e32289ad0e0e2622249c64117421c1c58340ad80421914321863103161904056846312c627fc50488eb141a281404985a1085227d420684931d821f6437c8c1884df09bc40e418b8042190c32284630c62188c2ad86430de22fbc37e818b0cce29aa0c5c6430c821bc45c580930316102c5b846fd8c8a2652311c4630c461c5437e88d90042191432186310c821eac4a8870712351f9e56384ee8f571bf431187150042190437884630126062c20587ab0fb71c1c57847ab80421bc431187150dfa118c049818b081619045ba46fd8042191432186310dfa188c38a80210c8619043d587db040e1b7c20787070c862ba23edc70715fd1eae3218641171a081c4c386df82121b7c4db471580421c5438287070c8a263a38ac0210c8a266432287148e47006c2cd46238c461c8c01086450c8618c405684630f56207c208882311d227cc04984930e021f6c3f389389047104432186410c8a1c1c4798093043210a45e6481f8c8628023d5c641170d188e3118723804219145c746318de220e467846238042118c311864113d227cc4f586310c9d188e31187071455188e23180210f56190432285a30c46207c3918b870e0e24523d5c8230c8619043228b870e0e28045158411085227f410c86030402402a37dc4cb155118c640f872314fd02de2d1865b016d127e2378565084a20da010c0210bfd076618a833281572b7c19d4021815600840ec86310f7a027e1d9857102de124428086a90d5a1ccc1d3846905d6127c14a81a3013e008c4c546bd8d561cca318c0870dce02ac2b886fb03b21acc23d846315ae18ac49586f702122c7c318870511021af426c86c911c20f8c1cf83730d5e16ac2d28033164a1094327846f103e07dc3d546bd8e0a2bbc3158ad91602132c35e852d14aa13ac18a87e30fda18bc38c8b908c632c7c3158ad702122d2c596862b15b22c0426588ff14c21fb437483150d8a1c643188b91867216740fb8564963f18ac56b8b4b163d2dfe2a486da963f1c1c3898b6d02122ee458084cb0a5a2aa458f4b4b8a92269a594caa915a92c061c488e2934f1b2436d41d9815615c44d381d90f7b1ef406f89188f7b1c1c3de41d98dce0ecc0b78b7e813f027c0ec81a2934f24ac01080ab15ae15c45918b0b134a25244d38207021228b419c831514c21c1452a49498e0e1c4c4df82070e261c1c0848949163d269608489a5134e081c31586cb14da28b63cc867d136e103c5168ae58e0a2bba536c33b06e60f8a516c7990cfa26dc4e2c40f15f1269e373838f22ca1d748918705131d26963838713137e)) (q (ReplayFast.packedGroup 6 0x176485149c7938e0ddc1be8a60938f27cc1bc89d682b706fc041880281370fcc258806700fe06cc32a927b00ea48149098473138e056c04d4b958376142c51c4b93896e30ea5c8c7590ea2043a3ffc4b107e610e2036c2dd0ffe01b22f2ce691ad6094c733450f8b4e140a1adc5e50a1e0d6a47fc56f189118be56a8ac511fd143e287862e971f1f1c897812e971b036400045138996144a47dc8fb0bc52e2e18d83bf06b117c62f889d4970f087410d83b5063a2e0e1c28344812b00fc04a4ab58c722ad2422c0a310890d2e1db834a82df15cc0b747978aee1e5a494c64b1251026606b80988feb18f43fa474581aa1d1257dc64915f526be1d789ae919315bc4644b81835a28e25b8c5af22512dae40585c496c30ed437b40ed85ce03b25aac081010e12ba5a9c083010e12225a7c82919152cc687790df08ae38f2595c32714090d8e1b186ae800b0fcc0024b218b52107c238400381ae000a58fc46f0aca16a42154b11a34e00ea583c6ab0d3a0daa2f7c5ef0d5d2bfe0e483dc890f121c01d4afb8b56082c2b241f583ea0a6a573c66b0cde0a6a4dfc1bf22bd1eae3d589bf178d286e50d8b46959f115c2cb47338da21cca465d013192638fa153c1c1119509fe0f289a884fb09dc153422d84fe09f41164ac7883e13542234ab58cd6140a384c6cd0e112aa6041808522692a968348fe3054a3aaa51ec08714792a8e0e483a694fb19e4066859492db0f1c1e1896c94db2a545674a6b817e031c1844a4f877e275a36fc5f90dbe0c0a4c5c6df1315292617082e70a0523863b584c08ffb169c2b288e10f230174238478ba2da1ed217fc76b0f2109f63fe82ff054209f20f4c6ab03d21e2a4d7c31f0689214606184c0902b030426041a7805a20520d1d0571c6e092c8424025804a068c0d38083135e03ec428805b007628f61fb80328017002c38f4a3981ea04ba143c287090126be018802d135e28d66a1803a946326a44208a2d85de08e2510cc911c7d286e57383bf153d1496294852500c9273636783270d5d25ae4b589cc942b0f0c51c4a0b87e6175c002c6210009227e44f8552941307fc92a4a058da21c22501c5650d560d0a08bc117006523862d384ff24fa1592191c321064600ca193c3271405227e470889e94070ca40194a01a04e14447a049ffa102387c125904693fb369c2888e3293db27b481582651bdd27b612682531c0927561788238939b2ad41e48a5e937f160c5d7480982320d2419080328a3314640a647f790121fda470c257048237921c0c8e107020df45a349b79c2641f4125903a935b069c0d281d722bd26a6368836c869704741a5499d909e15324cac3c3078e28f244fd023113e37f2000c0670001261e55283c9149d25ae1e383c31491256e4f6826704c609446f1490181fa03fc35747c58f8a408c1298dfc91d3068c09d81a491c3256c51a48458af21f7a41dc3b90b4e1acc31f86e309fe11c41fb883b18aa120241dc3b90c7e1b8c880480986fa0e0459547f794420e0c4f347c5849a09946f24725939a0f244ec45358a6a184a38ad07b1c22092c81b46138c2627541bc89f08a6b0e044ca452f8a6a14ec297899c8a6b26a429a899a8933126437b46df8d9a17da326cc8f066505be0b784888b63030c06083de8afb3f8c7fd86211fed154e6ea8fd504963fa20f8c1f11989148e29183328a3b1b3435782c38b5e16c204fc09f0c5509be26d85af0c61068638e87388237190c24940ab8d7e1b145dc409f813e2c2c04f81a10e4a4554137811b1256064c56b8205058615dc05542c393fa276c49585ff08521334208846d136e20243fb85530afa0034208846d0432401a137d1550e4a0684358809f07661b9c13785770dee193428e892b13fa064c2c78ad708da003410c87150e0e1b7c1618b6c8e2b2c4c59682050b0a403a291cadf136d0b0e30b901084df455439281a10766147449585ff13fa064c266846d05860c94365826f0a5231ca161c5a115ae064c1618707162629542c2852285870b0c59641f1968226da0d0c6b1013e0ecc37387050e2606842bb86f70e2a193428e8b21160624ac4cc846d22aa27cc10387c5015707c41b980aa8f8b1c14389899913e6081c5908ad90b1e15fc0068219201d1c560d0857707661b9c38a41a18e261c1439285ff03421474392c3b30dce15e438ac69113b5147608d851c8a471c943e242c3979226fc2d08a8f17720b0c51144a194fa0f1c5e442c3840e0c5426786c50586244a138c0a1198d046e138888d02de15cc2c686e7017a0ecc35884d902de1b2438a85731546152408d84a10a45046e2b9816f076611ec08d89388e4b0c543628724907308144b548238d8e247a3fdc6cb0ff30e1c1f140ab8a8a208c4228409020e02aa3cbc11f0a9613f235ec58111c11a46321875c8a3b05bc1d986910d3e1ab489a856b0d7a1474465838906d91c563738a310e291af62b9816f107213ea348c16f076620ec28e85948237046c05081a48bc308a42f0464f866a4622248c603120109be2368411198a1a443f481550dba09bc89a448f8f9a039a04fc62b013e124447483b30dce24ac4ed85ff11b215cc0c984cd160227f4236915515ae123c0aa90ff0ff21fec3cb86dd0c9e1a4429486bc8c9f276c20489ad0cce193a247d15513b619041d98987091d1af61a8864f0d7a) (ReplayFast.packedGroup 6 0x169436385fb085b338463543cf90961834424429787620b1210fc5f9010a020c1d6856d079d06e672585bb1cad003e3d781b9001e031c062821f052e231c466887307ba221c1e186cb018e005c01487f9047208746f382471bad0a5e10f800f052e176c30280c7018a00a4460887107ba22141e182391bcd087e0dc800f052e031c00b80850052020c21883250756087c21685db0c0a214c42b82391ba110b600b80290862021404183250756087c06380bf117a216442a820704720c2420acc651ba106e60078297011e176c4668707110d023e0638029047e031404280831bc236b40478679082a1aac1ef8de7075a024e1c8886d10f6217a047c0c7005208fc0438deb096202046b980831b5a02146f08067018a10b46f985d7118610d431f863d10aa22641ef81b90126023c3e58de68373020c6d680f91b29059634e86a1018e00a411f80c5010a020c1ef83ad02ca10540dc8866882b031c0438085082906e646188d310ea176c1e48de682cb031c014823f010a187c33c8165037210b42ed8865119a0f24439442d9bc218846f941b99bea18847104165818e00a411f80871c3236846f58c0306ae2192007c0c7018a003c0b286cf07bd059600780c7018a0f7c05dc91f150502360c281d2801f0a5c0338087010201dc0158017010a020c43c889d1136201405d8d911ad6365c6d28da10aa212dc1f9800f08e6122c246842d1b39003e16b855107221f543e980750f121da432a81b702ca02340078742826b03142c940bb9046301444e81b90ba6019c043808100ee021404180bb1c7235ec6dd8df909620e4416b81350f8647cc8d991f5131a03540c38dcd0272362a09ac0871c720fcc258802b002e110421d850d089e2cc4714854b085d02ee36385d3010e00ac00b84b70a2202ec09a844107de38942178abb090a228209ac083010e36dc07c87c7225e32b205dc5d30102020c39d87c3236602ec3ba8d6d072203e40db40bb8e761f1c32c912f0a2212dc0dc8085010636bc07c8551026a02ec1e4858a8eeb174c39d91f3096e06e403380c700ee020c16b889523ea035c6d88bd50bf21a043ba489d8ba6021c0418e191b66226c6cd88951c39226e043802b146a031405f8083017a164c2b884c0912b06cc07c8511171e1cea43cc8bf0c2e225a431c08501060ec41d44431810a020c1d78878817702140418daf1b2e37e439d80bb036d0e1e1c88e16852f0e1c14b86c707c60e240638029046e37a400b824718dd0e1e44a84310c0a228c0638017005208e46f48247045237644318387043910c630288be852f235445f8297018a021c0158017010622dc45380bd0b2615c455d889b086222742088e22914f020c6da80871c622f5c2c188b1114e13641e048a387c6031c01488a30d9619e411f8c8b9c6a17646f44c6f98de376244ac8bd0c2e2252644c0c706a219e2641cc5d010a37dc0438e2d1c6a18844678b0d1185127e323849e98e7191c2384c678c8a1d7262fc02f09be203c5e08478865b00bc145832d0bda0eac0ba848098bb021404385ec904b1924213882481c70b1c07180a684370d3c4d780590435313686790e908b2438a625c0f5037604ba2f8c1e50be128762b09124826303d40984965943a08044b249bb840a07fc4dd4bdd8d160cca5cfc72d10352e5e02e821d16cb00c4217415f82be1ffa29fc6370a7e1c2c2a040e581ca129c403453d837228e229ccb9f0a722f7229dc53b0a792d465b2853916a114f629e8b96989319bc2fb421b85160a4410d45e18d861782623cba70fe21a12620c6b507721f3a61ec20506ee0c54609455d880615748c44c35920200ca3afc01b0ebd0c861908342986719242b24c318aea10842244b2b965600ca551c1c7154530ae114831b06b117f661585fd1bb930ae615824b048a3fb2615cfdd04ae40b2614c06100c6019c6cf4023806200a4011801b07662622613c6b50dca15bc37b4c1f80b6112255ac5ad156925d660f8975030e3dca611c0fb01fe14023f9c66b0fe5307e0c48974983b42442ed902e955f2cec55783c914b1306e177823698330bb414d4b8b8d8608a45c54c0f9832306c607907d048240ea60dcc1b04b2091c8114c1b9fd209347ea4c199832098c12e82511fa53066607824304aa40b2607cfed1fba09247fc45bd881a16f2603cc0320b6436c2ee90ec9807300c82685d720b9300e2ed85d921b92fe65fc818703063a025fcce7503123dda513ca271cb11dd633a87750ced2fce894801d22312fc672e8ee1030a3bb25becedd030a3ba2513ceeb030a3b7a4bace7d030639c230cc44d09ce249a304c6190c11257e0ff8201144d186e30d89d303fe25d230dc2050402257a30cc60b0c2a18645f546098c122df430b8bf08c13186c30447af81d61eba5e9cbd3019d2fbe1258ea683df08f411c836503dd2f9e07c812e97b703e40b14bd79c6215447164bcd9e46144478e4bc98a9e05e25e3c03700e50e5618d83949783071c0bb4bb780fa01ec7374bb5806200bc19783fa9763013c10e8217175f192423849e781d6131a174c37906ee279a0f6c1ed05d208da287c63b0a1d2ea623f880e974f0bc411e45458a8a1b6a3a4c74912252e96191803302260d12518c3af069109fe1c2831d04fe28c25d0c6e50ae61d725cec5ad0bed2e6e02e8a3c94630e145184b998bba))) (q (q (ReplayFast.packedGroup 6 0x1e00382331cc206e4728826304b2394c725804f170e0e142d2827a800f0304066843e800339846b481a9018203346178c2d000e097c13382651cbe392c7298e5119c228bc1b0835f069a0d947228e55000239240df914d1c8e25f418782ab0b922ad47278759072246cc0db81671cb6153c32740078392070c7228e49000335a406c8e550352033406480c5185e30b40058e6301b6097c1338e4b1ca607946708a470be20d941af834d0ba617a472c86af08ae000472f81c71c8e25f42e488db0ec244bc72b87c90e6a219403984e1000e10ec258897e81b7036c6b4400b9ad2002c06dc2651ca1002e6b480d901b6391c0e38e5f0976072c72a81a9019a03240628061185e30b412f82671c96394c0f28ce10002291c1a6836506be39642f586af0206219472b92b111b6002c397400181b206a406080cd08ae144425b800105be0b4416b8e631ca2393c34082ab0619036e0e58d6905b2396425c825d01b50b666b482d904bb079412e42d981f2072c6b480db096a396c12e83fd03520334064800f1ad230bc6168ce1069a236c72b805d222228f419385eb140a44a206dc0f900f606a406680da839735a416c82df05a6393c72a8e510396097612f8e4a8397314c1ea8292837303a4171823922320b8c730806b04ba0d841af8e6100a2395c0a48e5d08b23954027846b037203a4187830915e21a047318b750dfe0f0c72f8abd039630fa12ec04f1c960974729486981d6219e8f38e4b048e398238fc1af05a21c7a3e6c7cd225121961fd891090c7392c12c8e508e471c8c88c478d892a1e32430c6430d09217e2b0913690b7442400e910e90b3190c610485792ea2c7242acaaf15c20efc54b485395262cd41df8adc9097212c52b83c91559212e1e383c31485212655783c70786291228dc51b0a2a1aba423c84712de25e41e48998908f25b44bb83bf1305210e4b58a1a900b29541e48aaa8ed30ec43b447f98312165a3eac7d51fc20b447f247d5859a0b5c7f547d38e0a0e023e5c0f5238104ce0d681328f8b014c09547c380b604aa082c1c502091ebe5298a47058d14d635886b7071a14d469347898d8e19ac5ce4439802210e23bac7751ff240ec1228e128eeb1dd412982471ba91dd67ea825f1bc91dbe3b78fdd04ce37423b7c25b04ba37c23b4c3ab038a0e92309c6130ed235d41268d728ed3094c1328e9a8c273adc5f78d7c8883256c3e289b6855b18e437186b1055a1bdc22086130db51d2648b8c611b9d1cee0f482188e57091c1298dde8cb3196433acf9704a636fa32cc25f048e3702309c3cf0a9217f62b885f5902a165219ec3c3078e2902158c59315a2033a156c4410db60f8c31c82b1055a1a143358389188d0ab631c82ac8563110436d83e3029218e415882ad8d0203c426083cf0a9211fc2ca8435055a4a7a158c63908821b6c1f18165067a0f3c2a48595102a071c23f8ba90d5213fc15887fd04310676628819d1b1a092c78245bb820205da0cec19d049a36122c5c3c7142915b65398ac9077e2c3a20acacd14f60efc58c416582ca17f412c825f048e378a0b2c5fd02ca1052242c639149219b434244418d921a7c8938595102a071c5d4442d885a2be43898b6c885b1c1c572416181f21cf439c873f23ba02d431a85c9234605821e7c5490b1d0f364578428870f006c5b2400f9122003a167c38510850a5e04380850edd08fe62e80c70cf1087e53a8bf0801f2a0c007802b225600ac00791290d8e2dfa0cec25304ca3bea09ac64b2209007e35086ab0be9003e007801f1505024e5698ed680ef39ec7b881871dc5007e580801f018a02fc0638bd3002e00a41ef80770862218c184821702c901de03b8135059e031463c86da80ef021c0418077179e13ea03bc01f018a02fc0638bd304a606741ef8087010a020c03b8f85203e406c2a8886f10fa0efc4304077803e031405f80c717a6094c0ce808307be20140308087010201dc0498f8d1f1639b47958f890966115c069851105ae1cac3ff4093818e03141ef8253003e02fc5e980870126410481f855108ae224a0cec0c7018a0f7c0428083204241140498f8e82cb094c132825f1fa502ee2188081002e021401482bf043e0872047ca09033a09f2007c00f1602023a048c08501060c941d5408f811e231c3068896811f003c36780ba801f003c04780c7018a007c05f8bd318861b1c541408f812229ac0078649181a1ebc62e80c7047e0a5c0b28679011e320a14bc08101061b6c1f18141028e056463d83ce84f7459c5d8423f8102021443488c7071a216c309888b0d8608a411f831510c60ec41de82c706b207dc3a4423f818e03141eb8029047e21a4445885b10ee231c1ba83bf183909e66428a26843f02040428649052d024604880c7013703141ef4091801e3174043808100ee021404187af0882211c43488cf1116121410f8877070e0efc6d98df51aee38646ff8d9b04f209dc13d80d709620fcc0d980f901360f348d4846d0ed202440b1421f98ba031c04280830752087c379842c890b023c4634441801e1ebc2428441011e221a242c00f0f5e317406384410cf2023c24286410d09023e063800f18ba19e4014823f011e322a242c0c70cf2231446688651186194c1e38e20888331740638b0d0882190433a4387810a020c6fb83871b69023e2ed808e8883) (ReplayFast.packedGroup 6 0x8443248a02957b418c1ab8f6a90db21b404f4aaf8c0a31c2435c56f10d5196632c8fa11b9e09147d54aad8e9206243094aab8c923102541c5111e9129d686490490bb642ea518ca311ebd02be0578072949f293c7fa4a578492374a527c5dd1ff50e463228390942f28c47ae4949852244d22fdc5fb17da185c5bc45fb8c1a18145b9401f8d561a8435386ad0bf6252400f42b1897a0ac24fec59f0c2e27f24ddc60521e925962bb84649287432485e862120e120ce320854b11591eae2d581e50ac91af618b879524aa20cc0fb859d112d0e0643084c0812726ec4b2407780ee024a1bfc943127a16144a5418387021eac4b1837f0d79034604180d080ef01dc0c481831cd526de0c2800292c7258c4db8a16949301348874a459d7206247dd4a4392da44a2520cf6b1f963b1c4008f22853f0a7c74744ef89de042419c43dd818a10c41ee49c987620e92180c2f90602272203ec07d00f201fc75747338e662caa518ca310a22142c85a4a31a16e14348604a2785e208da511c6cf06d5286e091844a86d70c741c2836a882f139c0238416942b1b943578a1189c2137c0194a098a1a254a502cfcf1f8a17747d544f389e63c82234ccd70f8611a24fec67d0cfe1a4c2e08461048a178a4eec3890d963022403c4ad100d272e21b8278937327f4720463f8c7e16d414485028be317c41d6490f810a33a247bca63150e10dc53b446788ce23dc48749838b3e08144c149b79446161450846fd8dfa2f7a4d9c5810afe2d723a9c6b50ea520c60068830922f435c839862121a122e67f98247206120e60d881bb1e6501a6034804d186916ee100883886c7136429043279172418a0bec32706c503262dd817d019215c448b8322934744c4463465381e2131a328c6530ca1266606c80d31d05263639191d10ffd143e145850e931714242858f5a922b028c32589148b7b180c2cf85bc930718142e0497f86fa31f24bec529029d234e06b89528f4f1fd41f14395872a1e9c46949798e0a2ada4bac58b1585228607288a0924700bc00e812a920715ac177866888cf119c47bc90312460f2447b496d969618aa4b5ca4f13b90e561df839492070f0c1df890292b71c14581491f8e0e1c4c56d47cf862e1f3a308c4d90c22076c2c6850090a71c4c5974339958a0ce2425c84b10a505f6080817c824704540918032912b076c0a5408d83560232249c8950925245e23d8c5e91a70de45c54003836a000a460c24b11a51c8e2588c7e8d2b1a54460400b81e2002a074c0e90e4504a61da8128845b46bc116491181a62f1a43cc509172520c62b78830831b063443c47a58c761e923f9c6390fe5236e03c8bb691ab0ca41b640258dda0092469c2f51371111e1fa83ff088d233e5ab8b630b062d7a2c3c58714711d9e33287670219145621983030a2a06e44c545e98ac217a2466c05922ad023606a808c918f06cc5f348c5931644aa461c561231119a634f8cd8837b06f437f866891831a7435586a3091d21de43b82c88a8b1b242a248bf8c8a3102249c493013d22f630b86c5086e167c11485e28927192c24948b78d8630aa45ac6c7161a310c63582f119c122c606085948cb70ee463346578c1a08a482944ef821213ba329c65317ee196c5fe46538ca6195c5fa465197f630043288bfe914f15c4323847b083a12ba452c385174a04848ac48a387662e82450c2c9057e0ec460c489d8aea112244dc07d139522660d38cd68c63169431848978c82159244ac63d092509ae3be826a91270c6c41945bf840e202c3ca8bdd0b7d224612e86a9175121de10c821d0c8a4a123facb4b07191dbe3b788768c9b0c5c32642638b4e097432382630fea0154159874a8c031804608488b82ee05f40e38478910f02241508aa4910b00b401889c5093e10ba3bfc05b0efd21f6084894c904f0efc1e48af88e8712cc4d9412d83c604b43a140ff81fe209a2f0cc2b173e178243dc15d0f460e922dbc83504220d82029c0530b6d21e607d81bf02f1029e02980a68877084437886f5087622941a44775932a29423b7c77504a21dba43bc7750ede093c1218ddc90eb18f46404163840a217419d4043808603540c289a302c52166322885890e715d434848718c72055c02e87a48e571cac8339017048a390a395c72b1be6097c7ef486f9fb6094c6ed486d8dc622d2434c66d019d219e1da83230691218e18e838502420d1a42ecadf0b811ee62b286f30f71202618e838513511f3e1028c128c9f0d3c8b645f3876a21722f8cca5074901ae043806b05e2033a2f7cbab0b062f122f4c1c70b2115ae34f86ad06d5130e3598c74887f191432584c2846701ac119443b883e109c27c880887231adc5b043618c9211a2186caa30b290b660e4859485af18fc14584fe84bb11fc3d84129841e04a41a440db87661b9c35a87ce8003036c6b4800104b90b4618f8a3084670794432400181e2000406d82331ad1000672880011cc109ee1708c588003003c06d8d690002094c69d8e4c84c7169c234425d9ca208ce1328e6083970a6c61f8294837317ac2f986ae836f17a42f74167987e15ac1d640db90d23934730800f000203ac8f38d3b10c5013e31686788003000472680c1009e219c6b4404f9cc200041298e4c80171a042634007892a2052000c00b000e0002005c0cd046e006c06091190001)) (q (ReplayFast.packedGroup 6 0x13ea50dc01b047521ae49c8b0e8c77048c435454789a2151c50d44ff8b4e18ec3a084fe88d3240423444278772109a57bc4150b1610dc2f74ae98dea0b2256dc1cf15d11b3636687a8822f0edc35585a90b56045a437c86f04be091c6f745878376161a242c48517092b1e7018a7f84a640a2262c4c515ed24562b8817a86030c045a183011229265e0898121006500561f980150e4523ee36182290c0a23ec53f491585f6265a190c23b19ba0c82402c0f10981195e21b86568a07051c0a48aac877f15e448a42eb8d3a1a7c17583be80032fe45be800085130a2407144e387f6138a280c02b085e2d521dfcb4515fe140214bc3bf052d0bae17982eb0a050efe3548b52867b0efc19e88048943128458d4821904207161d283df074a071489a4a99967e0f1c54c4453a15e114c858486d90da2b1c70a8457215d2b1e22e844f1c2d2a9e3838b249477430c22790b4939710945b1499588ce162c20a89cb0bdd261e508850089b737145b28fb68317136c0c54775a19242ec22b8e208a7717642eb903e880f1a7c34e8406877f2b6c59683bf151d105620a877507922654553453996a214ec29c416982d22b1a160cb390e0e2fea071c0e3058115b62b683c3930e0f0c1e38a3a84c3140413083c0833f1b8c0cf4b6588a23ee25a7cccf179511f623e87b082d305a45e8857f177d2b1e0b48be28887110c00f49278aa238ea082c685097a0bcc08280ce90532d3c4148c99124d2ad637185ad0a392ab6556819c8a3b1c2428e803293f703d45c88a388dbf19ac3f986df1569166e1328253210e166c82f49cd939a17642ed90a4939b40cc2eb903c936722bc2f6471588a2414a130c4970905092638a82610492093c70142619bda09848144931a0f241dc2288dfc922f12a416248cb9c7e404c46582570b364222486c931122e114448649a5855627ea467c26104b6093c7e94827904e233c4d98b6c926700e401b8000926338ec6fd86211c85249e4148c8c921b43a486d862120e911b621084be81c311b4070477d8efa4262331c6630fc5219e852903d0bb642b23bece1108a2427a136c77d04d9109e37284268587243416189cc8c97153481b45f38d1213b21a4c2110c960d242f986ab134917ce1088c0d0692219c355892888770f6401d44278c921acc62a4119824a0462191c931126610dc49341198876303410881190be62b1c213832296c710741914b619406083424f4b4d840a076236bc3330d0e1b5a597c32306852b4e1638b4d059116de428823c840308141008960825311447094119876a04642db83610d5604a2442c0e707fe1122305c6e715a517ee30585fa8dd700a4442449f9406127a279c3f909e500963758024940716a4597451587fa14522f0c6c30bc11ea637387a882c306d40b0488785ea221a442c01b11091c7e06e871e93130b8c0f747fd8c761ff221dcc0d087516de60685b691a325444c4486da172387c22890b287bb031c1ee46478c8e234240fc6e710d9185640f86148c3b05cc30e448982e6122242ac3b514051da641782ab0ed1212600684fa8bdf212442a401f8d32007a0b4c5ef0b0205a208bc11706910e0e1c1837b14c106f625d81bc96bf04243f34b5988a6385a5abc7930f3e451219cc31506712cd6251857a96631c1453144c38772130a597c41d18e52cae2d28c4307ea1c0a232c41f08c92c762108c72961f284423c4a0f863a04945c144c581861312232c5a5084e11924eac54d02a11ee61c287b8899b133427448a195f611bc66d88a08fb3294c4ea850289df08e44ea87d8899b13342658a0f0d1a133426584ef12752c0e40a915c83d31aac0f448d18842234461841e983d21592578c57f17c51bf625e80ce8c3b28441e046158dfa2f0a305c6150c3a182a116c14f1492054a025c04b04591ad6570803288cb1ad426b89cc88470f4c1ea80ce883715d421184fd0892106c09144238aea135426b812308461192572c595038e12222fbc5f916e217da570cc1f09f92b7e378868492eb072406743398996042419c84ea8a3b136c28e4827919e16042c28b588dbf07b436f46718ce2033a2c5c58b149a162c4138aa08b1725d41df858b14d122fe3e685f88e171c2c579460b8c162dba436c8bf0d6a15dc1d9886c95bb030c89049bb8c1242a24c1cadf1305243e1008a7f05f2204c38b89ba911b223448740d1911a034250ac88d142928464468a108e6722343994a1b911a286a466c88d1199048e446812282fb22340be48a5911a229221dc88d0875219e44688668b6f22342db4885911a221207fc88d01fd0b0e44682c28a3b223428e4acd911a46fa432c88d10c92b264468b9a939b22344e64835911a20d23d4c88d0f512626446898890072234401415b911a056a51ec88d174903b644680ec9273223451e4323911a0c8a434c88d1271127e446849e907f22348e6482f911a20ba3bdc88d0ef51e1644687848e8f22343a3420d911a0832067c88d019d00ce446803289af223426b470d979a3b52385c71316cd18e61d182b18e1a1c2c57742638d660ac434f8262856322345d48173107e11fc2b88639097a0ac4434828f0869098e446863b15a631742d38ac9159a098a569c3b318a92b3612e842505220e7450a4ac98ae2067a4b3c03d01b2259a093c41b1139045e4468127022d2b0e1f784129407) (q (ReplayFast.packedGroup 6 0x115402040fd80b600446718ce5032e04440c680fd2222169438489010d8e0194325418d831a016c0cb83f508562d843e1411182220636007903a82230444008805b032e0fd42158835004a0fd40b787d708820c2417388c482bf05bc3ce411fa0660fc41819034822b14447a14011802202ce0b784c0808344646f240118022010481980b312da2032059cce319ca227434f86ad09a21f32020c011024e40dc0209031113a1344117409988aa057a020c495206a12c42538cb91d3a06340338011206e122c7a1850d1f4a3d0c0d680d502de045408f81530ace1f747ea902300820264152873d0e7202cc8ee871f059a231c81781d7203106360089037031a129c24a8e9d206a04dc6f28f4308aa14340afc15f1221063681b9031113a23242689125031a40e47c38f430a16268c43c4011891613dc818813f1bca139409d8fa503060042117d1292066113444f850d1e85004606c803d00e61cbc39891c30c662b0c209903307da004489485050e4e3d0a0d2c1a51bc9075e50c8f86834b40cc22b903a833f40c40c1c45d207505ee0d68f4282df03ac6f280f11182408a0b6c7ab144d045e08b8896823b05bc04f40a18142109425740a39df236341228f04802b01fc00a404b8d4624a43248c3308e2129c376804b22321f74061822f0589012e24a803b009645d48cf86730501009632486b30146047409a86a3004a11c208ec57907721acc0cf816d023a0d220b6c18302f605b4412417b8af20ee432486b3010e2d342998b110d0505b60c181d7014615e41dc86490d6604440d2816b02da0b541df8215007605ea0c1c0a30af20ee4359802f083a16a4453884506c244dc20191e902f6075c373869b22c226b4885852711d204e417b828107a2060a1acc31506b1257e14282c48e07170c2f9c6e90be50b9618f82e48c6f262c50b45438a12113443c87c70c6e150a0d0c1a1012d118e8e787228877153c2c7435386a6257c102896887b7155c2c7435392be2702141c01d0dce443c1ed843b003a00bc018846312720d4c141844f03a90f6e00e910f0dce0f6c2c58220888700ac221851c85e31694363870319c20bc48948b0c9313198467388b490c7218c88c493385f2023a47fc6c711bd227e5ae870715d9023e0ff808e8fa714242888f6884b7096c1004741886e2ce2105c213041600ca369c93300e5099e34e86ab13122c1a128c25104ce379a30ace0b205e094c849448390d20eb2202c3bb0e760eb21e6ce1b2186099483f43658c8210143d28cdb0e8218542d386e30d660f34428836f0982134c47f80eb09061b4c0f28ac901f633841b2814a8da719042028cdb0c2a1e943a085a7079a1b4c35986e309a623fc3e984828eef1d24556819d0c2600fc3bb87448da7190420287a507ee1acc37185a719b61d041e684d30c2a23fc24191331986130407880eb06de227c369899113da3904831824b211526462a5874903de2ce44c88b550b322884563824d04ca37b259ccb39169e38cc1268de8969f09946554b39a1063804129902693ff413c2858f44932314242888f491992368a44fc641080a1e9435986e30b4e336c3a083cd09a6185447f84830d9218aa241c6af03d60404564440589061e342024615855a18aa0f7c9ff03de0994129902483df37fc1268de6836f0bc40f781b706be007a100c20113d207fc4c842438486227a02bc05d00ae2b4a24cc4990c2a2eea414d12b10512c6e58d844f08ba372252fcb2513071c1459d497f8e0e297a287c98312fd11f61d885a70a1e0a2c494847d11a221a41798b388bc718142cf85e28873470c3e08511096e10e465644998c2a2d3a24bc49709312d565dc8a77078e2c4a518c5111c79262e4c58a3093631c1c4d84b1b9f7e115c6e34335866a120a437c86f145b4054720824520c50b960e282e519bd0a9e1538c3e927721bc86248d5a08a387412990c48efb32cc2254177902a05dc5d6456b99361df20e0c0cf038215aa44dcb1b1fe51fde81984b720711f4e365862a85ab46e44d082c484f31f4c3fb41e383c60b5444d421f8ae2125453640018002087c2268278919f294c51683a48fbf1bd415e87de8247112420f81228b03160449d482595f600cc109849e89af1aa441284d68d2b1b4446a4055814a006402a849e8ce7233c31546518d2a1d5c238460988e2159402e873282f715e40bd43018c120c0418586730ca242325a9c42920152d0e580862a90471b2c411831d16860daa5a8c37d1659238e51984370d82238a52bc707177127f651988e393fa1fa2021c0f90085233e1b988e284b71c4c04942558e0a024a121c243119e295c6e8424384aa090c12d8de28923202c24849818a5a02a23a5c0550e9519c63388980969b021404082c4968745c41b646df819a19e231ec5ad0dbd05be31e85790dc60ecc5b4816e81971a6c06543e987d22604148803282df11fc0b74b3d80622cf259fd0b90bba411a59cc28b038919b633686fc9277160c49d48fb805e05e2276c41109d9098e62e82628b67167c47d418b8d62062a26ac3771699032618f80c886930ed41a4447d8b6611f2093c4d5024d060e0c187f692cf01844b348a18c922282131c6e304c506f616f81bc8c3b031430e40c981060322021c1ab008526264c483708903120416b4b1b9baa11447fa4b0f8822171257fc083010e) (ReplayFast.packedGroup 6 0x3bf407a874d0f1e0e3c222902e808b40cc020903507e612c47a180b1015e1d648e784750c3e1d44909803900223bf407a806700c23e9403f816f19c6339460a91e71faa01142e681dd016a3e1c05c818102161d340fe838f013a0a640598e9c817301841128fa4816b019c020903500fe004477e80f507e601142e680611f4a08940088efd008a1d4490980611f4a06040c7810b1d3a07f404e40af808240d48198f4301620fcc258803900223bf407a806700fe05bc0988cad118e14f41a690391f0e40bc8f38fd5008a02bc23a87d10b9e078440c901881670adc0ca40af82de020c3bd80411032305201ccf432066010481a80111dfa379401c80b3034a02bc3ff40b39e8640cc2828511207201843aa8fa4815f1f1c3e4912f0e6e02bc51c40b1891602ca040c4ab087e22ca03cc48d0d49018605880b92062010481a8079096606c403f811f1d3a020405a8de500c2065c8fa408181b2020205ad1b7019102c60b780b10a0a02d46f2811117e640ca088c11500f102d60378011193d02c67a180111dfa2e040588de5016a0662058d12f0e6a02c405c818d20610436041816f0596033a046c505101901e60088079039a053a03cc0792072023481980b92062113c81d40b982de130425380c880f340e40cd8078810346dc6f24079808240d4046903309620fcc03c80b90ee21d640088efd00ce01fc0b7817b24f60b2c7a180f5238e032404080cf12ea071c8178f87078a48ea064c11f1d3902e68e78041206a05bc260848b087611ca03cc08d2066010481a80111dfa14143ff80791e850236008816f00f50226572858e80f7145c26091291212163c2b88447180a1532020c0411f4a02340594079a2622e02020c0411d3a126c1b74041819205140208089026e40c40648de501a601e428b9039032244bc39a818c80f3379428281372062004477e9033182e1b4c39787c123861e1c05c8120808304dc064814500820c0c60b40418022032409b8efd00f23e1c0c381451bca40c4023804109160dba03cc0790192004477e8f4301ea287481c81bb02b60b2c18190330fee144403d8952819303240cf8e9c819304347d280c9206d0436086801102a1043681b80111dfa05bc671811107fa074481884e72252442426081ab0a0a3d0c0eb8f87021a1d3c46341d7a26e16b404381bf02b6075c338828f137d075e1fe913308660c0c043802d0032040c0808521156a217a0e8c16f0fad04460088111206640dc7a1844d207640cc1f780111dfa139c033803f00f205bc07a850d036640e40e181d1187610f405c89cd147227ec3b2888d0eb21d8418c90190c66197c0f084170c0215020e8c4e70a7e1f1a0d9cb95226221e20d5c0111dfa40dc0b784c1092a40c427383fd22660c0c1b1854f00223bf42b08f431f0e06cc3b3419f82de126c260419b81b203546f28199a36e3a7203dc0d300f506460088efd0a0a312c7a1415f80f2004477e816f01ea06ec4a98a3905961d64068921305ba3e9209bc4950165047e0088efd031203547a181ad0166122c16e86a50e7e18d40e840b580223bf40b78b810eb2484c8e582dc811b004477e849b023e3a7439e873f23ba18d40468f87016a04dc181408d81aa004477e81890356074404640b580223bf405a81c70ac2164409bc50517023d0a05ad03300223bf481c81b10169048651c8f4282230444818411f80223bf4245849b05ba3a72088c3f700a22222064c1cd002225f205acf430a2228e2053c0f5195902662a8866480f705146f24073841a04aa020c91101a61eca01ecde5122211043b792071d39004604c8111013204fc6f280412062064401e8183002100f6020903102de122c053815f1d39004604c81911e8604dc2a4889f00222d2456d892480230104818850500220fbc08f4011802202642828121027e37940209031007a036403987310c661cbc38e81910a52041c20984cb09d61f8c3f7807b20660c0c81a80b51f0e03240cc8827096632da0ccd0330a0a14a46718ce52072144c48483cb0d72179c2fb40b58e3a470c2e487430d8a144a03dc099027e37940209031007a0364039872f0e3a004409b843920720f3c2a785710e462b4481a85e908f63e1c4cb807b01f207744b34011832205bc04c813f1bca03640209031007a04dc00889230a923d0c0d691292066305c039889f0e5e144405a871d207213042458595079e071c2a78f8717b61c8c0c2903509363a720c8c1cd026e02640b78ce5027e379406c8191033e06640cd84c710b21d720cfc0412062026409f8de5007a06040cf4191808240c404c813f1bca00f40c08191033f3a740af80970e7a065e91e818da56240ea0afc16f0916123440a8851159a40d209bc639013204fc6f28041033d03f618a8b57125902660209031206e057c6f2845b0c7202645408196813340e454086d5206e0104818816f01323e942cc854306a240cc073801d1039026609b8de51e86116c285889e808305bc02d80fd206602640c6903703ae40e4284804083af063404c81978eaa08b20c6c099002215340598495031a0f8c34f8196831b02647a1813f1bca03f40c69032832f0f3c2ca81c7101d063681c903b0a22115c44f409981321524315411182763e9204cc50501fa40cc81b81111bca02cc25384951d3a026481a411180b605bc88c4041913e))))) (q (q (q (ReplayFast.packedGroup 6 0x226410c86b300c213642af82d90809018637281eb0a320222020c5710dca000c05a8643021e047410c88eb04c645a404388c30aba086439d8061080a0b6403587a3008101ae359863080c3079c05e40438e9612ba001c00304c6000c021806080d3091452740618006190c44b846f0d521e34407403d807a003a021c1750106127a001c1150166000c0218d450c861a1425e806a808702d402186e50ae2190c087825a80bf16ec4e181ff1451010e32185710dca02e408f80b3021e003423d88c3022a010c11584bd0845010e00186430ae21b9405c811f0166043c006847b1186045437e8043075a1a84355812f0b2a1fd47fc83e3189217ea021c27300831e1434240038172047c37280b30ae2190c087800d08f6230c06481c90456157406683ad0d42197419586ab016a027c08a8483253e16340e181a90a9e122c24d8495060618ec001838d00820d4436f805f026e236c3ea806101ba01a403b8f831e76010c7fe40619efe01840c28e8c80d3236c06e83e500ee01a47f38acb199501de7358e991d26399474a80f909722822034c3e5136e0a8455c896e80bf096c7b88f971f3e3cc47cd8f991cf60a8409640418292050402f40038006271c3de825500ee01a412140038082044404988d71f023fc47f18fe900063a3a049c857012601a42a941119f3a09047d940b3817204542b880b3097a03340b9811112ea13ea08ac6430ae20452059c0b9023e190c05a809f0ae212f437e8121024e076c377866f013e1b940878a6d073e0e6c05982350d9e1e0c45f40b38cde02cc3f086c707c61fd43e640b3964609e41c683531f3a3fc42be8a990165049e05c86e50ae2190c08780b50d221bdc3118279071a2c8c1a98ccc82431b942b8864314da048434c839f0ded048632180b5097a15c437e8121024e108c0988370826f235c049c093039e0802098c23109dd049e05c811f0c86311c2b880b50dca043c37e812114da0b2c25e809f0a9e122c0ed81270bf61ac434886db07c60e6c0a487f5091e165412d81310cea1ef40d781371fb637447eb8f351fb212cc2888457171904de09b82531b2504de1ab813704a6376209bc5db11ee073c52c4131a002400c7ff8dd71e76144422b898c824f1b94087812f0a6a20ac093412f86e60f8c13c41278a6a1b942a7825b1ff23e848028fdd0fea0e3424785950db6050480690151e7a3be425b85110b0e0d5c47c81cf14a10486372810f0d3e11e42ca86c90da21fd413c85fb16460d4c7fc411f8c8615c423f8297112210d40b9866c822b005c55d8500822305cc497848881db049c35a40c98dde1a6489a40b9817211fc2b8864301da0322087c6b718c503b637283a10ac21bdc35b800c819302d405c847f0ae2190c23d80c90aba02f414681f3010a1b9425e86fd15461bbc51f80ed021b1b1c31540ed817a0a340ae83090d0903263728261001a1a5c63140bd852a23cc49b40b9816a190c2b886e50172182c37b839d07320e8427d8a95101e1a7c26984df019212bc112877f085e006c02880bc819315c405a86430172182c37286f7074213ec54a880f09c2134c1cc839d075e23943e284bd014a006c11280bd817a0bb414a82ad0e3502f640786a90ae213ec37288750396033405e40b98d2e15c424484bd107e223443040b58ae20ec437286910c5502ce5a38be9039e2572058c67312fe2a7a057c6730e0a298204eced50bb63b3204cc3270dfe2cfa046cac50ab10206623844080ff3bdc78182451b1501ee94f883e80f30ebc13d82e480cf14b44fe40638cc231ac45a805d0ec501867bf8fd31fc23fac1f38f38808b01140308e4304ae405a030c26504b2377a022d08d1c12097c7f74013802600f65cc88668073307484940119e4e43b47b790d721e63f3c76590f10376166403c400f8026379400790310306004481c8045002637940308fa519c633940c8912f0e6a244474e836f095600f2008c045002600e4008851702a101160308fa500c601143aa903880c7003c818801303063792022c039225200740098de500c23e940b78ce319ca01144888e9d010200f60ca803c808b010481a84b30162003c81883f10e5e1c74239854f104d003e01c808d0026379401c80611f4a010481a80111dfa05bc81d880d1e864a4474e80d3001e117c81b807b06de40e424584b3037606440af87591f0e46cc04c400f80223bf407a903b001e004c6f289110e5e470c097853d037640bc81c87850881004e0308fa5028a459c7a19037206205bc8f38fd50332004477e80f500c6139c020903507e2011c03f848d008a106403385d1002608140874067808240d41f8848d00223bf42738047008a07ec20c404580223bf407a806309ce010481a83f1008e01fc3dd87bf0b96004c0fc810e807340cc0308fa51e8600e4022850d028a40da022c0390162004477e8f4301ea010481a903307e612c403380611f4a01fc0578759239e484c39184750c3e011481c85511f0e02cc0c0818f1d3a00fc04b80d7013a1734811829d03ba09d44799018816701847d281bf0376004477e80f5008240d4258807f028a40dc0d990310fba0394086902311a63a72022cf43016202bc3ac92132366011405c8181016a02cc7c340b5830201847d280111dfa020c0c780ed1d3a408c01f80d7012d02ce0308fa5038605bc44690190022) (ReplayFast.packedGroup 6 0x7420f1d1e710c50786590848083bb223c44187071175075e2ed909e83a73174324820b051200ca0e8c8d111f60ea20e6d2850591038e37880e30de22b4c14d80c3100d072e8b78280837f137419486730d2a0a040dc41bd833206fc0de87d321dd06fe5188da2837b094c541859a8333438482782531c5d0276282837f0b060662049c093013a35c41298e8a813b097c04e40458e561fc402241bb8186131a073c0e70eae30da0dac20508220cdc3cc879b0cfa1c0a0d8c70f17b106ae5df8a9717462dec265852d06ee2ca20d4c95502122e8a08ac115128d06964e9810911f9067e3838b1483370a0c51a41998afe25120cbc29d03c50656149821b134906461da82110685063e5018b3c824f049c31e418d8b3e1354102860515c50616190800e830704240b1c2050676058c2f9879a82ff08145b540d996360362039c073165d03f61ba80fc814315e4050417b86fa24ca082c6730705009e013810482eb0504281417395fe21aa090c6e70b4a1acc3248afb01661b3428e8325088503e637186e50506121a031c6410242199c07c841f00c5055e30a82511c3e093c823414f91c22b7a09bcb3114d104c63ed8b748073192408f80390cce27dc60288b50fea0fd417840b5829e295201cc13715ae00e41c68b4b016a04c436086c314ed04c62b1813116960da457d823b02ae0f640ba81730c1a2cfa0bac6890d7a1e8445b41738c1a17820abc56302622d2c47b860d07b242e20a7c707151d04c65a58a63113e2d9c36188b70f421e5435e9255099607dc41985fe816b192405a87a5188a31dc10985a9077a0cf40ad83b111a102d601c838d1696203456b8039016a0e3205bc5a3015102d620483bd169600e457d823b0c921acc19e83b1072e04c444b8157106622b42ce86ab0bfe14a40a48141028e27241d383db016e05bc0a7817314c629dc306816504061c344dc82af016905ce18a83c716da26045dc416f950e2f8c1e38b24816f21f40b787e90fda1a4c38c80b7150e244c59240b7829e244c1998a89151e298c53b86870c1a02da098c6b3067a0e5c1d88409077a2bec32481f7042604c40ad89c911a20ea418986a1083e0f6c2ff802110fa05bc45587ec82df0cf466291410942228c49e414f94aa04b65778657162500e657d823b0c92003c591812d07c61a8434e86c9112e11c40a78651017200e419e815f9392056e1558b5a81730f641d8887b155202e20a7cafb02620f6419e8757007300e409bcaa717c504c62d38c5d05ae2b2423e832c825b2a3411482c0824f1b3c3f9866b0b5a1b8c358878906a2253c1f1835f0a2904864fb8a0305e1047e33982e914aa0df44e840d787620c144af4047840e168418b827724aa287c29187990f26011c0bf86dd244e0aa413e86250c520e4c06b8187091a0b7c25a81b52401023e1bb808e823b280c412400581d6479c0024115821217fa088c20505f216fc136410f8716302207cc2f118d50376102849081b33f147e084511b9d034e70d825320850326269884c817b02f425984bb21b902f686c84b521cd02e63b48684816b02d406c80d31d1102d605a9015048a13bc83140b5907202d428880f51d8a3f14806818903a61e043b987210f6d02d679e824509de3d2a059c7910ac902761238d7281273a5c75382451af901f618e884080ef29c45038559135501d62f784150e82162a030c637079a010444f40438dce043a020c04108be115485c404196b2387a00ad0931f223eec835907d136e3ae2002c34f027a0b42001c0b50c8615c4372854f0916043c001811d0432069c35988eb04c6010457f800d1062212423c8043113205cc1d0839f07361a7c26c840900ba21ac1198b2b0eae077425e916701ca1bf40ed82cb000a1a0400a8b38806f420c829824b1c65008629486db0a49005603e803700420054845824b1c81005625b80151eae092c6d340219e0a418c7a584b7004100de4f6807d006e018422b889f04ca2802030c4b71b0a00846ca403780fa094c01b824d1b3100de25b801580420672002c69f0cf632c4097871b0db614a400280151e3e3c6c7918f2514163c2a00ac0151e4e363c1298f06802b005401b8eff1946362201bc511113e00dc6c284571e0900de2ee8075177a3c543108f08802b3b3c7668ed1013a01d2002c07d00c2001400a84bb006e00847a58f3f14163d1a010c0f5004100de7d3904d207e407475086210dfe06244ac40218376144465689530eb2118c3f5401598523aa46f9905d1e9a415401b80f50029001661480050042024c07a8077217e3af471090bb006e005203bc0f50ef201dc3ac8fc908c63f1a049c2531b5101de1ab806d04a635fa010cecb21923dbc03b8fce800b00140108f531f6241c403b8eb2804312ec2ec80751f5a3d3c8368ead01260fcc0104005800a176403a80931416094c70c409384a6385a03ac6ff152e25545d18a2b06aa2d7a002cc29107200147628f65217201dc7e2400580fa177403a80050fd501d625d81bd0caa250c85e807508ed01860308093017202f40598ec71ed6431403b8fca817b42dc7e18f6300ee3b0a05ccfcd1eda431c03b8ec88167282c1298e3881273d44758906f1f5e01de1ab806c80c3418c82c90652042282c8284041800602d437285710c86043c08e821911d60104021805d042e0894210927d22ce)) (q (ReplayFast.packedGroup 6 0x2afa096ca4d130a277c0478aa08253247c1ca897102f6273a092cac114ce2ddc1ca8af482272e14342410585fa1f7423740ff8a961b6a063d04b0e2a37c203ec6b308d101ce89f89c5065d011e0ee8046805f07743e5402b83ba0b6a002c7fb000a0e8c00282b0802b08442374005870a0014339802b025a15ac1408015005e0d0402c8125018e01cc03e83dd01fe208c2a640ff863a1adc404827f03ca041413786cc818f044c0928059063a1adc06389030586208c13f854c80fb049402c807307ba45b44ba8823133a153433481e501fd01ce1b38a23145d00be18880050ce600ac096856b135e00bc26d8add232a0d9c511813a805f04b464f4015825a001418e83430de62c042378005005619cc18e8343076a226c1a780150bf6288c8b687b504b224c200ad09d0252428a002c31d0d6e0e14039869b000a00541ee916d005e0d14507811300fa10a464e84a50ded01f65b084c0805f001400a916d03c60e1403986cf0d961a7418883b50f1600bc1a0814b15ba4652017c3850ce61ee42fd8e131ff2095c83e4015a2ce00bc37a80730d9e0e141b38a53000a1b2c368869d0d3e0c4433980e500fa04ec0a5812500b6044c1a086eb0f7224e411c85fb11160b8c00a413b862204ec1678add145d01f61da86f314a60e143398151024a0d0437587b904721f6427785fb05c60c044dd88a90a5d00be1c28367000a01cc36786cb06220c741a18345145e291c06688dd01ca2b741c2836714a619cc00a8b230c1a0b02002c0730d9e0e1418e83af005e00144678366800b01cc36586d10d3e00141ea83d3070a1624218802b10060b644ce8152805f00c40174073870a0c7435b836b06da0f7403986e7075e0d3c1fd81e5114901ce1b58385063a0db417783dd0d6e19cc8b6919503c6052c140812500b61dfc08983fb16c210aa017c02d003610c41d78385062216244d78073085d00ae35b807d0802007418e802b00620ff40bc803b0e6600bc1ff816082f301f420083ff003a00bc0158031063a1adc339838503961ccc0b0c2c306d101f61c28cd5063a1adc3399129225604b414081bf00fa0f740b0916d0c9e26bc46680590d521ea40f2836c82c3058489591290ce604b4140807d07ba1adc18e85eb046a06e428d81c104590586894831d135104b607581e2824710441028067036a1a2c34685c3168213b208fc4d7024613f2082c6ab0b5e265c1a240af961214dc592406b89b201aa040c081076a2cbc1048a3c81030ed41078a2480cf276c31580af06e6058435086e100ce04fc8f4834680cf0dcc60281610d920da4057810f02f219cc033844101021bcc1904067815e047c03383790ce60dcc3f8876f020a01e40588157025a162a03cc3d90b6201e2096c6730fe202bc08f806706e602c40ab84150bde04b41e1417980ce0de408f8b0482c3047c5858373180a019c1bc8a5f06e60f442a4806706f22b6403380af021e0de42ef8067085a04b645e8663146502be03380af023e0dec1bc867306e627a44f889df13e61ac46028a5d0d7e27ac4f282290b3e10dc45e85b3102e206c4b0880b0fca1cb432285bd13c228cc4f1854b0aea20b41b483d913b20c6c1e4889306ba141c85a411f8c56190403383790ce60dcc6028a5d188e0da40828705025a2c92082caf91676195c58c406780ce19cc09b40b1869e065466f40678ce602bc03389d700ce02c40b0867306e62a745308c05152e1834082864111be297442a8c470ca21a7453d897718ee10dc08f41058ce602c40338a8f021e29cc29b8373180a2a5c5498a5d081e238c53d4067816205843398373020a043c3828a8b0bfe29546028a870c1a1aec0bc8a8514ba103c53b88f700cd05e61b98c050ce6190446f8a5d10aa311c328869d11ee25cc63b811fa0a60be412790830fba38ca082c0af0a3e047a058c0b10e020414058410f8a96043c092869f0d4213f437a890482c319cc3878710815f05841bb837d015d0586198811e82b3133c47841458e0a2a4a098c0ad0e0a064a07bc0bf018e0c3a07acafb0c8207d460c83050d090376114860d01ba081413540a787161b8204bc3b50716061204acaa5110e0a8c7f4406d80da092c132906080db29fc844403581d607748db8eb92232479c3eb804d1ff242747888035215601b485184b7014e1cf404b90a9028a3d6441c8fbb01ea144406a80950e8a254c83e829d05960c2204bc1b31eb101b688c801d148500d688c804d0fae479c7fc801d0032005c00d91b700da00d41a58097214644a428b912b14ba151c854846b1236081429c4097a3ce46dc3eb911900320074026806d006a0d2c788909d1ff2349c04b90a9028a1db40ac857904e2124c0e386f322be158425740978a52139c226896513ea07fc102899b188a04c2036cf11213a3ae40c08a45030e05140e18f9121523d640bc83e10a9e155c853848d00da428c226850d131901b63089128806b446400e80351486428a01ad119009a3c443eb909d006a006400b801b236e3ae41f781f31f7603540368f91038e05e41f0854f214e12c424681a108e501b60ee91b71d72446400d80170fae42740268f1103e63eec06a83ef23ce3fe401a80f70eda3d64245806d012e0d3439c816103be424c60d800e83e705141b790a908361862053d1dd014e3d620f5c2b519a107468c081790032) (q (ReplayFast.packedGroup 6 0xf6402580f880bb192402e80cb01fd01763248baf09ea0d4401c8b1d0aca02cc00f916709f215140738afb09de1b6c365805d01ca03d41ec8c27160620540e889950c921594108801f07b2163c53c88d512c60274054405d8c92309c59084e5053a074c27f80f305260acc5818776803f19242b282110d660e5c05c801f0aea15bc0f040398c9200e406d80b880732ebc01c8b01169619245d0802507b20d9404588eb01360172030c3d900c207ba036c0d3218501862b6852b0e0a01b40d180ad1c7a15446dc405d95f619241a884ef07b2163c01280b3175e159400a91670ec6017441d829300c210542b6852b0379026e580802507b20d940458baf00722d2c3248565042202cc57d86b300c6459c21584ef176a1b6402e883b0526110202ecbaf22ce0f6401286490aca03d40a7830500ba17bc0c2403991021e5a00ac649016e02e400a85650422026a00ac0b7017219242d380f5007230341da8211022e00540728c0a80731a741f180b7017200e2019c5a90b4e2bec324820b0066015c2374039871200e2062c649076a00541c884ad181502e63598397017202ee34e85a707c60e2c00f40b98c9215945d78211003e058424e82d6816f192408c8b21016e1b9c1d8801f184e21cc2d38480816f046404d40a986622b64389809b960200e203ec01f0ac6247c4bc406b84c22ccc1e0403b803e2bec32486b300fa01ac06280cd0392026c2c68b3700762d2c13c80a91646210c1c68237001e424c05b85a50166147205bc6df0582176484a40a98d6618243c185a50471026e01086b30b1e1b9448a85f480d7165403e809b0b261b94035409b803e01f43248afb0c561b241f184ef0fea0dc44d087a30d09008632486f512da0084619846f0d520242010c96d0c920ae434280210b4a29f2010c96d0dea2ebc3c6808912da00841098afb1422163a03ec07d12da1aac35686f5175e02463c68088804325b4010407d92da1d542c788b10c921aac5d786a10d4e02443eb8153029613dc03e8ba10a9902463558baf0d421a9c00f86b30c560e2436d854b122a01ca010c0c50b29007e00f896d0b1e000c2fa401f95f61acc3248021064a007c37380910c1216942d486a92256213a010c01f004227dc61986a90d3a16a489585268043007c1d886e70c92026c05d812100420a14054818f029e189a054c0bb04260ec4324886901722342010c01f013602ec090864902b6007c10983b115f6192435981c500421ab435086ab1642063c5d787630a4d026e10983b115f61acc18282ab038a1ab435086ab175e00841fa85268043071435586a10f52026c468401f8c92064c2b28baf003e008459586a10d8e1b3c1c683b115521da4032d167088100860c9801f175e10243248565016600341d886e715f60a7432881031646035c4a8815f1642063c03288d902b6459c0a783a5060a0c4c35083e30db604bc0108141028e02a405b805d025a1874417402b8452089c09b8a4110720494015813b1e2e3ef406a802e824b3ccc7b28ed50bca10dc0c488f8805729040158d8d1afa20046e7402b907201c4015802f23ba3bbc3868132816f284c05783eb030a05a455e8a408153284c5918065001a02a4057818107d606140b48c5b016e04947528acf1bdd04961298d7b1b4a313c6c540b7a0a2094c71840a9942607dc306889f026e08a405b80a91f4e3bfc6f487f91d4102a62eb85d5024a1c1c0548a0c80cb09e41c6854d00ca0b0400781d72151057e1d88649016615940ad88d081af040c324819301662ebc2b285b102be05ac1ef929101ad05ae06288690171057e2d8818f0981040e0c98baf02be040c1fc855b0c55040e1ea8325012219240598baf0aca0ec437386b30416067c1d5816b020603ec0be8179060e0394162419f8c92056c2b2415f864a19240c9815f0ac9007e1d88afb003e08ec19288ce803f19240598baf07622bec0cf8c1b03da0e9446883f5003d067e324856523d22ebc3738afb0d66024419286cf1216119443289010206059c8cf8c0513a9065e0a8858301b3036451541958c1a028a0c9c5a507621aac43d8aa90c921acc1cb8685105e1da423784a3102905e68f3889481a30ec456e80d103b60a9c1ea83a6809f0bb402741618c92169c14589b282a3067c5df40af8e1607dc0a885ff13d62c540578a59067224720a8cad70e0e03660d481aa80bb02f402e8a130c8204140c28c47030203642c583b31146071466f80230d42085c36d829d026e2d2c1e78229104e3a942cb8dee81b31904082860d03aa05e42bc8804817b1904082818502c2311c237847114261a8c355869d0b560f8c36d8151028e1bd42bc8573169630a41d283650b1e162c20a85ef01b210dc3068681170a06bc7198999017a2434829819720e9061e29d8b3e830b05843208c47169606142b9858f11aa05a4413860d167e1a043ba4185844205e62618b8482c344ac501880482a3190435984c30dee044c1db82ff10e2085a09dcebb1d3e094c6bb412d87621b9c2bd8c66825343142cc8fbc811b023452c8713150d023636281290e2617fc56b89bd011a4502094c9eb02520d6203bc7950fca450403b40b78cae2bd405b8aea825308a418a8af3162a264c5848ca7106d023e0aa808e824b1b0418a81d90f321e4c349879f06b5023e092812d025229944fc899f011e) (ReplayFast.packedGroup 6 0x3be480b82d30972051c7d08f3d10a206b411b834d005d023e216808d08aa081430b9012811b10b41028617081a021c806808b901a402a043c205085a185c206848b0b7218ac2a28b52810b1bc457440838aaa06da03fc555092d01f62aa87cc80ef155409a40738aaa0e5a036c81f097d01ae303842c80cb15542494063881a10b2030c5550235017611480fc80af185c21640278b6a00b4148832b004e097455940558b6a00b400d863f07d20eea025c5dd058100fe22a842c8077115c2164039834a29ba019c40f085900ae04280870f61009e1958948804b052401a4023954a025414f8eb4803f43ac87785511f290056315800d803e00140128015001a0ab4320802316961652012c00d0c82018c1a885171169007e580800d0c820ab400f80250d3e1a7436484710bfa0242012c00d055a005432083e30db626243fa85950047033436f8112803f449c3d3858e801b2c040068015253e19044bd8b4b00c6311c1b4802505fe044c17080670046007c1c58cdf007a17ba00fc015001a2d2c0318641188e0da401282ff100a008c013801f082a17bc19e88470cae31b42c18a9b14c2292c0bd89d6803f005432081e9001a4a7c4bd8b4b00c6311c1b4802505fe201408982e10046009c078810514d6027c00183ad15ba01542f880fb034e024c32c802b003e05a40c481948057003400a86411696018c0128805000629ac078809f00aa07a494f897b05fe044c170810515ba311c2f881a70cb2024c1d680fb00460da4636807f02de06243828954804f162c001870b104e31b2011c00d002a19045a58063004a201417f80230a9614a41b4929f12f6041462382f502ae23541c58027104e000c01584710d52023c035402b811e087a013c06710da1dd4204818702a201dc3d0808c804b003400a85a70909008e00680150db61a74242800d002a4a7c5a58641115a1b841c586db0d3a02cc93e821708e21a840318369020a311c4bd8a6b05fe1e34010880500462bdc2c584210ada0cf429b8198804722b48b4802309060e9437a802a804318dc0a8818714e9007e04e837f0b022502006c6410d0a2c040b68021003e0054320868516022d2c031823f02da07a40128027013e1e8c36f876b001a21ec37a84c100aa000c25785f122ce069c0b2402b915a1b6c0d3869f190d009e00a86410d0a2c045a58063004a17b43d2821508fe0d942d884c0804b057431687fc803f007c3208685160205b4010c8df07161a740328470803f2c045a5806316020f64320868502da2d2c1b48021004a125400f402587b211bc8f4807503dd007e00a86410d0a2c041ec8021097a007c0cd88eb07762d2c1b4816d0142446403a8b0107b21904342816d03dd008600a86410d0a0d9442887fd0cf1007e58083d90c82008400f84a318e612f4254846f0d3a0f8c36d86410d0a2c041ec816d23ce00e200fc01506ca007a010c6f5002a19045d08579050e007e3fe814e802b1acc013801f002a1a8c34e85a70b4a130c09a83e301ea0e24012881510a2171c1eb80bd029d005600a801f0b4e0084013803f0f5a03d435186490d0a22842e387df122e23aa00ac01f0d3a1b6c1f1814116022d2c2d386a3004e03d401f80c5007616a42d2912b006605240108afb0c9213bc00a868107b200ac395804b127631b42f7404b87b2258c41381970c1a061c0518467021215b2015cb01004e007c34e85a70d4603d436d83e3028e00fc062803b0d020f645a58033028200843d685a90b4a44ac0a48afb0c9213bc14e85c7015e0aec6368c07104e12cc306802b018d00fe01f8041860e130201fc01f0d3a1b6c1f180270c92052457d85a509de05944908b01102a21441eb803e8067007c34e80fe804f02ec00f40258c9211bc57d83b9004a2aac02b8b1e8043007c35186490b4e1acc213802111d6245461380b9004e2bec324846f00ae038a013c649084e008400f86a30d6624542d38c27017203d449a86810d3a1b6c1f18149060a0dcc57d85a509de1aa400a81f70422171c01d807d00d6020c0aa8b450066099c0b887f50e5202bc6368713004e10542c586570b062982013c86d18ae277a010c427003e1a8c57d86490b4a13bc34e83e30db6169c35586a90d661bd41d8802115fe11e419a878d0292126c08e875b18460ae4013803f87c61b6c580803982ea119c0f7401f95f619243598565175e02cc00f80390dea25b41dc82b9009600fc041804102e628440808479142a1e3424a82eb06c901063428565042a46042b48b01019a018c33c403f809619242b2803905721a145d7916712da203415e83b90dea1bb400f8211081202cc00a8afb053a017410a856900c22c040b6803f1912047c020403f8d0a15940fb816d00c600fc58e88e0807f018c29480670d6611040ba8b390c261b640a3814106461abc3a4819d099a0c4c197803f0e8a1fb4079873d0e321c84199810a80c3459c3428067081215940fb86b30d3e1ab444084f30db60f8c2718b010a52051c079816d0eee05d43a48613033a13343a2803f0fda1cf438c8721021649540ec88f480bb2bfc4c3404b80720ab4010404187b2459c406858f042a018420a889f008201b201ccb010c922ebc2b28211003e00e402e804b0dca1acc48a86e501660324457913f085601cc0c581768097017401c8baf166a1924580801f0eba)))) (q (q (ReplayFast.packedGroup 6 0x2f8c2648aae809f18ac02c80b31772012456b89db001a2f7c2a589dd06a22a3c5f1817f0156013c11488170bc50166315804915ae2d444ed800d17be17fc0198059040a060c4a5806117122c3c40888130dd21c640ec8333151e1a34365838913de13a202cc62b13b600345ef85ff0066012456b85630c5600345ef8b2d0a1e01a45f1812717c9014e00080b30eae2212026c7070e490126315838b0009010e37d8ad4807b019c019816280770c5c18a8a4a806b00cc3f3402380ca01b200cc03d0c55001600280670c56301401180190006382c01a908f0142424a01ac019004600d48889090806b008c00c80031c1600ec849402794ba18aa011c01707b10066002862b180a18ac0018019004e003400b80670bde008c07b830b222a020410888ef012e0fd401a40238c56005c19e810f0ada000c04d801900ce010c11181ed0642337411e823b012e0edc061801b108e029401140438c56019c00782490496152457b836920f10076602862a8033009c00e88ef032230344e58018803b18ac013800d002e019c1858847003a37f200cc62b0032009e3158017004e30142f740278c56297431580171096043c20a86c1067a02742e98af70b3e015c2b68033099613a43f4867d0cfe1a4c2e080a7048a178a00ec2fb05f20122001c62b0006279a00bc62b0716005c00e83af0dce010c1f1807f080e18ac18f83af07160d0c4d78059002e01342188005147a1d1c0f380271042337c06182f300de0262021c017094a128c02140178c560c7c1d7838b068626bc02c86e7000a12fc428800d11fe071400b821b03d6053c3ae404da2aa18aa00ec62b071618ac52e862b063e00743638368803b1b9c03e4017863e0ebc1a1800500f202c2000c62b0db61a7c02680170002276c006810f0aee15d43af821d00390146302884a809b18ac36d86cb021e276c00682190d8e1bc46238575009a21445c28164803b2c0c00e404d800618aa022cad70e0a1c1c592818d14a9007600080e50dea1bc4164800109f21f740a6400188921bd4378889d089630e400b8053003a00ac00084c5039a0cfc16440018c5600ac00e805301261bd437880b300020d4421d804d011e1ebc34086db01061b2c0188b3d027219640228051016e21ba028cb0b0c0a232c51685990df22b5c0c68a8e809b043c315402b8dc218aa00ec62b0033003425f4017802e112c026801c802f2b842bb801b002e006401584f900a22c0c0a6401d8c56007402d8351010501c60438070805f00bc04d8cc4816f05442c28af081671514315400984320022057ce41124e36f2035c62b00d6023636380fe80e3024c038406b80d6028c046406b80d600f60518057007901ae035846d0146015c5f540998b62131a035c67b00d6026425f8421036102b6043809309f902a605180571521029e230842c8147183421640a188ba10b204ec5310859026e29b842c8133183c21640958ae604c2049c56f026101ee372813080d3019c3e7405f80ce0a0201ac06700d100ae2ba80ec802700ac1f4400380ce2d2c02f803500be2c040018ba70d0203ac009814923ce303a009c01316962b640008b01001a26c43838bbb121e29ea027c4370859012e861850d1ec1004e001805f16022e9c42d8001001a03ac21691e7014e10dc32b860d0c364032001c0eb1602017c02780130dc204f48b386db0d3e112c3508b4b10b60004006842d22320064037804b0126130432180030d0a4a7c03d85f080df1ed41c0401390b603ac0a491191436004a02fc35102923012027cb4b0069012e04d90c321721134859403582a210b442d80011602459c00680eb00de44648f3801b047600d40a4838b007a185c02585310e0a017c809404b95ae26f40888b24807b003433d804a806b00d400788b9048e113c7fa40019696459c58080010292301442d8645188e03ac8f3804f076246dc1648681007a000c260403d879e019c01e8169085a0094850844f21350006027807307621b9c3228b0122ce0034075806f06a21b6c370885b188e1a7c350869d06e604f4225876d00ee000c03f84a901a20c3421691e7014e0b5c163887b000202740b48ed3002214c487790df089e434a008c11515ad000656c8151012a31b400084991032180c50280110132073c5dc409d98da10dc4da8c4d13fe142c2ec90e0810b1c1406c404f9602459c00680eb2232479c8db8b4b0036005c00c801d009a44a4027868101d202740338084813b1df404e40858bf20f640128149010a27342f7409d81d217e45a583d901d61b840498143085a026c86190b31e2e139c85c85f90042027448384c0813b10b45e080010645026e229845914750216216802502924244227908e809f19143428085057e0bb4573804f019e12bc40a409591f223b406e893e812710b420a8af70ada32a4425404b90a6012a048c71315b1023e3228876811b2c8c160408b8c0610b2043c4d30261020e414842c80e311e4098404b97b200345f0402f881610b2005cc69026100262168617040a1034004900b22ce3772004c205085a185c245840d0b8a021c045867d107a204c38c871700ce16e404684550dae023c00482690446402c7f684290a96002c80b85f9009500260478205085a185c2068067011a01c4004806f0916021c04585b905ea3fe4805816508521d7c27884f70106) (ReplayFast.packedGroup 5 0x1fc006800501bd003600085ff005e1fa434788e712550026582800915ad001e4c1800380060204585400380062d0c003800d14c21c4c05a400d8ba60112003cad70066022c2cf82050045001603d8004800717fc000c063000e000402c8a49003d0006007804900060054009800100e60032009c05900a5003602c801904b6086402d400180b20002003c69f00b201ba001cb43002e001c008802b07b202cc02c8003002602b4029800d0121005e00b87050055005e00b80811095005e0248017007616e40038049002e02cc20a80110bde1b0402c801300a202b41028158800f0164037810d00a6000434f844900560f64059800700d600b420a8af7013a4382016c129218500ae19e80b30056295c56c402b87b2016401540078b2a001c044402b800201bc34f810d0892014c035802a801b10ec0068e1d218200fc85b402b809642e2014cad70c7a1c1c51b8a5b00ae01a2011c85d0045009e0338046804b019c0c1402380ce0762010c0670c990076033887c8037019c4a640038286000a009c13900050046001814700c1003e25f84c700b202fc009841a80072d0c0014005812a01f2001c01d0006003c25f80150b6e0014008821900821102008c003001e16dc3b7400f8022003c2bc800300be190c03e8c47000a005410c80030edd004600780030036017c03b830b0881003e01580590056003c00a801d002204fc3298441003706ec11e4011801e005458b89e70295003e033801d004e003c00885ff005614a40108315003618bc01a80288037054400d80a3007a2eea00dcad900ba0542008c02b0a5200142ff80a915ae00f4011400f803a041c00d800f004e00ac00280110bfe00e40548033004a42745cb876e802308a40428010803708f411d80c315ba006c4ab4023804600a654280431765008e0a2862f012100860028ad6803f000427e4017809a25ac4f9401381d6007c00a84bf00c2030c00f80150cee2bec00d8029005a20d4010801701de191c009809f0256053200fc0610062020c3af838701661254060859500e2030c01486fd0cee129403580f10036008443480170dce44ac01680790ea6008c2d880551792059c057801f007e00da010c0610182030c01880290106008400a86fd0ebd008603080c30cee01b4078916d006244ac0608079047a165403a8020801b15fc2c2800c810300544ed407f824e18aa03ec65b0c5501e6612862a80df1b6c315406d934e18aa031c08d0c5501861a8862a80b7404c6ee803f201901662a5862a809f1c4c006c62b13b600345ef80570c56276c0068bdf00922b5c02c804f0812018c5c485750a9627741a88449151e)) (q (ReplayFast.packedGroup 2 0xa2001c00314bd001625f8001160a17fc019800315ae001c5928afd00c201fc2948b270012002c48c800501c23312005c001001a17fa004c001164e000c592801110fe17fc56b898f040e006c00e81f1020e009c48c800b0ac5001e4ad8b05001200042ff8ad7000e00360848122800f00042ff8033000e) (q (ReplayFast.packedGroup 1 0x2040008707009d00060008ad70bfe2c14001803300ae00943de400380020014582806500062b5c4ed807f040a17fc019805700422adc5588c3d1686) (ReplayFast.packedGroup 0 0x92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32913 : (runProg 6 (evenMask 217) (s32913,get4 s32913 0) p32913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h75 h76 h84 h96 h100 h103 h104 h112 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s32913 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,Z7533,(R u1 Z4 1)⟩,⟨(R u20 Z877 20),(R Z5372 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u65 Z1701 65),(R Z5872 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z6832,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4442 u96 96) u112 112),(R Z7703 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z5484,Z1047,Z1047⟩,⟨(R Z1919 u103 103),(R Z6212 u75 75),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u104 Z2914 104),Z6938,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z430 65),Z4962,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1200 20),(R Z5606 u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2187,Z6468,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7103,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z652,Z5233,Z652,Z652⟩,⟨(R u20 Z1409 20),(R (R Z5707 u100 100) u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2404,Z6732,Z2404,Z2404⟩,⟨Z3517,Z7310,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,Z7575,(R u65 Z25 65)⟩,⟨(R Z916 u84 84),(R Z5401 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1755,Z6004,Z1755,Z1755⟩,⟨Z2735,Z6855,Z2735,Z2735⟩⟩,⟨⟨Z291,Z4592,Z7751,Z291⟩,⟨Z1079,(R (R Z5509 u96 96) u100 100),Z1079,Z1079⟩,⟨Z1959,Z6280,Z1959,Z1959⟩,⟨(R u121 Z2957 121),Z6964,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4988 u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1270 121),(R (R Z5631 u96 96) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2238 u75 75),Z6544,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3323,Z7167,Z3323,Z3323⟩⟩,⟨⟨Z701,(R Z5256 u100 100),Z701,Z701⟩,⟨Z1481,(R Z5778 u127 127),Z1481,Z1481⟩,⟨(R u57 Z2512 57),(R Z6758 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R Z7409 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7599,(R u1 Z41 1)⟩,⟨(R u20 Z971 20),(R Z5424 u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1791,Z6068,Z1791,Z1791⟩,⟨(R u126 Z2809 126),(R Z6881 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4692 u127 127),Z7791,(R u71 Z320 71)⟩,⟨Z1124,(R Z5528 u100 100),Z1124,Z1124⟩,⟨(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112),(R Z6342 u116 116),(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112)⟩,⟨(R u57 Z3032 57),Z7013,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z5028 u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1331,(R (R Z5649 u96 96) u127 127),Z1331,Z1331⟩,⟨(R Z2266 u12 12),Z6614,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3378,(R Z7216 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z739 71),Z5301,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1555,(R Z5815 u127 127),Z1555,Z1555⟩,⟨(R Z2584 u58 58),Z6780,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3642,(R Z7466 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4340,(R Z7628 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z987 20),(R (R Z5442 u96 96) u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1842,Z6136,Z1842,Z1842⟩,⟨Z2840,(R Z6899 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z362 71),Z4933,(R Z7828 u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5580 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6408,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7064,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z620,(R Z5195 u96 96),Z620,Z620⟩,⟨Z1372,(R Z5683 u100 100),Z1372,Z1372⟩,⟨Z2336,(R Z6704 u116 116),Z2336,Z2336⟩,⟨Z3430,(R (R Z7263 u75 75) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),(R Z5341 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1605 u127 127),(R Z5844 u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2635,Z6806,Z2635,Z2635⟩,⟨Z3679,Z7501,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,Z7543,(R u1 Z11 1)⟩,⟨Z895,Z5378,Z895,Z895⟩,⟨Z1712,Z5960,Z1712,Z1712⟩,⟨(R u20 Z2673 20),Z6838,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z247,(R Z4456 u96 96),(R Z7728 u116 116),Z247⟩,⟨Z1056,(R Z5490 u112 112),Z1056,Z1056⟩,⟨(R Z1923 u103 103),(R (R Z6228 u75 75) u116 116),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u57 Z2945 57),(R Z6944 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,Z4968,Z459,Z459⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5612 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2194,(R Z6488 u116 116),Z2194,Z2194⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7109,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z663,(R Z5237 u96 96),Z663,Z663⟩,⟨(R u76 Z1430 76),(R (R Z5737 u112 112) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2425,Z6741,Z2425,Z2425⟩,⟨Z3524,Z7323,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z7584,(R u65 Z29 65)⟩,⟨(R u20 Z926 20),(R Z5407 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1759 u100 100),(R Z6024 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6860,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R Z4620 u127 127),(R Z7764 u116 116),Z296⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5513 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1965 104),Z6296,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2961 121),Z6970,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z486,(R Z4998 u100 100),Z486,Z486⟩,⟨(R u121 Z1277 121),(R (R Z5635 u96 96) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R Z6564 u116 116),Z2242,Z2242⟩,⟨Z3327,(R Z7174 u75 75),Z3327,Z3327⟩⟩,⟨⟨Z705,Z5268,Z705,Z705⟩,⟨Z1497,Z5790,Z1497,Z1497⟩,⟨(R u121 Z2541 121),(R Z6763 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7420,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4076 u100 100),Z7604,(R u1 Z45 1)⟩,⟨(R u20 Z975 20),Z5429,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6092,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u126 Z2816 126),Z6886,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4706 u127 127),(R Z7796 u116 116),(R u71 Z327 71)⟩,⟨Z1128,(R Z5550 u127 127),Z1128,Z1128⟩,⟨Z2083,Z6356,Z2083,Z2083⟩,⟨(R u121 Z3047 121),Z7035,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5038 u112 112),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1339,(R (R Z5656 u100 100) u112 112),Z1339,Z1339⟩,⟨(R u76 Z2278 76),Z6632,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3386,(R Z7223 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),Z5310,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,(R (R Z5822 u112 112) u127 127),Z1566,Z1566⟩,⟨(R Z2607 u116 116),Z6786,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3651,Z7478,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4364,Z7633,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z992 20),(R (R Z5453 u100 100) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1876,Z6160,Z1876,Z1876⟩,⟨Z2850,(R (R Z6915 u75 75) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z366 71),(R Z4939 u96 96),(R Z7832 u116 116),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z5587 u96 96) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6420,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z7074,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z629,Z5206,Z629,Z629⟩,⟨Z1389,(R (R Z5689 u100 100) u112 112),Z1389,Z1389⟩,⟨Z2345,Z6713,Z2345,Z2345⟩,⟨Z3446,(R (R Z7288 u75 75) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),(R Z5346 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1616 64),(R (R Z5852 u112 112) u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2652,Z6811,Z2652,Z2652⟩,⟨Z3712,Z7512,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R Z7555 u116 116),(R u1 Z16 1)⟩,⟨Z908,(R Z5383 u112 112),Z908,Z908⟩,⟨Z1729,Z5972,Z1729,Z1729⟩,⟨(R u20 Z2679 20),Z6844,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z265,(R (R Z4468 u96 96) u127 127),Z7734,Z265⟩,⟨Z1067,Z5494,Z1067,Z1067⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6244,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6951,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4979 u96 96) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5617 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2207,Z6504,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7135 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z683,(R Z5241 u96 96),Z683,Z683⟩,⟨Z1461,(R Z5752 u127 127),Z1461,Z1461⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6748 u75 75),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3550,(R Z7360 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,Z7589,(R u65 Z33 65)⟩,⟨Z954,Z5415,Z954,Z954⟩,⟨Z1763,(R Z6036 u75 75),Z1763,Z1763⟩,⟨Z2767,Z6866,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z305 7),Z4644,Z7772,(R u7 Z305 7)⟩,⟨Z1107,(R Z5517 u96 96),Z1107,Z1107⟩,⟨(R u7 Z1990 7),Z6308,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6979,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z517 u12 12),Z5012,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1288,(R Z5639 u96 96),Z1288,Z1288⟩,⟨Z2247,Z6580,Z2247,Z2247⟩,⟨Z3352,(R Z7188 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z5284 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1535 126),(R Z5795 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),Z6768,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,(R Z7432 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4224,Z7615,(R u65 Z65 65)⟩,⟨(R u20 Z979 20),(R Z5434 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1822,(R Z6104 u75 75),Z1822,Z1822⟩,⟨Z2826,Z6890,Z2826,Z2826⟩⟩,⟨⟨Z334,(R Z4718 u127 127),(R Z7806 u116 116),Z334⟩,⟨(R u7 Z1137 7),Z5561,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),Z6368,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),(R Z7046 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z5046 u127 127),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1347,(R Z5666 u100 100),Z1347,Z1347⟩,⟨Z2310,Z6652,Z2310,Z2310⟩,⟨Z3413,(R Z7235 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R Z779 u12 12),(R Z5320 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1579,(R Z5831 u127 127),Z1579,Z1579⟩,⟨(R Z2612 u116 116),Z6793,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3665,Z7489,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4400,(R Z7658 u116 116),(R u20 Z160 20)⟩,⟨Z1025,Z5468,Z1025,Z1025⟩,⟨Z1888,(R Z6180 u75 75),Z1888,Z1888⟩,⟨Z2864,Z6922,Z2864,Z2864⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4948,(R Z7851 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1174 71),(R (R Z5592 u96 96) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,Z6436,Z2164,Z2164⟩,⟨(R u126 Z3207 126),Z7086,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z638,(R Z5210 u100 100),Z638,Z638⟩,⟨(R Z1393 u75 75),(R Z5694 u100 100),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2382 126),Z6717,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3470,Z7293,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z853 65),(R Z5350 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),Z5860,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R Z6816 u116 116),Z2658,Z2658⟩,⟨Z3722,Z7522,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z7568,(R u65 Z21 65)⟩,⟨(R Z912 u84 84),Z5393,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1737,Z5988,Z1737,Z1737⟩,⟨(R u20 Z2684 20),Z6850,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z270,Z4536,Z7744,Z270⟩,⟨Z1074,Z5504,Z1074,Z1074⟩,⟨(R u104 Z1953 104),Z6260,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2953 121),Z6958,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z476,(R (R Z4984 u96 96) u112 112),Z476,Z476⟩,⟨(R u57 Z1244 57),(R (R Z5624 u96 96) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2221,(R Z6526 u116 116),Z2221,Z2221⟩,⟨Z3319,Z7149,Z3319,Z3319⟩⟩,⟨⟨Z695,(R (R Z5246 u96 96) u127 127),Z695,Z695⟩,⟨Z1475,(R Z5770 u112 112),Z1475,Z1475⟩,⟨Z2461,(R Z6753 u75 75),Z2461,Z2461⟩,⟨Z3568,Z7399,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,Z7594,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5419 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1787,Z6052,Z1787,Z1787⟩,⟨(R u126 Z2800 126),Z6871,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4670 u112 112) u127 127),(R Z7780 u116 116),(R u7 Z315 7)⟩,⟨Z1113,(R Z5524 u100 100),Z1113,Z1113⟩,⟨(R u7 Z1996 7),Z6324,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z6999 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z584 76),(R Z5020 u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5645 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2254,(R Z6596 u116 116),Z2254,Z2254⟩,⟨Z3372,(R Z7204 u75 75),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z5291 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1546 126),(R (R Z5801 u112 112) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,Z6775,Z2560,Z2560⟩,⟨Z3620,Z7446,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4296,Z7620,(R u65 Z69 65)⟩,⟨(R u20 Z983 20),(R Z5438 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1832,Z6120,Z1832,Z1832⟩,⟨Z2833,Z6894,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z339 7),(R Z4924 u96 96),Z7820,(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5570 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z6392,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3107,Z7058,Z3107,Z3107⟩⟩,⟨⟨Z606,(R Z5053 u127 127),Z606,Z606⟩,⟨Z1363,(R (R Z5673 u100 100) u112 112),Z1363,Z1363⟩,⟨Z2326,Z6672,Z2326,Z2326⟩,⟨Z3424,(R (R Z7255 u75 75) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z795 76),(R Z5327 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5838 u112 112),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2620,Z6799,Z2620,Z2620⟩,⟨Z3671,Z7495,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4418 u127 127),Z7690,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,Z5477,Z1038,Z1038⟩,⟨Z1897,(R Z6196 u75 75),Z1897,Z1897⟩,⟨(R (R Z2877 u103 103) u127 127),Z6928,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4957,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1193 20),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2180,Z6452,Z2180,Z2180⟩,⟨(R u64 Z3219 64),(R Z7093 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z647,(R Z5222 u96 96),Z647,Z647⟩,⟨(R u20 Z1399 20),(R Z5700 u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u126 Z2394 126),Z6725,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,Z7300,Z3503,Z3503⟩⟩,⟨⟨(R u20 Z866 20),(R Z5358 u100 100),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u65 Z1694 65),(R Z5867 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),Z6826,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3737,(R Z7529 u116 116),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7536,(R u1 Z5 1)⟩,⟨(R u20 Z878 20),(R Z5375 u112 112),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u65 Z1703 65),Z5954,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z6835,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4443 u96 96) u112 112),(R Z7716 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5487 u127 127),Z1049,Z1049⟩,⟨(R Z1920 u103 103),(R Z6218 u75 75),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u104 Z2920 104),Z6939,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4965 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1206,(R (R Z5607 u96 96) u127 127),Z1206,Z1206⟩,⟨Z2188,Z6472,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7104,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z653,(R Z5234 u127 127),Z653,Z653⟩,⟨(R u20 Z1412 20),(R Z5716 u127 127),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2407,Z6733,Z2407,Z2407⟩,⟨Z3519,Z7311,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,Z7578,(R u65 Z26 65)⟩,⟨Z917,(R (R Z5402 u112 112) u127 127),Z917,Z917⟩,⟨Z1756,Z6008,Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z6856,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4596 u112 112),(R Z7752 u116 116),Z293⟩,⟨Z1082,(R Z5510 u96 96),Z1082,Z1082⟩,⟨(R u104 Z1961 104),Z6284,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2958 121),Z6965,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4990 u96 96) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1271 121),(R (R Z5632 u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2239 u75 75),Z6548,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3324,(R Z7170 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z702,(R (R Z5257 u100 100) u127 127),Z702,Z702⟩,⟨Z1487,(R Z5782 u127 127),Z1487,Z1487⟩,⟨(R u57 Z2518 57),(R Z6760 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7412,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7601,(R u1 Z42 1)⟩,⟨(R u20 Z972 20),Z5425,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1805,Z6076,Z1805,Z1805⟩,⟨(R u126 Z2812 126),(R Z6883 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4696,(R Z7792 u116 116),(R u71 Z321 71)⟩,⟨Z1125,(R (R Z5531 u100 100) u127 127),Z1125,Z1125⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z6344 u116 116),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u57 Z3033 57),Z7019,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5029 u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1336,(R Z5650 u96 96),Z1336,Z1336⟩,⟨(R Z2267 u12 12),Z6620,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3382,(R Z7217 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),(R Z5302 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1557,(R Z5817 u112 112),Z1557,Z1557⟩,⟨(R (R Z2585 u54 54) u58 58),Z6782,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,Z7471,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4348,(R Z7630 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z988 20),(R (R Z5447 u100 100) u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1871,Z6144,Z1871,Z1871⟩,⟨Z2842,Z6900,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z363 71),Z4934,Z7829,(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5583 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,Z6410,Z2131,Z2131⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7068,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z621,Z5198,Z621,Z621⟩,⟨Z1374,(R (R Z5686 u100 100) u127 127),Z1374,Z1374⟩,⟨Z2339,Z6708,Z2339,Z2339⟩,⟨Z3441,(R Z7275 u75 75),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R Z5342 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1611,(R (R Z5846 u112 112) u127 127),Z1611,Z1611⟩,⟨Z2637,Z6807,Z2637,Z2637⟩,⟨Z3707,Z7502,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R Z7544 u116 116),(R u1 Z12 1)⟩,⟨Z897,Z5380,Z897,Z897⟩,⟨Z1723,(R Z5964 u75 75),Z1723,Z1723⟩,⟨(R u20 Z2675 20),Z6839,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z259,(R Z4464 u96 96),(R Z7730 u116 116),Z259⟩,⟨Z1058,(R Z5491 u112 112),Z1058,Z1058⟩,⟨Z1924,(R Z6232 u75 75),Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z6946,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4971,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5613 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2196,Z6492,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7115,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5238 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u76 Z1436 76),Z5739,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2427,Z6745,Z2427,Z2427⟩,⟨Z3525,Z7325,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,Z7585,(R u65 Z30 65)⟩,⟨Z928,(R Z5411 u127 127),Z928,Z928⟩,⟨(R Z1760 u100 100),Z6028,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2745 u61 61),(R Z6861 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z297,Z4630,(R Z7766 u116 116),Z297⟩,⟨Z1103,(R (R Z5514 u96 96) u112 112),Z1103,Z1103⟩,⟨(R u104 Z1966 104),Z6300,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2962 121),Z6972,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z491,(R Z4999 u100 100),Z491,Z491⟩,⟨(R u121 Z1279 121),(R (R Z5636 u96 96) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,Z6568,Z2243,Z2243⟩,⟨Z3328,(R Z7175 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),Z5272,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1498,Z5791,Z1498,Z1498⟩,⟨(R u121 Z2542 121),Z6764,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,(R Z7421 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R Z7610 u116 116),(R u65 Z62 65)⟩,⟨(R u20 Z976 20),(R Z5430 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1817 u103 103),(R Z6094 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u126 Z2818 126),Z6887,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4707 u127 127),Z7799,(R u71 Z328 71)⟩,⟨Z1129,Z5551,Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6360,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),(R Z7036 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R (R Z5041 u112 112) u127 127),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1340,(R (R Z5662 u100 100) u127 127),Z1340,Z1340⟩,⟨(R u76 Z2284 76),Z6638,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3388,(R (R Z7225 u75 75) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z754 u75 75),(R Z5312 u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1574,(R Z5827 u127 127),Z1574,Z1574⟩,⟨(R Z2608 u116 116),Z6787,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3656,(R Z7486 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4367 u127 127),(R Z7650 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z994 20),(R Z5457 u112 112),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1877,Z6168,Z1877,Z1877⟩,⟨Z2852,Z6918,Z2852,Z2852⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4942,(R Z7838 u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1169 71),(R (R Z5588 u96 96) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6424,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z7075,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z631,(R Z5207 u127 127),Z631,Z631⟩,⟨(R Z1390 u75 75),(R (R Z5691 u100 100) u112 112),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2346,(R Z6714 u75 75),Z2346,Z2346⟩,⟨Z3447,(R (R Z7290 u75 75) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z847 65),(R Z5347 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1623,Z5854,Z1623,Z1623⟩,⟨Z2655,Z6812,Z2655,Z2655⟩,⟨Z3713,Z7513,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R Z7562 u116 116),(R u1 Z17 1)⟩,⟨Z909,Z5386,Z909,Z909⟩,⟨Z1734,Z5976,Z1734,Z1734⟩,⟨Z2680,(R Z6846 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z267,(R Z4484 u100 100),(R Z7739 u116 116),Z267⟩,⟨Z1070,(R Z5498 u127 127),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),Z6248,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6952,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4980 u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1235,(R (R Z5618 u96 96) u112 112),Z1235,Z1235⟩,⟨Z2210,Z6508,Z2210,Z2210⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7137,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z689,(R Z5242 u96 96),Z689,Z689⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5754 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6750 u75 75),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3563,Z7367,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7590,(R u65 Z34 65)⟩,⟨Z958,(R Z5416 u127 127),Z958,Z958⟩,⟨(R Z1764 u100 100),Z6040,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2769,(R Z6867 u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z306 7),(R Z4646 u127 127),(R Z7774 u116 116),(R u7 Z306 7)⟩,⟨Z1108,(R Z5518 u96 96),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6312,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),Z5016,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5640 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2248,Z6588,Z2248,Z2248⟩,⟨Z3353,(R (R Z7200 u75 75) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),Z5287,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1536 126),(R Z5796 u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2550 121),Z6770,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3609,Z7434,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R Z7616 u116 116),(R u65 Z66 65)⟩,⟨(R u20 Z980 20),(R Z5435 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1826,Z6108,Z1826,Z1826⟩,⟨Z2827,Z6891,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),(R Z4720 u127 127),Z7812,(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5562,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6372,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3069 u127 127),(R Z7050 u75 75),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z5047,(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1349,(R Z5670 u100 100),Z1349,Z1349⟩,⟨(R (R Z2316 u46 46) u61 61),Z6660,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,(R (R Z7236 u75 75) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z780 u12 12),Z5321,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1590,Z5833,Z1590,Z1590⟩,⟨Z2613,Z6795,Z2613,Z2613⟩,⟨Z3666,Z7490,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4404,(R Z7665 u116 116),(R Z163 u12 12)⟩,⟨Z1027,(R Z5472 u127 127),Z1027,Z1027⟩,⟨Z1893,(R Z6184 u75 75),Z1893,Z1893⟩,⟨(R (R Z2872 u103 103) u127 127),Z6923,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z387,(R Z4951 u127 127),(R Z7852 u116 116),Z387⟩,⟨(R u71 Z1175 71),(R (R Z5593 u96 96) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,Z6440,Z2171,Z2171⟩,⟨(R u126 Z3208 126),Z7087,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z641,(R Z5215 u112 112),Z641,Z641⟩,⟨Z1394,(R Z5696 u100 100),Z1394,Z1394⟩,⟨(R u126 Z2384 126),Z6718,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,Z7297,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5351 u96 96) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R Z5861 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,Z6817,Z2659,Z2659⟩,⟨Z3729,Z7523,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,Z7569,(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z5396 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1743,Z5992,Z1743,Z1743⟩,⟨(R u20 Z2685 20),Z6852,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z271,Z4548,Z7745,Z271⟩,⟨Z1075,(R Z5505 u127 127),Z1075,Z1075⟩,⟨(R u104 Z1954 104),Z6264,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2954 121),Z6960,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4985 u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1248 57),(R (R Z5625 u96 96) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,(R Z6528 u116 116),Z2223,Z2223⟩,⟨Z3320,Z7155,Z3320,Z3320⟩⟩,⟨⟨Z696,(R Z5248 u100 100),Z696,Z696⟩,⟨Z1476,(R Z5772 u112 112),Z1476,Z1476⟩,⟨(R u64 Z2464 64),(R Z6755 u75 75),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3569,Z7400,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7595 u116 116),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z5421,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1788,Z6056,Z1788,Z1788⟩,⟨(R u126 Z2803 126),(R Z6872 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4671 u112 112) u127 127),Z7781,(R u7 Z316 7)⟩,⟨Z1114,(R (R Z5525 u100 100) u112 112),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z6328,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R Z7007 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z585 76),Z5021,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5646 u96 96) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2256,Z6600,Z2256,Z2256⟩,⟨Z3373,(R Z7206 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z5292 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1547 u96 96),(R Z5806 u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2576,Z6776,Z2576,Z2576⟩,⟨Z3632,(R Z7451 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4308,(R Z7621 u116 116),(R u65 Z70 65)⟩,⟨(R u20 Z984 20),(R Z5439 u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1833,Z6124,Z1833,Z1833⟩,⟨Z2836,Z6895,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),Z4928,(R Z7821 u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5571 u112 112) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R Z6396 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7059,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z609,(R Z5055 u127 127),Z609,Z609⟩,⟨Z1365,(R Z5678 u100 100),Z1365,Z1365⟩,⟨Z2330,Z6690,Z2330,Z2330⟩,⟨Z3425,(R Z7258 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5333 u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5839 u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2623,Z6803,Z2623,Z2623⟩,⟨Z3674,Z7498,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4420 u127 127),Z7693,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1041,(R Z5480 u127 127),Z1041,Z1041⟩,⟨Z1902,(R Z6200 u75 75),Z1902,Z1902⟩,⟨Z2878,Z6932,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4958,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1195 20),(R Z5598 u96 96),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2183,Z6456,Z2183,Z2183⟩,⟨(R u64 Z3220 64),Z7096,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z649,(R Z5223 u100 100),Z649,Z649⟩,⟨(R u20 Z1403 20),(R (R Z5701 u100 100) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2396 u112 112),Z6728,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3505,Z7303,Z3505,Z3505⟩⟩,⟨⟨(R u20 Z868 20),(R Z5361 u100 100),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u65 Z1695 65),(R Z5868 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),(R Z6827 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3738,Z7530,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R Z7537 u116 116),(R u1 Z6 1)⟩,⟨(R u20 Z879 20),Z5376,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u65 Z1704 65),Z5956,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2670 20),Z6836,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4448 u96 96),Z7719,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R Z5488 u112 112),Z1051,Z1051⟩,⟨(R Z1921 u103 103),(R Z6220 u75 75),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6940,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4966 u96 96),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1212,(R (R Z5610 u96 96) u112 112),Z1212,Z1212⟩,⟨Z2189,Z6480,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7105 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z654,(R (R Z5235 u96 96) u100 100),Z654,Z654⟩,⟨(R u76 Z1423 76),(R Z5732 u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2413,Z6735,Z2413,Z2413⟩,⟨Z3521,Z7320,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,Z7579,(R u65 Z27 65)⟩,⟨(R u20 Z919 20),Z5405,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1757,Z6020,Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),Z6857,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4603,Z7753,Z294⟩,⟨Z1088,(R Z5511 u96 96),Z1088,Z1088⟩,⟨(R u104 Z1962 104),(R Z6288 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2959 121),Z6968,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4991 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1274 121),(R (R Z5633 u96 96) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2240 u75 75),Z6560,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3325,Z7171,Z3325,Z3325⟩⟩,⟨⟨Z703,(R Z5261 u112 112),Z703,Z703⟩,⟨Z1495,(R Z5785 u127 127),Z1495,Z1495⟩,⟨(R u121 Z2535 121),(R Z6761 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7413,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,Z7602,(R u1 Z43 1)⟩,⟨(R u20 Z973 20),Z5426,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6080,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u126 Z2813 126),(R Z6884 u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4700,(R Z7794 u116 116),(R u71 Z324 71)⟩,⟨Z1126,Z5534,Z1126,Z1126⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u112 112),Z6348,(R (R u104 (R Z2080 u103 103) 104) u112 112),(R (R u104 (R Z2080 u103 103) 104) u112 112)⟩,⟨(R u57 Z3034 57),(R Z7020 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z5035 u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1337,(R (R Z5651 u96 96) u127 127),Z1337,Z1337⟩,⟨Z2271,(R Z6624 u116 116),Z2271,Z2271⟩,⟨Z3384,(R Z7220 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),Z5305,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1558,(R Z5818 u112 112),Z1558,Z1558⟩,⟨(R (R Z2586 u54 54) u58 58),Z6783,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3645,(R Z7472 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4352,Z7631,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z989 20),(R Z5449 u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1873,Z6148,Z1873,Z1873⟩,⟨Z2848,(R Z6903 u75 75),Z2848,Z2848⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4935,(R Z7830 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5585 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6412,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7072,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z623,(R Z5201 u112 112),Z623,Z623⟩,⟨Z1376,(R (R Z5687 u100 100) u112 112),Z1376,Z1376⟩,⟨Z2342,(R Z6710 u116 116),Z2342,Z2342⟩,⟨Z3443,(R (R Z7276 u75 75) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),(R Z5343 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,(R (R Z5849 u112 112) u127 127),Z1614,Z1614⟩,⟨Z2639,Z6808,Z2639,Z2639⟩,⟨Z3708,Z7503,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,(R Z7550 u116 116),(R u1 Z14 1)⟩,⟨Z899,(R Z5381 u127 127),Z899,Z899⟩,⟨Z1724,Z5968,Z1724,Z1724⟩,⟨(R u20 Z2676 20),Z6840,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z261,(R (R Z4466 u96 96) u127 127),(R Z7732 u116 116),Z261⟩,⟨Z1060,(R Z5492 u112 112),Z1060,Z1060⟩,⟨Z1931,Z6236,Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z6948,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4975,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1231 u84 84),(R Z5614 u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2198,Z6496,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7124,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z679,(R Z5239 u96 96),Z679,Z679⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5742 u127 127),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2440,(R Z6746 u116 116),Z2440,Z2440⟩,⟨Z3531,Z7326,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R Z7586 u116 116),(R u65 Z31 65)⟩,⟨Z932,Z5413,Z932,Z932⟩,⟨(R Z1761 u100 100),Z6030,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2761,Z6863,Z2761,Z2761⟩⟩,⟨⟨Z298,Z4632,(R Z7768 u116 116),Z298⟩,⟨Z1104,(R Z5515 u96 96),Z1104,Z1104⟩,⟨Z1968,Z6304,Z1968,Z1968⟩,⟨(R u121 Z2963 121),Z6973,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5000 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),(R (R (R Z5637 u96 96) u112 112) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2244,Z6572,Z2244,Z2244⟩,⟨Z3339,(R Z7179 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),(R Z5276 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1499,Z5792,Z1499,Z1499⟩,⟨(R u121 Z2544 121),Z6766,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,Z7425,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4195,Z7612,(R u65 Z63 65)⟩,⟨(R u20 Z977 20),(R (R Z5431 u96 96) u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1820,(R Z6096 u116 116),Z1820,Z1820⟩,⟨Z2821,Z6888,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z330 71),(R Z4708 u127 127),(R Z7801 u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5558 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z6362,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),(R Z7040 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z5043,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨Z1341,(R Z5663 u100 100),Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u112 112),Z6644,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3390,(R Z7226 u75 75),Z3390,Z3390⟩⟩,⟨⟨Z758,(R Z5314 u96 96),Z758,Z758⟩,⟨Z1577,Z5828,Z1577,Z1577⟩,⟨(R Z2610 u116 116),Z6790,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3661,Z7487,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4372 u96 96),Z7654,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z996 20),(R Z5463 u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1879,(R Z6172 u75 75),Z1879,Z1879⟩,⟨Z2855,Z6919,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z368 71),Z4943,(R Z7842 u116 116),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R Z5589 u96 96) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6428,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3199 126),Z7078,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z632,Z5208,Z632,Z632⟩,⟨(R Z1391 u75 75),(R (R (R Z5692 u100 100) u112 112) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2347,Z6715,Z2347,Z2347⟩,⟨Z3458,(R Z7291 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),(R Z5348 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨Z2656,Z6814,Z2656,Z2656⟩,⟨Z3715,(R Z7520 u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R Z7564 u116 116),(R u1 Z18 1)⟩,⟨Z910,(R Z5389 u127 127),Z910,Z910⟩,⟨Z1735,Z5980,Z1735,Z1735⟩,⟨(R u20 Z2681 20),Z6848,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z268,(R Z4496 u100 100),Z7740,Z268⟩,⟨Z1072,Z5499,Z1072,Z1072⟩,⟨(R u104 Z1951 104),Z6252,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2951 121),Z6955,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4981 u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1239 57),(R Z5620 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z6512,Z2217,Z2217⟩,⟨Z3317,Z7139,Z3317,Z3317⟩⟩,⟨⟨Z692,(R Z5243 u96 96),Z692,Z692⟩,⟨(R (R Z1470 u30 30) u61 61),Z5759,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z6751 u75 75),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3564,(R Z7393 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3837,Z7591,Z35⟩,⟨Z961,(R Z5417 u127 127),Z961,Z961⟩,⟨Z1765,Z6044,Z1765,Z1765⟩,⟨Z2770,Z6868,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z308 7),(R Z4648 u127 127),Z7778,(R u7 Z308 7)⟩,⟨Z1109,(R Z5519 u96 96),Z1109,Z1109⟩,⟨(R u7 Z1993 7),Z6316,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6982,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z519,Z5018,Z519,Z519⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5642 u96 96) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2250,Z6592,Z2250,Z2250⟩,⟨Z3355,(R Z7202 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),Z5288,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),(R Z5797 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2551 121),Z6772,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3610,(R Z7442 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4236,Z7617,(R u65 Z67 65)⟩,⟨(R u20 Z981 20),(R (R Z5436 u96 96) u112 112),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1827,Z6112,Z1827,Z1827⟩,⟨Z2828,Z6892,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z336 7),(R Z4732 u127 127),(R Z7813 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5565 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6376,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R (R Z7051 u75 75) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z599,(R Z5050 u127 127),Z599,Z599⟩,⟨Z1352,(R (R Z5671 u100 100) u127 127),Z1352,Z1352⟩,⟨(R (R Z2320 u46 46) u61 61),Z6664,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3417,(R Z7244 u75 75),Z3417,Z3417⟩⟩,⟨⟨(R Z783 u12 12),Z5325,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1591,(R Z5834 u127 127),Z1591,Z1591⟩,⟨Z2616,Z6796,Z2616,Z2616⟩,⟨Z3668,Z7491,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4408,(R Z7671 u116 116),(R (R Z190 u84 84) u100 100)⟩,⟨Z1030,Z5473,Z1030,Z1030⟩,⟨Z1894,(R Z6188 u75 75),Z1894,Z1894⟩,⟨(R (R Z2875 u103 103) u127 127),Z6924,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4952,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R (R Z5594 u96 96) u100 100),Z1182,Z1182⟩,⟨Z2173,(R Z6444 u116 116),Z2173,Z2173⟩,⟨(R u126 Z3209 126),Z7091,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z644,Z5216,Z644,Z644⟩,⟨Z1395,(R (R Z5697 u100 100) u127 127),Z1395,Z1395⟩,⟨(R u126 Z2391 126),Z6720,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,Z7298,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z856 65),(R Z5353 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z5864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),Z6820,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3732,Z7524,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,Z7571,(R u65 Z23 65)⟩,⟨(R Z914 u84 84),(R Z5397 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1744,Z5996,Z1744,Z1744⟩,⟨(R u20 Z2686 20),Z6853,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z272,Z4584,(R Z7746 u116 116),Z272⟩,⟨Z1076,(R Z5507 u127 127),Z1076,Z1076⟩,⟨Z1955,Z6268,Z1955,Z1955⟩,⟨(R u121 Z2955 121),Z6961,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4986 u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1265 121),(R Z5628 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2236,Z6532,Z2236,Z2236⟩,⟨Z3321,(R Z7156 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z699,(R Z5249 u100 100),Z699,Z699⟩,⟨Z1478,(R (R Z5773 u112 112) u127 127),Z1478,Z1478⟩,⟨Z2507,(R Z6756 u75 75),Z2507,Z2507⟩,⟨Z3570,Z7401,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,Z7596,(R u1 Z39 1)⟩,⟨(R Z968 u84 84),Z5422,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨(R u126 Z2806 126),Z6878,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4676,(R Z7785 u116 116),(R u7 Z317 7)⟩,⟨Z1119,(R Z5526 u100 100),Z1119,Z1119⟩,⟨(R u104 Z2072 104),Z6334,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3030 57),Z7008,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z5022 u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1325,(R Z5647 u96 96),Z1325,Z1325⟩,⟨Z2259,Z6604,Z2259,Z2259⟩,⟨Z3375,(R (R Z7213 u75 75) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z5293 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z5807,Z1553,Z1553⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6777 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3633,(R Z7459 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4313,Z7622,(R u65 Z71 65)⟩,⟨(R u20 Z985 20),(R Z5440 u96 96),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1834,Z6126,Z1834,Z1834⟩,⟨Z2837,Z6897,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z342 7),Z4929,Z7822,(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5576 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z6400,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7060,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z615,(R Z5056 u127 127),Z615,Z615⟩,⟨Z1367,(R (R Z5679 u100 100) u127 127),Z1367,Z1367⟩,⟨Z2332,Z6692,Z2332,Z2332⟩,⟨Z3427,(R Z7261 u75 75),Z3427,Z3427⟩⟩,⟨⟨Z811,(R Z5339 u127 127),Z811,Z811⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5841 u112 112),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2632,(R Z6804 u116 116),Z2632,Z2632⟩,⟨Z3675,(R Z7499 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4440 u96 96),(R Z7695 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5481 u112 112),Z1044,Z1044⟩,⟨Z1903,(R Z6204 u75 75),Z1903,Z1903⟩,⟨Z2885,Z6936,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z421 65),Z4960,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,(R (R Z5601 u96 96) u112 112),Z1197,Z1197⟩,⟨Z2185,Z6460,Z2185,Z2185⟩,⟨(R u64 Z3221 64),Z7097,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z650,Z5227,Z650,Z650⟩,⟨(R u20 Z1405 20),(R Z5705 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2401,(R Z6729 u116 116),Z2401,Z2401⟩,⟨Z3509,Z7307,Z3509,Z3509⟩⟩,⟨⟨Z869,(R (R Z5362 u100 100) u127 127),Z869,Z869⟩,⟨(R u65 Z1698 65),Z5869,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),Z6829,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3739,Z7531,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z7540,(R u1 Z7 1)⟩,⟨Z882,Z5377,Z882,Z882⟩,⟨Z1706,Z5958,Z1706,Z1706⟩,⟨Z2672,(R Z6837 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4452 u96 96),Z7727,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5489 u112 112),Z1054,Z1054⟩,⟨Z1922,(R Z6224 u75 75),Z1922,Z1922⟩,⟨(R u57 Z2941 57),Z6942,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,(R Z4967 u100 100),Z440,Z440⟩,⟨Z1224,(R Z5611 u96 96),Z1224,Z1224⟩,⟨Z2193,Z6484,Z2193,Z2193⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7106,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z657,(R Z5236 u96 96),Z657,Z657⟩,⟨Z1424,(R Z5734 u112 112),Z1424,Z1424⟩,⟨Z2423,Z6737,Z2423,Z2423⟩,⟨Z3522,Z7322,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,Z7581,(R u65 Z28 65)⟩,⟨(R u20 Z924 20),Z5406,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1758,(R Z6022 u116 116),Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),Z6859,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4616,(R Z7757 u116 116),Z295⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5512 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1963 104),Z6292,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2960 121),(R Z6969 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z483,(R Z4992 u100 100),Z483,Z483⟩,⟨(R u121 Z1276 121),(R (R Z5634 u96 96) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2241 u75 75),(R Z6562 u116 116),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3326,(R Z7172 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z704,(R Z5267 u127 127),Z704,Z704⟩,⟨Z1496,(R Z5787 u127 127),Z1496,Z1496⟩,⟨(R u121 Z2538 121),(R (R Z6762 u75 75) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,Z7416,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3966,(R Z7603 u116 116),(R u1 Z44 1)⟩,⟨(R u20 Z974 20),Z5427,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6086,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 Z2815 126),Z6885,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4704,Z7795,(R u71 Z325 71)⟩,⟨Z1127,Z5538,Z1127,Z1127⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112),Z6352,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112)⟩,⟨(R u121 Z3046 121),(R Z7034 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z591 76),(R Z5037 u112 112),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1338,(R (R Z5652 u96 96) u127 127),Z1338,Z1338⟩,⟨(R u76 Z2272 76),Z6628,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3385,(R Z7221 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R Z5309 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1560,(R Z5821 u112 112),Z1560,Z1560⟩,⟨Z2596,Z6785,Z2596,Z2596⟩,⟨Z3647,Z7473,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4356,(R Z7632 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z990 20),(R Z5450 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1874,Z6154,Z1874,Z1874⟩,⟨Z2849,(R Z6904 u75 75),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z365 71),(R Z4936 u127 127),Z7831,(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5586 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z6416,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7073,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z625,Z5204,Z625,Z625⟩,⟨(R Z1388 u75 75),(R (R Z5688 u100 100) u112 112),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2344,(R Z6712 u116 116),Z2344,Z2344⟩,⟨Z3445,(R Z7277 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5345 u96 96) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1615 64),(R (R Z5851 u112 112) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2651,Z6809,Z2651,Z2651⟩,⟨Z3710,Z7508,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,Z7554,(R u1 Z15 1)⟩,⟨Z907,Z5382,Z907,Z907⟩,⟨Z1726,Z5970,Z1726,Z1726⟩,⟨Z2678,Z6841,Z2678,Z2678⟩⟩,⟨⟨Z263,(R (R Z4467 u96 96) u127 127),Z7733,Z263⟩,⟨Z1064,(R (R Z5493 u112 112) u127 127),Z1064,Z1064⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6240,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6949,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4978 u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5616 u96 96) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2204,Z6500,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7126 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z680,(R (R Z5240 u96 96) u112 112),Z680,Z680⟩,⟨Z1447,(R Z5749 u127 127),Z1447,Z1447⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6747,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3545,Z7329,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7588,(R u65 Z32 65)⟩,⟨Z943,(R Z5414 u127 127),Z943,Z943⟩,⟨(R Z1762 u100 100),Z6032,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2766,Z6865,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z304 7),Z4636,Z7769,(R u7 Z304 7)⟩,⟨Z1105,(R Z5516 u96 96),Z1105,Z1105⟩,⟨Z1975,Z6306,Z1975,Z1975⟩,⟨(R u121 Z2964 121),Z6976,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5011 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1282,(R Z5638 u96 96),Z1282,Z1282⟩,⟨Z2245,Z6576,Z2245,Z2245⟩,⟨Z3351,(R Z7185 u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),Z5277,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1533 126),Z5794,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2547 121),Z6767,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z7431,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4197,Z7614,(R u65 Z64 65)⟩,⟨(R u20 Z978 20),(R Z5433 u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1821,Z6100,Z1821,Z1821⟩,⟨Z2825,Z6889,Z2825,Z2825⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4716,Z7802,(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1135 7),(R Z5559 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6364,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R Z7044 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),Z5044,(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨Z1346,(R (R Z5665 u100 100) u112 112),Z1346,Z1346⟩,⟨Z2295,(R Z6648 u116 116),Z2295,Z2295⟩,⟨Z3412,(R Z7229 u75 75),Z3412,Z3412⟩⟩,⟨⟨Z774,(R Z5315 u100 100),Z774,Z774⟩,⟨Z1578,Z5829,Z1578,Z1578⟩,⟨Z2611,(R Z6791 u116 116),Z2611,Z2611⟩,⟨Z3663,(R Z7488 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z4392,Z7657,Z141⟩,⟨Z1023,Z5467,Z1023,Z1023⟩,⟨Z1885,(R Z6176 u75 75),Z1885,Z1885⟩,⟨Z2858,Z6920,Z2858,Z2858⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4946,(R Z7849 u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1172 71),(R (R (R Z5591 u96 96) u100 100) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6434,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),(R Z7080 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z635,(R Z5209 u96 96),Z635,Z635⟩,⟨(R Z1392 u75 75),(R Z5693 u100 100),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 Z2380 126),Z6716,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3469,(R (R Z7292 u75 75) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z851 65),(R Z5349 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R Z5859 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,Z6815,Z2657,Z2657⟩,⟨Z3716,Z7521,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R Z7566 u116 116),(R u65 Z20 65)⟩,⟨(R Z911 u84 84),(R Z5390 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1736,Z5984,Z1736,Z1736⟩,⟨(R u20 Z2682 20),Z6849,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z269,(R Z4508 u100 100),Z7741,Z269⟩,⟨Z1073,(R Z5502 u127 127),Z1073,Z1073⟩,⟨(R u104 Z1952 104),Z6256,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2952 121),(R Z6957 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z472,(R Z4983 u96 96),Z472,Z472⟩,⟨(R u57 Z1242 57),(R Z5622 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,Z6524,Z2220,Z2220⟩,⟨Z3318,(R Z7143 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z693,(R Z5245 u96 96),Z693,Z693⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5768 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6752 u75 75),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3566,Z7398,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,Z7593,(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z5418 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1773,Z6048,Z1773,Z1773⟩,⟨Z2771,Z6870,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z310 7),(R Z4668 u112 112),Z7779,(R u7 Z310 7)⟩,⟨Z1112,(R (R Z5520 u96 96) u127 127),Z1112,Z1112⟩,⟨(R u7 Z1995 7),Z6320,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6990 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),Z5019,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1312 u58 58),(R Z5644 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2253,(R Z6594 u116 116),Z2253,Z2253⟩,⟨Z3359,(R Z7203 u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),Z5290,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1545 126),(R Z5800 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2556,Z6773,Z2556,Z2556⟩,⟨Z3613,Z7445,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,Z7619,(R u65 Z68 65)⟩,⟨(R u20 Z982 20),(R Z5437 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1828,Z6116,Z1828,Z1828⟩,⟨Z2830,Z6893,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z337 7),Z4921,(R Z7817 u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5568 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6380,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3095 u58 58),Z7054,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z605,Z5052,Z605,Z605⟩,⟨Z1358,(R Z5672 u100 100),Z1358,Z1358⟩,⟨Z2325,(R Z6668 u116 116),Z2325,Z2325⟩,⟨Z3422,(R (R Z7246 u75 75) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z785 76),(R Z5326 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1600 u96 96),(R Z5836 u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2619,Z6797,Z2619,Z2619⟩,⟨Z3670,Z7494,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,Z4416,Z7689,Z194⟩,⟨Z1032,(R Z5474 u112 112),Z1032,Z1032⟩,⟨Z1895,(R Z6192 u75 75),Z1895,Z1895⟩,⟨(R (R Z2876 u103 103) u127 127),Z6925,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4953 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1187 20),(R (R Z5595 u96 96) u100 100),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2177,Z6448,Z2177,Z2177⟩,⟨(R (R u126 Z3210 126) u128 128),Z7092,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z646,(R Z5221 u127 127),Z646,Z646⟩,⟨(R u20 Z1396 20),(R Z5698 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u126 Z2393 126),Z6722,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,Z7299,Z3501,Z3501⟩⟩,⟨⟨Z864,(R (R Z5356 u100 100) u112 112),Z864,Z864⟩,⟨(R u65 Z1692 65),Z5866,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),Z6822,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3733,Z7525,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3805,Z7572,(R u65 Z24 65)⟩,⟨Z915,(R Z5399 u112 112),Z915,Z915⟩,⟨Z1746,Z6000,Z1746,Z1746⟩,⟨Z2719,(R Z6854 u116 116),Z2719,Z2719⟩⟩,⟨⟨Z288,Z4590,Z7750,Z288⟩,⟨Z1077,(R Z5508 u127 127),Z1077,Z1077⟩,⟨Z1957,Z6272,Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6962,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4987 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1268 121),(R Z5629 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2237 u75 75),Z6536,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3322,Z7160,Z3322,Z3322⟩⟩,⟨⟨Z700,(R Z5253 u100 100),Z700,Z700⟩,⟨Z1479,Z5777,Z1479,Z1479⟩,⟨(R u57 Z2509 57),(R Z6757 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7402,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7598,(R u1 Z40 1)⟩,⟨Z969,Z5423,Z969,Z969⟩,⟨Z1790,Z6060,Z1790,Z1790⟩,⟨(R u126 Z2807 126),(R Z6879 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4688,Z7786,(R u71 Z318 71)⟩,⟨Z1123,(R Z5527 u100 100),Z1123,Z1123⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112),Z6340,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112)⟩,⟨(R u57 Z3031 57),Z7009,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z587 76),Z5023,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1328,(R Z5648 u96 96),Z1328,Z1328⟩,⟨(R Z2264 u12 12),Z6608,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3376,(R Z7215 u75 75),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5297 u112 112) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,(R Z5810 u127 127),Z1554,Z1554⟩,⟨(R (R Z2582 u54 54) u58 58),Z6779,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3637,Z7461,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z87,Z4316,Z7627,Z87⟩,⟨(R u20 Z986 20),(R Z5441 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1838,Z6128,Z1838,Z1838⟩,⟨Z2839,Z6898,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z361 71),Z4931,Z7827,(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5577,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6404,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3120 u128 128),Z7061,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z618,Z5193,Z618,Z618⟩,⟨Z1369,(R (R Z5680 u100 100) u112 112),Z1369,Z1369⟩,⟨Z2334,(R Z6702 u116 116),Z2334,Z2334⟩,⟨Z3428,(R Z7262 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5340 u96 96) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5842 u112 112) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2634,Z6805,Z2634,Z2634⟩,⟨Z3677,Z7500,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4441 u96 96) u112 112),Z7701,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5483,Z1046,Z1046⟩,⟨Z1905,(R Z6208 u75 75),Z1905,Z1905⟩,⟨(R u64 Z2887 64),Z6937,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4961,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1199 20),(R Z5602 u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2186,Z6464,Z2186,Z2186⟩,⟨Z3231,Z7100,Z3231,Z3231⟩⟩,⟨⟨Z651,Z5231,Z651,Z651⟩,⟨Z1407,(R (R Z5706 u100 100) u127 127),Z1407,Z1407⟩,⟨Z2402,Z6730,Z2402,Z2402⟩,⟨Z3515,Z7309,Z3515,Z3515⟩⟩,⟨⟨(R u20 Z875 20),Z5363,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u65 Z1700 65),(R Z5871 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6830,Z2665,Z2665⟩,⟨Z3753,Z7532,Z3753,Z3753⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32913 ok32913)
