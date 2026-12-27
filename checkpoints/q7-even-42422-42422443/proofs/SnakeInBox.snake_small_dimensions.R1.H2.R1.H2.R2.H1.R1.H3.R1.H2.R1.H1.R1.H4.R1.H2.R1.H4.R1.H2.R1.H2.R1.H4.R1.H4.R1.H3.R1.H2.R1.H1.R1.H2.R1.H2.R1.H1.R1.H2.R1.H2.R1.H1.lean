import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s25845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008922871206674499) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 819750798014988334) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510330785989) (lf 909801896485978120) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 111063828348996) (lf 8389615675) (lf 8389615675))) (node (node (lf 79791760533807327459983364) (lf 117657408552976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7583703087) (lf 16107044922) (lf 7583703087) (lf 7583703087)) (node (lf 1827031) (lf 114358605185036) (lf 1827031) (lf 1827031)) (lf 3457297)) (node (node (lf 114908697043081) (lf 589848) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825606689) (lf 8855446079352376918102) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243881) (lf 12348489764) (lf 62129454243881) (lf 62129454243881)) (lf 3342663)) (node (node (lf 14698111115) (lf 1015836) (lf 14698111115) (lf 14698111115)) (node (lf 100949364644900102929465414) (lf 105015709335608) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140753663541456) (lf 11945787440) (lf 140753663541456) (lf 140753663541456)) (lf 3416479))) (node (node (node (lf 1204363) (lf 756683904920027152) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 119858445107246) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104422856248573974) (lf 7305793433487435923464) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14093889000144529899614) (lf 114362497499206) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 13624254603) (lf 1116971880747565072) (lf 13624254603) (lf 13624254603)) (node (lf 1515699) (lf 16643981384) (lf 1515699) (lf 1515699)) (node (lf 942181) (lf 9932505108) (lf 942181) (lf 942181)) (lf 3440927)) (node (node (lf 5570453523) (lf 1117005965339246616) (lf 5570453523) (lf 5570453523)) (node (lf 11953940565910847266882) (lf 909832137216704520) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16846266603) (lf 1062963868517138468) (lf 16846266603) (lf 16846266603)) (lf 3342675)) (node (node (lf 1319063) (lf 8855220874082240544808) (lf 1319063) (lf 1319063)) (node (lf 53331750412361) (lf 14094426194) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 936857579513495600) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 927848735286345744))) (node (node (node (lf 9463472261) (lf 783705504831881232) (lf 9463472261) (lf 9463472261)) (node (lf 101166412513416) (lf 9150666020136072118318) (lf 101166412513416) (lf 101166412513416)) (node (lf 138003542139083) (lf 134149546344456) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 120960238452816) (lf 8658067553) (lf 8658067553))) (node (node (lf 79174300680324) (lf 954855485616750616) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957911) (lf 123159127523406) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925283) (lf 936830093333495828) (lf 1925283) (lf 1925283)) (lf 3326251)) (node (node (lf 10182981046450943836164) (lf 954855485616750620) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 98531217821732469624815622) (lf 1062954525352886292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957302051044) (lf 7231952430489609371686) (lf 131957302051044) (lf 131957302051044)) (lf 3539297)) (node (node (lf 2214797329) (lf 927833887450136616) (lf 2214797329) (lf 2214797329)) (node (lf 123159329751184) (lf 76974940848136) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986896983) (lf 16375513136) (lf 7986896983) (lf 7986896983)) (lf 11275624488))) (node (node (node (lf 13355786375) (lf 8855256889685120040976) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349391) (lf 136351656640566) (lf 26941189349391) (lf 26941189349391)) (node (lf 51133398294557) (lf 6789149493632830849036) (lf 51133398294557) (lf 51133398294557)) (node (lf 3285391) (lf 1098999263142936668) (lf 3285391) (lf 3285391))) (node (node (lf 26939175854093) (lf 100060390408216) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 14630748250) (lf 8120639529) (lf 8120639529)) (node (lf 15906676933) (lf 93461709930532) (lf 15906676933) (lf 15906676933)) (lf 3522875)) (node (node (lf 963870385950048390) (lf 1116992771199516700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12101424440460528091144) (lf 105015708942384) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1974385) (lf 1062942977795948586) (lf 1974385) (lf 1974385)) (lf 3457393)) (node (node (lf 1315106069458231330) (lf 8855392010868080934952) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 133605361377491) (lf 74770012209160) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 891813888269008952) (lf 66528306077753) (lf 66528306077753)) (lf 95668451377198)))) (node (node (node (node (lf 548871) (lf 756683904919994384) (lf 548871) (lf 548871)) (node (lf 8486322021408760414342) (lf 1008901980485533742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 134705007206597) (lf 74773770403848) (lf 134705007206597) (lf 134705007206597)) (node (lf 138004951548122) (lf 8707800059272789360708) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 92918464454789) (lf 136349106503696) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695639569) (lf 1117009263874179130) (lf 62125695639569) (lf 62125695639569)) (node (lf 12987084341976450695200) (lf 990868890815528972) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3277077)) (node (node (lf 7674566190327676371080) (lf 131948912115736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 175930450772000) (lf 9150666047623862812768) (lf 175930450772000) (lf 175930450772000)) (node (lf 62129453998121) (lf 13153894436) (lf 62129453998121) (lf 62129453998121)) (lf 3260747)) (node (node (lf 51129237020685) (lf 1080980466318344220) (lf 51129237020685) (lf 51129237020685)) (node (lf 114912858300615) (lf 13154902084) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986896947) (lf 891813885987192880) (lf 7986896947) (lf 7986896947)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 1080943082922541072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 11677958190) (lf 31338833158153) (lf 31338833158153)) (node (lf 999917328870719638) (lf 7674737322161552801800) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105535) (lf 120959567364166) (lf 2105535) (lf 2105535))) (node (node (lf 13624500363) (lf 4832067608) (lf 13624500363) (lf 13624500363)) (node (lf 16443138197) (lf 113258019799112) (lf 16443138197) (lf 16443138197)) (node (lf 106994141370981130044981282) (lf 7305793440084505690132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227941)) (node (node (lf 14161191059) (lf 116556554731544) (lf 14161191059) (lf 14161191059)) (node (lf 125908377182341) (lf 1098983321566609416) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943787) (lf 15838576676) (lf 16040943787) (lf 16040943787)) (lf 3473751)) (node (node (lf 1269903) (lf 819747495990444072) (lf 1269903) (lf 1269903)) (node (lf 53331750412305) (lf 14967079004) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936101522781798484) (lf 13556596784) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 92369915805720))) (node (node (node (lf 13221601413) (lf 7895990169053459496976) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 954863182198292534) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003407855771) (lf 666609713080860684) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 9003002014245277368400) (lf 1056889) (lf 1056889))) (node (node (lf 5301739535) (lf 92367298560024) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 117661971955796) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876069) (lf 120956211920916) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 1237015) (lf 95662343831580) (lf 1237015) (lf 1237015)) (node (lf 1035945575395639430) (lf 107764957872164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927727) (lf 7453376409769309945894) (lf 7449927727) (lf 7449927727)) (lf 3309923)) (node (node (lf 6509830161) (lf 1116985074618269736) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 666607514057605128) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 101167015591986) (lf 16712130803) (lf 16712130803)) (lf 1008898686447255592))) (node (node (node (lf 13355901063) (lf 927820693310488592) (lf 13355901063) (lf 13355901063)) (node (lf 11142328842871013457934) (lf 8855392018564662329398) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 68725987057693) (lf 828739301008605196) (lf 68725987057693) (lf 68725987057693)) (lf 3416479)) (node (node (lf 44531361882121) (lf 1008906378532012056) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622839) (lf 136355548954736) (lf 16711622839) (lf 16711622839)) (node (lf 7047274567) (lf 107756703318052) (lf 7047274567) (lf 7047274567)) (lf 3440961)) (node (node (lf 31337759285257) (lf 113254932742172) (lf 31337759285257) (lf 31337759285257)) (node (lf 12175328513094792527882) (lf 778288) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129722695729) (lf 7748515309948968140842) (lf 62129722695729) (lf 62129722695729)) (lf 3277173)) (node (node (lf 1368103) (lf 8855401018067335692328) (lf 1368103) (lf 1368103)) (node (lf 8929206032956583854226) (lf 9127100424) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710125199416) (lf 115461069619256) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 589891)))) (node (node (node (node (lf 1138821) (lf 79169669234704) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 11677532206) (lf 31338833174565) (lf 31338833174565)) (node (lf 990909030104334484) (lf 97865662087176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020102025499227619436) (lf 13154189380) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 92368641532036) (lf 9150512881256066826256) (lf 92368641532036) (lf 92368641532036)) (node (lf 63225610002451) (lf 1117024657037197370) (lf 63225610002451) (lf 63225610002451)) (node (lf 123709890896033) (lf 1062930883167944724) (lf 123709890896033) (lf 123709890896033)) (lf 3424537)) (node (node (lf 936836693155217544) (lf 14362001432) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 581699) (lf 1564767) (lf 581699) (lf 581699)) (node (lf 108807751456828358694338600) (lf 936857579513495588) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440975)) (node (node (lf 270359) (lf 1117015860944044060) (lf 270359) (lf 270359)) (node (lf 114912858267791) (lf 945864786217418822) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 891820483057057840) (lf 16846332147) (lf 16846332147)) (lf 107212047581200))) (node (node (node (lf 2483101701) (lf 756683907067609104) (lf 2483101701) (lf 2483101701)) (node (lf 57728186064937) (lf 8855392014166615818286) (lf 57728186064937) (lf 57728186064937)) (node (lf 1794139) (lf 909801898499457032) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 1098987168515031110) (lf 2023663) (lf 2023663))) (node (node (lf 15944059559941) (lf 123151744991256) (lf 15944059559941) (lf 15944059559941)) (node (lf 2007189) (lf 1080987063388209224) (lf 2007189) (lf 2007189)) (node (lf 1876163) (lf 891794097059708948) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 14161240211) (lf 1080987063388209176) (lf 14161240211) (lf 14161240211)) (node (lf 1026937276495052932) (lf 860285394758287372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 134148204068900) (lf 1941613) (lf 1941613)) (lf 3490139)) (node (node (lf 1564823) (lf 8855256902879259574312) (lf 1564823) (lf 1564823)) (node (lf 62127843385361) (lf 129755190755432) (lf 62127843385361) (lf 62127843385361)) (node (lf 136905641205973) (lf 114356189265968) (lf 136905641205973) (lf 136905641205973)) (lf 1335320))) (node (node (node (lf 1006706695) (lf 783705508321542160) (lf 1006706695) (lf 1006706695)) (node (lf 1053937981793255562) (lf 1080963973643829302) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9224371956933029675162) (lf 7305577262904345001996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 134154512400466) (lf 17249018097) (lf 17249018097))) (node (node (lf 11745239183) (lf 11677319192) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 136353669906516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 990873288862040084) (lf 7047258149) (lf 7047258149)) (lf 3195187)) (node (node (lf 5838659603) (lf 1008901980485435420) (lf 5838659603) (lf 5838659603)) (node (lf 40136939708425) (lf 1564708) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194319) (lf 11140923430) (lf 16175194319) (lf 16175194319)) (lf 3228009)) (node (node (lf 303139) (lf 117659019165736) (lf 303139) (lf 303139)) (node (lf 102158438002440724053245970) (lf 7231790284410349322248) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 134152364916786) (lf 16577880279) (lf 16577880279)) (lf 13087653934))) (node (node (node (lf 13745036271623) (lf 1116971880478621712) (lf 13745036271623) (lf 13745036271623)) (node (lf 131403384938639) (lf 8855446061760190873654) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832845012) (lf 7231952416195958210572) (lf 14832845012) (lf 14832845012)) (lf 3293449)) (node (node (lf 82209907429028706310520840) (lf 4832313368) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 32439015923739) (lf 1008919574550937678) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 115454224236580) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 10330428896601853558792) (lf 136347495497756) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 120410416439435) (lf 12819251250) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279995991999184944) (lf 111062083518506) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3424633)) (node (node (lf 88859811084653856798556166) (lf 9150666016837537234984) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135158341) (lf 6789149491433807593480) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284664) (lf 134152767569976) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 14362894422)))) (node (node (node (node (lf 1138823) (lf 1008885487810838544) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 95665833705518) (lf 26940786663433) (lf 26940786663433)) (node (lf 1098999269653250196) (lf 7305739390291907379208) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1007735) (lf 1062957271447568452) (lf 1007735) (lf 1007735))) (node (node (lf 5033517067) (lf 9150593946049359642640) (lf 5033517067) (lf 5033517067)) (node (lf 12282388627) (lf 14362001480) (lf 12282388627) (lf 12282388627)) (node (lf 9445746397716005126304) (lf 93468420816916) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440925)) (node (node (lf 3422724115) (lf 16643981336) (lf 3422724115) (lf 3422724115)) (node (lf 1630403) (lf 860285394489851912) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 990902974870536228) (lf 7315742795) (lf 7315742795)) (lf 3293521)) (node (node (lf 188431) (lf 783718698031890472) (lf 188431) (lf 188431)) (node (lf 8781650092566125297806) (lf 1098987173548294214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 13153894448) (lf 16577880243) (lf 16577880243)) (lf 878301992559493136))) (node (node (node (lf 4630618117) (lf 9150341744470226436112) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 9150566940944269787182) (lf 101716168335497) (lf 101716168335497)) (node (lf 104576584825608357357895706) (lf 9002956938666584981512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 13556842570) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1206980094170578948) (lf 92362869375000) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11437233557518980268054) (lf 131949717749832) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1892547) (lf 8707773011286746021908) (lf 1892547) (lf 1892547)) (lf 3424553)) (node (node (lf 15944596496403) (lf 131949717749784) (lf 15944596496403) (lf 15944596496403)) (node (lf 43435608825863) (lf 105012756545548) (lf 43435608825863) (lf 43435608825863)) (node (lf 1639378441399517284) (lf 882796790993518630) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440993)) (node (node (lf 2214830105) (lf 1080956277062320168) (lf 2214830105) (lf 2214830105)) (node (lf 123709085573265) (lf 6124949611188743929864) (lf 123709085573265) (lf 123709085573265)) (node (lf 1117027414004498644) (lf 1062964968028782640) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 783718705078321192))) (node (node (node (lf 4765048839) (lf 7600878292670588829712) (lf 4765048839) (lf 4765048839)) (node (lf 1941645) (lf 117659958689846) (lf 1941645) (lf 1941645)) (node (lf 53332555817045) (lf 9002677717688710758412) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162371) (lf 15838576744) (lf 3162371) (lf 3162371))) (node (node (lf 11745222791) (lf 1080959575597105176) (lf 11745222791) (lf 11745222791)) (node (lf 3825655833) (lf 136353804124246) (lf 3825655833) (lf 3825655833)) (node (lf 7852564549) (lf 91262686642212) (lf 7852564549) (lf 7852564549)) (lf 3522871)) (node (node (lf 14429642899) (lf 12214255644) (lf 14429642899) (lf 14429642899)) (node (lf 57729796874309) (lf 12819152934) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911055) (lf 909820588183650346) (lf 16040911055) (lf 16040911055)) (lf 3244397)) (node (node (lf 1368227) (lf 136350717116456) (lf 1368227) (lf 1368227)) (node (lf 133605092925651) (lf 666607518621007880) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577650871) (lf 882806689014251576) (lf 16577650871) (lf 16577650871)) (lf 1116988373152940067))) (node (node (node (lf 22541666230281) (lf 1080943082922901520) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 589882) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778327) (lf 107761535320076) (lf 778327) (lf 778327)) (lf 3260685)) (node (node (lf 79724190736521) (lf 123151745237016) (lf 79724190736521) (lf 79724190736521)) (node (lf 1414197357163462682) (lf 1008922873085821012) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 16577781927) (lf 134148203610148) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 3959660571) (lf 14630469660) (lf 3959660571) (lf 3959660571)) (node (lf 1053962173196812426) (lf 936849883938816056) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 141303419347153) (lf 11409358890) (lf 141303419347153) (lf 141303419347153)) (lf 3187075)) (node (node (lf 127005338443943) (lf 819750794525327406) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995510293) (lf 765686710423339016) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200461496) (lf 108864805060676) (lf 140754200461496) (lf 140754200461496)) (lf 16643981347))))) (node (node (node (node (node (lf 286725) (lf 1117010368419266646) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 11677417518) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134705007206611) (lf 936823494652854280) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255135803) (lf 909834883848290372) (lf 8255135803) (lf 8255135803))) (node (node (lf 79791760605864921497911300) (lf 119856431841296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695688721) (lf 16643981370) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827023) (lf 120955675049996) (lf 1827023) (lf 1827023)) (lf 3490065)) (node (node (lf 114909770817677) (lf 113254932742168) (lf 114909770817677) (lf 114909770817677)) (node (lf 8657510449) (lf 9150593984532266614870) (lf 8657510449) (lf 8657510449)) (node (lf 62129454227497) (lf 101162049536036) (lf 62129454227497) (lf 62129454227497)) (lf 3424585)) (node (node (lf 119857170497674) (lf 1008919572671741980) (lf 119857170497674) (lf 119857170497674)) (node (lf 100949364644900102929465358) (lf 1062954527768805432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663525072) (lf 97863514603568) (lf 140753663525072) (lf 140753663525072)) (lf 3506557))) (node (node (node (lf 1335435) (lf 79169669267472) (lf 1335435) (lf 1335435)) (node (lf 31339370061861) (lf 123156980039726) (lf 31339370061861) (lf 31339370061861)) (node (lf 135804116164807) (lf 7674728314962298044424) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105595) (lf 936857581124190278) (lf 2105595) (lf 2105595))) (node (node (lf 11476787339) (lf 92361661317144) (lf 11476787339) (lf 11476787339)) (node (lf 16443187379) (lf 1015880) (lf 16443187379) (lf 16443187379)) (node (lf 876647) (lf 81370840170516) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 10134659219) (lf 113258019799064) (lf 10134659219) (lf 10134659219)) (node (lf 11953940559313576148996) (lf 12818907144) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726091) (lf 14093533220) (lf 15906726091) (lf 15906726091)) (lf 3424597)) (node (node (lf 1319055) (lf 9150368779262130241576) (lf 1319055) (lf 1319055)) (node (lf 62127843434569) (lf 115461539561554) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 13288128560) (lf 2007157) (lf 2007157)) (lf 1080971122617221136))) (node (node (node (lf 10000343173) (lf 95667175669776) (lf 10000343173) (lf 10000343173)) (node (lf 101166412513416) (lf 1080959576402952238) (lf 101166412513416) (lf 101166412513416)) (node (lf 121510733373595) (lf 9003001974662858768392) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056893) (lf 13959495760) (lf 1056893) (lf 1056893))) (node (node (lf 1171471) (lf 1008898681950502936) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 131955220676686) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990851) (lf 8707800032884510294036) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 14295408787) (lf 1080956277062172700) (lf 14295408787) (lf 14295408787)) (node (lf 1035945575865442498) (lf 105014769303588) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1957999) (lf 101166210285606) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 270361) (lf 954855485617012776) (lf 270361) (lf 270361)) (node (lf 131955422773392) (lf 8117197971152999383048) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986896951) (lf 129749620686896) (lf 7986896951) (lf 7986896951)) (lf 11274838056))) (node (node (node (lf 11208351879) (lf 9150404794865009737744) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 12214829110) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725718605853) (lf 7231871351402665394188) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 1099008059235991656) (lf 3293443) (lf 3293443))) (node (node (lf 26939175854089) (lf 12214255640) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 131956428636256) (lf 8120639513) (lf 8120639513)) (node (lf 16443547845) (lf 11408850980) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 13745439023113) (lf 475164) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663051) (lf 107764957872176) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 1098971775351783466) (lf 62129856946281) (lf 62129856946281)) (lf 3482023)) (node (node (lf 10773348921001831055364) (lf 9150539916047970631720) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410953375891) (lf 828737101985251336) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515448) (lf 111063023042616) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107214061666350)))) (node (node (node (node (lf 155659) (lf 783705503086870544) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 1080959575597203502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510330671253) (lf 1062924286098276360) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727732084845) (lf 9002947964452679057476) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 79174032212100) (lf 9664692240) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703057) (lf 1080983764853276730) (lf 7583703057) (lf 7583703057)) (node (lf 106390194929471084095471648) (lf 81367081975828) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293461)) (node (node (lf 936828446616682632) (lf 136347495497752) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1441222253261226016) (lf 1080987064193646688) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 66527500509225) (lf 107759119400996) (lf 66527500509225) (lf 66527500509225)) (lf 3293515)) (node (node (lf 10477894764999764770828) (lf 1008923970718318620) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 131405666967755) (lf 107764958167108) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255332403) (lf 12348489776) (lf 8255332403) (lf 8255332403)) (lf 3408255))) (node (node (node (lf 1089541) (lf 1116971880478375952) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 8265069182209072152622) (lf 57728185999397) (lf 57728185999397)) (node (lf 1108007568553951382) (lf 108860778528776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 13288407110) (lf 2056439) (lf 2056439))) (node (node (lf 7453250302387237781643) (lf 229400) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515669) (lf 1008922871206674504) (lf 1515669) (lf 1515669)) (node (lf 1892581) (lf 107762072190996) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 12013723795) (lf 1008923970718318616) (lf 12013723795) (lf 12013723795)) (node (lf 125358554259650) (lf 860268902083624972) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846250187) (lf 16375513124) (lf 16846250187) (lf 16846250187)) (lf 3539287)) (node (node (lf 1564827) (lf 100066832859176) (lf 1564827) (lf 1564827)) (node (lf 62127843434513) (lf 1564776) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905641320661) (lf 111057654333488) (lf 136905641320661) (lf 136905641320661)) (lf 95660598911000))) (node (node (node (lf 13221666949) (lf 8264925050528321617936) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 1116992771199549494) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003407790235) (lf 666609713886167052) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969249) (lf 1098992666073170000) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301985295) (lf 819750793317302296) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 119860995244116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315726437) (lf 9932963860) (lf 7315726437) (lf 7315726437)) (lf 3244337)) (node (node (lf 1677910023) (lf 11677319196) (lf 1677910023) (lf 1677910023)) (node (lf 8486466157489704943750) (lf 108864469516324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 7674755353052736733222) (lf 7449731119) (lf 7449731119)) (lf 3342691)) (node (node (lf 794657) (lf 92367298822184) (lf 794657) (lf 794657)) (node (lf 50033618231379) (lf 666607514862911496) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 107764085456946) (lf 16712130791) (lf 16712130791)) (lf 1080956280485314600))) (node (node (node (lf 13356032135) (lf 963849490866323472) (lf 13356032135) (lf 13356032135)) (node (lf 11142328842871013425166) (lf 954863184882860086) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 68725718556701) (lf 882782497342357516) (lf 68725718556701) (lf 68725718556701)) (lf 3449251)) (node (node (lf 44533509398541) (lf 1080963973643681816) (lf 44533509398541) (lf 44533509398541)) (node (lf 136901614297257) (lf 16107143280) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047274535) (lf 108856349163556) (lf 7047274535) (lf 7047274535)) (lf 3473729)) (node (node (lf 84626873552489231146975240) (lf 116553870278684) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12175328519691862294538) (lf 134153237332016) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722499121) (lf 107763548586026) (lf 62129722499121) (lf 62129722499121)) (lf 3309941)) (node (node (lf 30239724216359) (lf 8855446054063609479208) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056095482002) (lf 74773770305544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 120958627840056) (lf 136905775554745) (lf 136905775554745)) (lf 1597512)))) (node (node (node (node (lf 1204357) (lf 9663873040) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 927837185985019950) (lf 22542605918217) (lf 22542605918217)) (node (lf 1098999269653364884) (lf 8117369107938839773192) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020102025499227619420) (lf 129755526299716) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1138699) (lf 927820696397660176) (lf 1138699) (lf 1138699)) (node (lf 63225878437907) (lf 136347764326458) (lf 63225878437907) (lf 63225878437907)) (node (lf 1153045214564942032) (lf 1098959680723779604) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490073)) (node (node (lf 1204243) (lf 14630469656) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 860264503768612872) (lf 614467) (lf 614467)) (node (lf 108807751488355205487591464) (lf 13288128548) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457359)) (node (node (lf 270351) (lf 1117024657037197340) (lf 270351) (lf 270351)) (node (lf 113813078204559) (lf 13289119814) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 909834881834975280) (lf 16443662547) (lf 16443662547)) (lf 783715955024183312))) (node (node (node (lf 4630585349) (lf 92368640737296) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 9150539919346505515054) (lf 57727649128457) (lf 57727649128457)) (node (lf 51133398278219) (lf 114358336749576) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 114362765934666) (lf 2023615) (lf 2023615))) (node (node (lf 9887580933094851559428) (lf 131948911755288) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134152768077972) (lf 1117015860944044104) (lf 134152768077972) (lf 134152768077972)) (node (lf 1876131) (lf 8707754996888236507156) (lf 1876131) (lf 1876131)) (lf 3211559)) (node (node (lf 14161436819) (lf 1117015860944044056) (lf 14161436819) (lf 14161436819)) (node (lf 1026937276495052932) (lf 891817738975625228) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314408036) (lf 765703199339659302) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3318163)) (node (node (lf 1564815) (lf 9150404808059149271080) (lf 1564815) (lf 1564815)) (node (lf 62128917192721) (lf 134153237332072) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114405) (lf 1098992666072973360) (lf 16712114405) (lf 16712114405)) (lf 548888))) (node (node (node (lf 2617319431) (lf 819734300911386640) (lf 2617319431) (lf 2617319431)) (node (lf 1400973) (lf 1116992771199664182) (lf 1400973) (lf 1400973)) (node (lf 9224371956933029609626) (lf 7453151215494289850380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018081) (lf 14764802140) (lf 17249018081) (lf 17249018081))) (node (node (lf 13892722831) (lf 927837185984806936) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 14228095060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 1062930883168501780) (lf 7852630117) (lf 7852630117)) (lf 3309875)) (node (node (lf 3691175943) (lf 1080959575597105180) (lf 3691175943) (lf 3691175943)) (node (lf 57729796874311) (lf 12818645028) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194287) (lf 801734195516145706) (lf 16175194287) (lf 16175194287)) (lf 3309929)) (node (node (lf 319523) (lf 119858042454056) (lf 319523) (lf 319523)) (node (lf 102158438020455122562727954) (lf 7305577260705321746440) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 7305793459875714990136) (lf 16577880247) (lf 16577880247)) (lf 1080959575597105187))) (node (node (node (lf 40133315338247) (lf 79173159174160) (lf 40133315338247) (lf 40133315338247)) (node (lf 855780147877691534) (lf 1008906380411404342) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034196180) (lf 101164465455116) (lf 15034196180) (lf 15034196180)) (lf 3326217)) (node (node (lf 82209907429036952849072140) (lf 475160) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67623924949035) (lf 9150666037728258162766) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911047) (lf 393252) (lf 16040911047) (lf 16040911047)) (lf 3178821)) (node (node (lf 10330428900450345598984) (lf 13825064988) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1053962173398212802) (lf 105015306682418) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111225898279995991998988336) (lf 114360618450986) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3449251)) (node (node (lf 88859811120682653817520134) (lf 1080956277868068904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734814781461) (lf 91268592222216) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 1062950674377801784) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 1080943082922508304) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 113261375242286) (lf 57727649128487) (lf 57727649128487)) (node (lf 1761367) (lf 101164197019656) (lf 1761367) (lf 1761367)) (node (lf 1007727) (lf 1098986069003403332) (lf 1007727) (lf 1007727))) (node (node (lf 9597722763) (lf 1008885489690476560) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 14630469704) (lf 16308953267) (lf 16308953267)) (node (lf 1153045214564843680) (lf 882786895388868628) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490077)) (node (node (lf 5570207763) (lf 1015832) (lf 5570207763) (lf 5570207763)) (node (lf 1663171) (lf 860288693024784392) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 13959299108) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 778263) (lf 783718698971414568) (lf 778263) (lf 778263)) (node (lf 8781650092566125265038) (lf 13557555274) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 107759119401008) (lf 16846315731) (lf 16846315731)) (lf 89619861815312))) (node (node (node (lf 2483200005) (lf 756683910557270032) (lf 2483200005) (lf 2483200005)) (node (lf 101166412513416) (lf 8855446057362144362542) (lf 101166412513416) (lf 101166412513416)) (node (lf 121510733439179) (lf 120955406614536) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 129755928952906) (lf 2105473) (lf 2105473))) (node (node (lf 1206980094371930116) (lf 92363808899096) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11437512781245968695318) (lf 136347764326472) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1892515) (lf 9002920916466635718676) (lf 1892515) (lf 1892515)) (lf 3162411)) (node (node (lf 15944596496389) (lf 783718697226534940) (lf 15944596496389) (lf 15944596496389)) (node (lf 56630687899719) (lf 105013292859412) (lf 56630687899719) (lf 56630687899719)) (node (lf 1639378441600868452) (lf 11140464678) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3473761)) (node (node (lf 2214830097) (lf 1116985074618155048) (lf 2214830097) (lf 2214830097)) (node (lf 132505178595473) (lf 630578717843881992) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023543) (lf 14764703792) (lf 2023543) (lf 2023543)) (lf 819747502097350696))) (node (node (node (lf 9597689991) (lf 7822239221555506102288) (lf 9597689991) (lf 9597689991)) (node (lf 15839084684) (lf 119858981978166) (lf 15839084684) (lf 15839084684)) (node (lf 68725987057755) (lf 76969035464716) (lf 68725987057755) (lf 68725987057755)) (node (lf 3187075) (lf 16375513192) (lf 3187075) (lf 3187075))) (node (node (lf 13892706439) (lf 1116988373152940056) (lf 13892706439) (lf 13892706439)) (node (lf 8120639543) (lf 14362312790) (lf 8120639543) (lf 8120639543)) (node (lf 7852564517) (lf 828753594659684388) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 12282159239) (lf 954863182198259740) (lf 12282159239) (lf 12282159239)) (node (lf 44535120437257) (lf 882810541734133802) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 945849385739485226) (lf 16040911023) (lf 16040911023)) (lf 3342701)) (node (node (lf 1400995) (lf 11275305000) (lf 1400995) (lf 1400995)) (node (lf 118211795902611) (lf 8707529810309797806088) (lf 118211795902611) (lf 118211795902611)) (node (lf 9150697582724241866934) (lf 8707746009480191049784) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1116988376039227438))) (node (node (node (lf 40133852274697) (lf 1116971880478736400) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959233624260750) (lf 123151745351738) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778319) (lf 882782499758440460) (lf 778319) (lf 778319)) (lf 3293453)) (node (node (lf 114908697059469) (lf 131948912001048) (lf 114908697059469) (lf 114908697059469)) (node (lf 1414197357163397146) (lf 9150666041026793046100) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 15503777959) (lf 11945787428) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 6107144219) (lf 15033171996) (lf 6107144219) (lf 6107144219)) (node (lf 1695823) (lf 12819300408) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 134151828045866) (lf 140753663541484) (lf 140753663541484)) (lf 3219847)) (node (node (lf 100616656707719) (lf 100067235512366) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045589) (lf 801715503818473480) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 891820485338775620) (lf 2056315) (lf 2056315)) (lf 16643981379))))) (node (node (node (node (node (lf 90119) (lf 1117024659922944112) (lf 90119) (lf 90119)) (node (lf 8486322024707362447522) (lf 954858784151781422) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134704470319301) (lf 9127198728) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315739) (lf 114362363281476) (lf 16846315739) (lf 16846315739))) (node (node (lf 79791760605869319544422404) (lf 123154966773776) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670225) (lf 1015866) (lf 3288670225) (lf 3288670225)) (node (lf 1843297) (lf 9396092940) (lf 1843297) (lf 1843297)) (lf 3522833)) (node (node (lf 114909770817673) (lf 117653516124184) (lf 114909770817673) (lf 114909770817673)) (node (lf 175930450837552) (lf 1008923972597448790) (lf 175930450837552) (lf 175930450837552)) (node (lf 66528037642313) (lf 891820483057057828) (lf 66528037642313) (lf 66528037642313)) (lf 3162443)) (node (node (lf 15944730714125) (lf 1117005965339246620) (lf 15944730714125) (lf 15944730714125)) (node (lf 100949364644900102929432590) (lf 891820491177246788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 1062947375842476080) (lf 7852679251) (lf 7852679251)) (lf 3539325))) (node (node (node (lf 1597579) (lf 9663905808) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 131953073193006) (lf 26940786647049) (lf 26940786647049)) (node (lf 118211661586583) (lf 107761266884616) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105591) (lf 9002947965552190685254) (lf 2105591) (lf 2105591))) (node (node (lf 11476885643) (lf 95660598853656) (lf 11476885643) (lf 11476885643)) (node (lf 1466517) (lf 963883575726948424) (lf 1466517) (lf 1466517)) (node (lf 942183) (lf 97866467393556) (lf 942183) (lf 942183)) (lf 3178789)) (node (node (lf 10403094675) (lf 1008922871206674456) (lf 10403094675) (lf 10403094675)) (node (lf 97926681115941660810297348) (lf 105012488110088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 14764703780) (lf 15906726059) (lf 15906726059)) (lf 3359063)) (node (node (lf 1564833) (lf 783718702461075496) (lf 1564833) (lf 1564833)) (node (lf 44535523123217) (lf 1062964973599031378) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867093) (lf 108858631045168) (lf 68727597867093) (lf 68727597867093)) (lf 89619862355984))) (node (node (node (lf 13221568645) (lf 7600842263873569800208) (lf 13221568645) (lf 13221568645)) (node (lf 12349415560) (lf 1116988373421981742) (lf 12349415560) (lf 12349415560)) (node (lf 138003542139035) (lf 1062924286098735112) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658034801) (lf 129756331606096) (lf 8658034801) (lf 8658034801))) (node (node (lf 1140973575) (lf 1080956277062172696) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669479) (lf 136353267253326) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990819) (lf 9002947938064399990804) (lf 1990819) (lf 1990819)) (lf 3522863)) (node (node (lf 14295408773) (lf 1116985074618007580) (lf 14295408773) (lf 14295408773)) (node (lf 963883583311200390) (lf 12818186276) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211023) (lf 828753597881057318) (lf 7584211023) (lf 7584211023)) (lf 3195235)) (node (node (lf 6509830169) (lf 1008898681950765096) (lf 6509830169) (lf 6509830169)) (node (lf 1080987069898670224) (lf 630578721601978376) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798647) (lf 134148204068912) (lf 7986798647) (lf 7986798647)) (lf 927833893154439208))) (node (node (node (lf 13355835527) (lf 819734305340571664) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 9150512902146787754038) (lf 61026049810471) (lf 61026049810471)) (node (lf 68725987057749) (lf 747674510937079820) (lf 68725987057749) (lf 68725987057749)) (lf 3318163)) (node (node (lf 44531361898505) (lf 927841584031383576) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524279021593) (lf 136354475212896) (lf 66524279021593) (lf 66524279021593)) (node (lf 134156258156740) (lf 97859890708516) (lf 134156258156740) (lf 134156258156740)) (lf 3375425)) (node (node (lf 31337759301653) (lf 136347495383068) (lf 31337759301653) (lf 31337759301653)) (node (lf 58829979607051) (lf 108864469516336) (lf 58829979607051) (lf 58829979607051)) (node (lf 62129856946225) (lf 101166478721066) (lf 62129856946225) (lf 62129856946225)) (lf 3539313)) (node (node (lf 10773348921001831055364) (lf 954855488301465640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8043744303020015894674) (lf 882780298319003656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872496543863466164280) (lf 114361557975096) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1080963977066709046)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819734300642705424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1116988373153038382) (lf 1384489) (lf 1384489)) (node (lf 134704470204565) (lf 1098953083654111240) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926889558125) (lf 115461874925636) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 92368171745412) (lf 7896134284241535614992) (lf 92368171745412) (lf 92368171745412)) (node (lf 11216124826914795094032) (lf 1117012562409111610) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12987084341976450596896) (lf 882786895388770324) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3375385)) (node (node (lf 936836693155233932) (lf 13825064984) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1597507) (lf 1117015861212676192) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820840) (lf 1062957271447273508) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342667)) (node (node (lf 10478164982626875818004) (lf 1117010363385823260) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 114912858300559) (lf 1062957277017636932) (lf 114912858300559) (lf 114912858300559)) (node (lf 7718199347) (lf 101162049536048) (lf 7718199347) (lf 7718199347)) (lf 3506559))) (node (node (node (lf 872488965) (lf 6420223621556246741008) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 927837189072076846) (lf 57727112224777) (lf 57727112224777)) (node (lf 1108007568553853078) (lf 891787499989942280) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056431) (lf 129755660517446) (lf 2056431) (lf 2056431))) (node (node (lf 1155085) (lf 113254932381720) (lf 1155085) (lf 1155085)) (node (lf 2007225) (lf 1117010363385823304) (lf 2007225) (lf 2007225)) (node (lf 1925349) (lf 882786897804951572) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 14161207443) (lf 1080981565829988376) (lf 14161207443) (lf 14161207443)) (node (lf 116561454579844) (lf 105012755988492) (lf 116561454579844) (lf 116561454579844)) (node (lf 15772246187) (lf 120953259130916) (lf 15772246187) (lf 15772246187)) (lf 3359067)) (node (node (lf 1826971) (lf 7822239234749645635624) (lf 1826971) (lf 1826971)) (node (lf 62128917192777) (lf 15839256684) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114419) (lf 1098989367538040880) (lf 16712114419) (lf 16712114419)) (lf 95662008287256))) (node (node (node (lf 882786900221427845) (lf 8855220860888101011472) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11745452171) (lf 12214403126) (lf 11745452171) (lf 11745452171)) (node (lf 9224371956933029675210) (lf 6567707499954620760076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056881) (lf 120960372670546) (lf 1056881) (lf 1056881))) (node (node (lf 9731956875) (lf 95661404307480) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 123159530176596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852597349) (lf 129752305074196) (lf 7852597349) (lf 7852597349)) (lf 3309873)) (node (node (lf 3691192343) (lf 927837185984806940) (lf 3691192343) (lf 3691192343)) (node (lf 44535120453701) (lf 111063492804644) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194347) (lf 114360350015526) (lf 16175194347) (lf 16175194347)) (lf 3178857)) (node (node (lf 15100813457) (lf 113260972589096) (lf 15100813457) (lf 15100813457)) (node (lf 63228026183699) (lf 6567707497755597504520) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130775) (lf 882803390479368242) (lf 16712130775) (lf 16712130775)) (lf 92369916493864))) (node (node (node (lf 7305658333200028598407) (lf 1008885487811117072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328842320922066958) (lf 8265105215404137693238) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 123709890978005) (lf 9395634188) (lf 123709890978005) (lf 123709890978005)) (lf 3383707)) (node (node (lf 26940249612297) (lf 1116992771199516696) (lf 26940249612297) (lf 26940249612297)) (node (lf 16711622825) (lf 16644014200) (lf 16711622825) (lf 16711622825)) (node (lf 7449927719) (lf 111055640854564) (lf 7449927719) (lf 7449927719)) (lf 3506497)) (node (node (lf 10330320810210796666888) (lf 123151745351708) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 99740291233317385788735498) (lf 882810542271004722) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454063665) (lf 882798992432857130) (lf 62129454063665) (lf 62129454063665)) (lf 3252619)) (node (node (lf 56628540137479) (lf 9150593959243499175976) (lf 56628540137479) (lf 56628540137479)) (node (lf 1744981) (lf 1062924286098178056) (lf 1744981) (lf 1744981)) (node (lf 141303956283577) (lf 12348883000) (lf 141303956283577) (lf 141303956283577)) (lf 136352529055816)))) (node (node (node (node (lf 1335429) (lf 927820693310210064) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 1008901980485648430) (lf 57727112241189) (lf 57727112241189)) (node (lf 1098995421161226388) (lf 9002812823478508863496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020102025499227553884) (lf 134153572876356) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 2885787659) (lf 8855391997673941401616) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 13825065032) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1013431976714698912) (lf 765693303735009300) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375389)) (node (node (lf 1543675923) (lf 15033171992) (lf 1543675923) (lf 1543675923)) (node (lf 680003) (lf 105012487553032) (lf 680003) (lf 680003)) (node (lf 108807751488355205353373736) (lf 108858631045156) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490127)) (node (node (lf 221207) (lf 136347764326428) (lf 221207) (lf 221207)) (node (lf 8781650092566125297862) (lf 108864469794886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 936856480001851440) (lf 16443662515) (lf 16443662515)) (lf 878297594512916496))) (node (node (node (lf 1409392645) (lf 8264898028930557345808) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 954858786836348974) (lf 57728185999369) (lf 57728185999369)) (node (lf 104575551798932480008470554) (lf 936823496263729160) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1958111) (lf 8117504252211544850506) (lf 1958111) (lf 1958111))) (node (node (lf 1206973497100812292) (lf 783718697226534936) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499191) (lf 123153624596552) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 9002902902068126203924) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 7748434236364146507923) (lf 123153624596504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630279) (lf 909832137485139980) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 7231889380094826070054) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3375457)) (node (node (lf 8191210140627507527822) (lf 819747499480105000) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12396716465226540187664) (lf 5460866824533992112136) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712114389) (lf 14093533232) (lf 16712114389) (lf 16712114389)) (lf 116553870237720))) (node (node (node (lf 4764803079) (lf 819734301850910736) (lf 4764803079) (lf 4764803079)) (node (lf 1941675) (lf 100063880216630) (lf 1941675) (lf 1941675)) (node (lf 9224371956382669815962) (lf 81373255860236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952545) (lf 129757136912476) (lf 17248952545) (lf 17248952545))) (node (node (lf 11745222795) (lf 963865983540641816) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 1098959680724336660) (lf 7315693637) (lf 7315693637)) (lf 3359031)) (node (node (lf 5838921751) (lf 1116988373152940060) (lf 5838921751) (lf 5838921751)) (node (lf 44535120453641) (lf 129755190755364) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943823) (lf 882798990016774186) (lf 16040943823) (lf 16040943823)) (lf 3342697)) (node (node (lf 352291) (lf 123156577386536) (lf 352291) (lf 352291)) (node (lf 102158438020456222074355730) (lf 81372987424776) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 7674728341350577111096) (lf 16577781975) (lf 16577781975)) (lf 1080959575597277230))) (node (node (node (lf 40133852209159) (lf 9664266256) (lf 40133852209159) (lf 40133852209159)) (node (lf 1071961176664260774) (lf 9150666024534118629430) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794719) (lf 828739304229896204) (lf 794719) (lf 794719)) (lf 3178765)) (node (node (lf 82209907429036952849072136) (lf 113254932627480) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1414162721943142426) (lf 1117005965608026190) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16040911015) (lf 6979715108) (lf 16040911015) (lf 16040911015)) (lf 3195205)) (node (node (lf 10330428900450345582600) (lf 14227767324) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 981897982089117834) (lf 1062954527366152242) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111225898279995991730552880) (lf 8117504234619358806058) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3506553)) (node (node (lf 100617059377319) (lf 1116985074887098408) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135158293) (lf 747672311913824264) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905708437688) (lf 7453376426261984362564) (lf 136905708437688) (lf 136905708437688)) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 1116971880478343184) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 116559910174766) (lf 31338833174537) (lf 31338833174537)) (node (lf 12617996332616565440534) (lf 828737105206640648) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 974959) (lf 9003074065242245660740) (lf 974959) (lf 974959))) (node (node (lf 10403029131) (lf 9150666003643397701648) (lf 10403029131) (lf 10403029131)) (node (lf 133602945163411) (lf 15033172040) (lf 133602945163411) (lf 133602945163411)) (node (lf 843877) (lf 909808493555744788) (lf 843877) (lf 843877)) (lf 3522845)) (node (node (lf 3422740499) (lf 1008919572671741976) (lf 3422740499) (lf 3422740499)) (node (lf 1728707) (lf 882810539452432392) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 990906273405468708) (lf 7181262891) (lf 7181262891)) (lf 3277139)) (node (node (lf 10551960966120767406094) (lf 95668786282536) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 8781650092016033906830) (lf 1062960575552520266) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1062957271447273520) (lf 16846315699) (lf 16846315699)) (lf 107212047859728))) (node (node (node (lf 4630683653) (lf 6715398548333900709904) (lf 4630683653) (lf 4630683653)) (node (lf 12349415590) (lf 9150593962542034059310) (lf 12349415590) (lf 12349415590)) (node (lf 138003542139091) (lf 9127657480) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 134153975529546) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731940491) (lf 11274616856) (lf 9731940491) (lf 9731940491)) (node (lf 11437512781245968597014) (lf 116562057658446) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1990891) (lf 114359142055956) (lf 1990891) (lf 1990891)) (lf 3195179)) (node (node (lf 46731190542357) (lf 92363808899100) (lf 46731190542357) (lf 46731190542357)) (node (lf 47833655336967) (lf 12819005460) (lf 47833655336967) (lf 47833655336967)) (node (lf 16175177963) (lf 91266444820518) (lf 16175177963) (lf 16175177963)) (lf 3490145)) (node (node (lf 270365) (lf 92367298707496) (lf 270365) (lf 270365)) (node (lf 132506252353681) (lf 6789032397843495747592) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147479) (lf 852016) (lf 8121147479) (lf 8121147479)) (lf 92369916067880))) (node (node (node (lf 10134560903) (lf 7896026197850478526480) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (node (lf 53332555816989) (lf 9395535884) (lf 53332555816989) (lf 53332555816989)) (node (lf 3219847) (lf 134156257230956) (lf 3219847) (lf 3219847))) (node (node (lf 13892968591) (lf 95665833492504) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 123159932829786) (lf 66524279136281) (lf 66524279136281)) (node (lf 6778560549) (lf 11140382756) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 14429642887) (lf 1008906378532012060) (lf 14429642887) (lf 14429642887)) (node (lf 57729259970569) (lf 12819185706) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040714415) (lf 11408900138) (lf 16040714415) (lf 16040714415)) (lf 3285391)) (node (node (lf 1466531) (lf 8855364989270316662824) (lf 1466531) (lf 1466531)) (node (lf 133605361361107) (lf 9002677715489687502856) (lf 133605361361107) (lf 133605361361107)) (node (lf 2039929) (lf 7674737348549831868472) (lf 2039929) (lf 2039929)) (lf 1116988373153112110))) (node (node (node (lf 40134926016521) (lf 113259361976336) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719401) (lf 14362001466) (lf 3288719401) (lf 3288719401)) (node (lf 1843423) (lf 9002893890470824935436) (lf 1843423) (lf 1843423)) (lf 3326221)) (node (node (lf 114908697059465) (lf 136347495383064) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564855) (lf 1080980467123880020) (lf 1564855) (lf 1564855)) (node (lf 1108016365720617126) (lf 882806686598234148) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162439)) (node (node (lf 6107389979) (lf 16107044892) (lf 6107389979) (lf 6107389979)) (node (lf 44535523139655) (lf 12348809272) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507124990160) (lf 882803388063301680) (lf 132507124990160) (lf 132507124990160)) (lf 3375485)) (node (node (lf 127005875314855) (lf 8264961095818015064110) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135043605) (lf 828737101985349640) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615731) (lf 9002902928456405270596) (lf 8389615731) (lf 8389615731)) (lf 1015875))))) (node (node (node (node (node (lf 155655) (lf 79166716444688) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 963865983540740142) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117112149942421) (lf 990866690986606600) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250203) (lf 936856481612562500) (lf 16846250203) (lf 16846250203))) (node (node (lf 92918464454791) (lf 131951059927056) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703081) (lf 1008922871206674490) (lf 7583703081) (lf 7583703081)) (node (lf 12986944728738600452128) (lf 134149814779916) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178773)) (node (node (lf 720655664502898824) (lf 123151745351704) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 175930450837536) (lf 9150593986731289870426) (lf 175930450837536) (lf 175930450837536)) (node (lf 66528037642281) (lf 936856480001851428) (lf 66528037642281) (lf 66528037642281)) (lf 3195211)) (node (node (lf 18143888187405) (lf 1008922871206674460) (lf 18143888187405) (lf 18143888187405)) (node (lf 100949364644899552838074382) (lf 909834889686761540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 882806686598234160) (lf 7852679219) (lf 7852679219)) (lf 3359103))) (node (node (node (lf 1597587) (lf 1008885487810871312) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 136351119769646) (lf 57727649128485) (lf 57727649128485)) (node (lf 1108007568553951430) (lf 882780300735184904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105583) (lf 115462009143366) (lf 2105583) (lf 2105583))) (node (node (lf 13624369291) (lf 3892543512) (lf 13624369291) (lf 13624369291)) (node (lf 2007219) (lf 1117005965339246664) (lf 2007219) (lf 2007219)) (node (lf 942187) (lf 101165002326036) (lf 942187) (lf 942187)) (lf 3195173)) (node (node (lf 12013707411) (lf 1080980466318344216) (lf 12013707411) (lf 12013707411)) (node (lf 11953940565910645915652) (lf 1062954524547579912) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 852004) (lf 16040943819) (lf 16040943819)) (lf 3424599)) (node (node (lf 1269911) (lf 819747495050919976) (lf 1269911) (lf 1269911)) (node (lf 62128917192783) (lf 14765514844) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724918087124272316500) (lf 1098987168514752560) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 107212048400400))) (node (node (node (lf 10000375941) (lf 7822203192758487072784) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 12214288438) (lf 1400875) (lf 1400875)) (node (lf 120410684874907) (lf 1098953083654569992) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034785) (lf 134154378182736) (lf 8658034785) (lf 8658034785))) (node (node (lf 3154255887) (lf 1116985074618007576) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 13825441870) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929278100447367282850) (lf 115458653700116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178801)) (node (node (lf 116558232961156) (lf 92367298560028) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035941177349128326) (lf 105015306240036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584210991) (lf 107763280150566) (lf 7584210991) (lf 7584210991)) (lf 3260771)) (node (node (lf 270353) (lf 1080956277062434856) (lf 270353) (lf 270353)) (node (lf 131956429430928) (lf 9002641686692668473352) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986667575) (lf 1099008059235991600) (lf 7986667575) (lf 7986667575)) (lf 963862690173468712))) (node (node (node (lf 11208417415) (lf 9664151568) (lf 11208417415) (lf 11208417415)) (node (lf 11142328842871013457958) (lf 8265096208204882935862) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 53332555767837) (lf 7231889365801174908940) (lf 53332555767837) (lf 53332555767837)) (lf 3326211)) (node (node (lf 26939175837705) (lf 954863182198259736) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639145) (lf 15033401440) (lf 12416639145) (lf 12416639145)) (node (lf 1892455) (lf 101158828245028) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 18143619751945) (lf 589852) (lf 18143619751945) (lf 18143619751945)) (node (lf 12175256455500754599946) (lf 1564720) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722695761) (lf 7305793452179133595690) (lf 62129722695761) (lf 62129722695761)) (lf 3178869)) (node (node (lf 1315106069256880132) (lf 8265105207707556298792) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929188018558074372242) (lf 936823494652755976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259417144) (lf 936849884542795832) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1335368)))) (node (node (node (node (lf 1106053) (lf 79168729710608) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 95665833590830) (lf 26940786663461) (lf 26940786663461)) (node (lf 1098999269653364932) (lf 7748434226463977652232) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329366109) (lf 120959433146436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 92368641532038) (lf 8265069165716397735952) (lf 92368641532038) (lf 92368641532038)) (node (lf 1466419) (lf 1080987063388209210) (lf 1466419) (lf 1466419)) (node (lf 141302345474257) (lf 9932406804) (lf 141302345474257) (lf 141302345474257)) (lf 3408153)) (node (node (lf 936836693155233928) (lf 14227767320) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 565315) (lf 1117024657305698416) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 1098986069003108388) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359055)) (node (node (lf 10478164982626875817996) (lf 1080987063388209180) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 131405666967751) (lf 1098986074036666436) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 1062950674377408560) (lf 16577896691) (lf 16577896691)) (lf 89619861536784))) (node (node (node (lf 1409359877) (lf 756683906128085008) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 8265096203806836424750) (lf 31339370061833) (lf 31339370061833)) (node (lf 9076798001593970114710) (lf 111059801817096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056383) (lf 134153707094086) (lf 2056383) (lf 2056383))) (node (node (lf 15944059559947) (lf 116553869918232) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443187349) (lf 1008926169741606984) (lf 16443187349) (lf 16443187349)) (node (lf 1990885) (lf 108861583835156) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 12013756563) (lf 1080983764853276696) (lf 12013756563) (lf 12013756563)) (node (lf 125357547602052) (lf 860280996711710732) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444023324234301610) (lf 129749620686884) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835)) (node (node (lf 1237135) (lf 8264961092519480180776) (lf 1237135) (lf 1237135)) (node (lf 53331750363153) (lf 16376127604) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662549) (lf 13959299120) (lf 16443662549) (lf 16443662549)) (lf 286744))) (node (node (node (lf 1105927) (lf 9150368766067990708240) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 1008906378532159542) (lf 15772016811) (lf 15772016811)) (node (lf 8191345281055680184474) (lf 7231790286609372577804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056865) (lf 14093713490) (lf 1056865) (lf 1056865))) (node (node (lf 9731956871) (lf 95662343831576) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 131955623329876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258181) (lf 134150351650836) (lf 7047258181) (lf 7047258181)) (lf 3162419)) (node (node (lf 5838675991) (lf 954858784151683100) (lf 5838675991) (lf 5838675991)) (node (lf 57729259987013) (lf 115461539381284) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194343) (lf 120957419880486) (lf 16175194343) (lf 16175194343)) (lf 3211625)) (node (node (lf 15033704592) (lf 116559507521576) (lf 15033704592) (lf 15033704592)) (node (lf 102158438020456222141603906) (lf 6789068426640514777096) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 11946229810) (lf 16712130743) (lf 16712130743)) (lf 11678277678))) (node (node (node (lf 1122313) (lf 1080943082922786832) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 8855401025763917086774) (lf 131403384971431) (lf 131403384971431)) (node (lf 15034196186) (lf 76972793659404) (lf 15034196186) (lf 15034196186)) (lf 3211529)) (node (node (lf 44533509398537) (lf 100063880069144) (lf 44533509398537) (lf 44533509398537)) (node (lf 136351858475176) (lf 9150593980134220103758) (lf 136351858475176) (lf 136351858475176)) (node (lf 7986798631) (lf 114354578391076) (lf 7986798631) (lf 7986798631)) (lf 3522881)) (node (node (lf 10330428900450345598996) (lf 131948912115740) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 129207314800843) (lf 891817741525762098) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991999184976) (lf 9002893906963499352106) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3375481)) (node (node (lf 88859811120685952419553314) (lf 1008898683830009896) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327672045651) (lf 1098953083654012936) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200477940) (lf 129754720993336) (lf 140754200477940) (lf 140754200477940)) (lf 14228414548)))) (node (node (node (node (lf 1597573) (lf 963849490866044944) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 1080959575597318190) (lf 31339370061863) (lf 31339370061863)) (node (lf 9003002017000365523092) (lf 7231952413996934955016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1056887) (lf 990899677141106756) (lf 1056887) (lf 1056887))) (node (node (lf 5033271307) (lf 8855401004873196158992) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357025861650) (lf 14227767368) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1153045214564941984) (lf 7231889370199221420052) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391773)) (node (node (lf 1812111379) (lf 16107044888) (lf 1812111379) (lf 1812111379)) (node (lf 1614019) (lf 860280996443275272) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 1062958370958917668) (lf 1925227) (lf 1925227)) (lf 3539279)) (node (node (lf 221199) (lf 6715398561528040243240) (lf 221199) (lf 221199)) (node (lf 8191291231262545068174) (lf 1062958376529264710) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 945863679390810160) (lf 16577880275) (lf 16577880275)) (lf 819744752043212816))) (node (node (node (lf 2483134469) (lf 8855193839290336739344) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 8855401021365870575662) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 104576584825608357357961242) (lf 115457848393736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 120959835799626) (lf 1958079) (lf 1958079))) (node (node (lf 1206980094371930122) (lf 819747494782369816) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772796967) (lf 1117024657037197384) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 111060607123476) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 1220629) (lf 1117024657037197336) (lf 1220629) (lf 1220629)) (node (lf 47834058006599) (lf 12818939916) (lf 47834058006599) (lf 47834058006599)) (node (lf 1639378441600868458) (lf 828753594659766310) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3408225)) (node (node (lf 1318945) (lf 11274764328) (lf 1318945) (lf 1318945)) (node (lf 132506252353743) (lf 630578717038575624) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443547861) (lf 115455700910128) (lf 16443547861) (lf 16443547861)) (lf 1335324))) (node (node (node (lf 2617434119) (lf 100065222246416) (lf 2617434119) (lf 2617434119)) (node (lf 15906201741) (lf 116560447045686) (lf 15906201741) (lf 15906201741)) (node (lf 1810525) (lf 8707529812508821061644) (lf 1810525) (lf 1810525)) (node (lf 141303889133792) (lf 134155183489116) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 13892706443) (lf 1008901980485435416) (lf 13892706443) (lf 13892706443)) (node (lf 3825655849) (lf 131955757547606) (lf 3825655849) (lf 3825655849)) (node (lf 7315693605) (lf 9003074038853966594068) (lf 7315693605) (lf 7315693605)) (lf 3424567)) (node (node (lf 12282159251) (lf 100060390408220) (lf 12282159251) (lf 12282159251)) (node (lf 57729259986953) (lf 134153237332004) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 891806189405732906) (lf 16040943791) (lf 16040943791)) (lf 3178861)) (node (node (lf 417827) (lf 131952670539816) (lf 417827) (lf 417827)) (node (lf 120410953392339) (lf 8117233999950018412552) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781943) (lf 107764488110136) (lf 16577781943) (lf 16577781943)) (lf 1080971124630487086))) (node (node (node (lf 40133852209157) (lf 1008885487811231760) (lf 40133852209157) (lf 40133852209157)) (node (lf 1071961176664260750) (lf 1080963974449463350) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778331) (lf 7453367388276404027404) (lf 778331) (lf 778331)) (lf 3244301)) (node (node (lf 82209907429036952849055752) (lf 116553870163992) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1414197357163462698) (lf 8855446078252865290324) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 16577781959) (lf 129749620228132) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 1269787) (lf 14362001436) (lf 1269787) (lf 1269787)) (node (lf 1053955576127045770) (lf 882810542673657912) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192107217) (lf 120957688315946) (lf 132507192107217) (lf 132507192107217)) (lf 3539321)) (node (node (lf 96218610196615) (lf 819750793585803310) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327672045637) (lf 93467615510536) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200477880) (lf 7674737355146901635140) (lf 140754200477880) (lf 140754200477880)) (lf 16107462768)))) (node (node (node (node (lf 1597575) (lf 79173158895632) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 117659421818926) (lf 57728185999399) (lf 57728185999399)) (node (lf 12618104422856248672278) (lf 8707691939896383438856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974943) (lf 111063962566726) (lf 974943) (lf 974943))) (node (node (lf 11476770955) (lf 1080943083728535568) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177395601554) (lf 16107044936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 876645) (lf 936830091722620948) (lf 876645) (lf 876645)) (lf 3359007)) (node (node (lf 5570256915) (lf 1080977167783411736) (lf 5570256915) (lf 5570256915)) (node (lf 1613893) (lf 891817738707189768) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 114356189265956) (lf 16040960235) (lf 16040960235)) (lf 3293523)) (node (node (lf 1319067) (lf 8264925063722461151272) (lf 1319067) (lf 1319067)) (node (lf 1712209) (lf 114362027933776) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 1098986069003108400) (lf 16309182643) (lf 16309182643)) (lf 927831143100301328))) (node (node (node (lf 4630814725) (lf 783705503892357136) (lf 4630814725) (lf 4630814725)) (node (lf 11342758024) (lf 1008901982364893230) (lf 11342758024) (lf 11342758024)) (node (lf 121510733439131) (lf 129751499767816) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 990902975675990090) (lf 8658067569) (lf 8658067569))) (node (node (lf 9731940485) (lf 927833887449874456) (lf 9731940485) (lf 9731940485)) (node (lf 101717107957927) (lf 119860592590926) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 8117504222524730900500) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 10182981044251920580612) (lf 11274616860) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 98531217785703672605851654) (lf 105013293416468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 1062940778772693030) (lf 16175177957) (lf 16175177957)) (lf 3514795)) (node (node (lf 6509830173) (lf 11274879016) (lf 6509830173) (lf 6509830173)) (node (lf 131956429430990) (lf 7453115184498247565320) (lf 131956429430990) (lf 131956429430990)) (node (lf 8121147447) (lf 15838576688) (lf 8121147447) (lf 8121147447)) (lf 11274616867))) (node (node (node (lf 11208302727) (lf 8264961079325340647440) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 131953610063926) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725718605909) (lf 990868890009763852) (lf 68725718605909) (lf 68725718605909)) (node (lf 3252619) (lf 1062970465587101788) (lf 3252619) (lf 3252619))) (node (node (lf 1187857) (lf 100059450884120) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 131956025983066) (lf 3825541145) (lf 3825541145)) (node (lf 16443613413) (lf 91266444738596) (lf 16443613413) (lf 16443613413)) (lf 3506491)) (node (node (lf 14429905047) (lf 1080963973643681820) (lf 14429905047) (lf 14429905047)) (node (lf 57729796874249) (lf 105015306240048) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855513644349823500462) (lf 93465468076074) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375473)) (node (node (lf 1315073083908046852) (lf 8265096200508301541416) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 120410819158163) (lf 747672307484622856) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528440393833) (lf 108863999754296) (lf 66528440393833) (lf 66528440393833)) (lf 1116999921649516590))) (node (node (node (lf 40134926082057) (lf 116557896908816) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719377) (lf 15033172026) (lf 3288719377) (lf 3288719377)) (node (lf 1827035) (lf 108861046964236) (lf 1827035) (lf 1827035)) (lf 3375377)) (node (node (lf 88520417976457) (lf 8321974296) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564847) (lf 1117009264142909524) (lf 1564847) (lf 1564847)) (node (lf 62129454243913) (lf 891813885987192868) (lf 62129454243913) (lf 62129454243913)) (lf 3211591)) (node (node (lf 14698111123) (lf 16643981340) (lf 14698111123) (lf 14698111123)) (node (lf 44535523139599) (lf 14966784056) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153054011731837136) (lf 945853783786012720) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3391869)) (node (node (lf 100617059360903) (lf 8855256906177794457646) (lf 100617059360903) (lf 100617059360903)) (node (lf 12544308438262509879364) (lf 882780298319101960) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389615707) (lf 7674755369545411149892) (lf 8389615707) (lf 8389615707)) (lf 1117005970372755534))))))
set_option maxRecDepth 524288 in
private def p25845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc6f180a118e602a46b2851b03a2132476786a90cbe362c3ac85690a69000e1c88df1099212cc25884ad000634040e88eeb1bae13840228def00523bbc653803b1b921aec6a184eb1dce1a94355865b0cc21d0c38e83130a3212a235dc3911be2000c25984b11a023bac6eb80450052372476286ba8e3b1c746f14dc98b0a161c6f481331b913b7e30783fb0b511aee6808eef194e00ec1c88df10006074426481e50d4a196c3a186bb0d56198425984b11dd6375c022802909c237bc2558b7f1dbe359428d8ef11bc60c4c04c84a9049213a412e8ddf04160d2419683db1d7d3bc626484b1095a1c7638e83789dbf000c6808eeb1bae13846f78eef194e00ec0e884c903ca1a9c32e86c9096612b46c585691de23b7c1464ef1808a037c0454eef9a020e446f88003096612c47758dd7008a00a40938dc90b0e044c26484e11bde3bc40f081291bd23bbc1f6832c83c307440f04ef19d8a3402766c1d11d993bbe18a86a50d56196c330871b0ed20f4c2d484310c1e37ac20584709ddb146429a4eeb9a0200fc18781d1072237c42648eeb0086329c77681409dd7340401f81d100060e446f884c9096612c40148eeb1ddb1be433286ad1dc53bae1878141064e329c1f881291bd13a1628d85348d630d246ef40038d62340401b8c730006094c6b240038d62340402f8d43042a3b946f781d300c2377c274804f1b16097c74280029dcb1384680803f1bad1ac63588ee51a013ba63b687589dcb017c6a181d309923b92773c1d309923404772c21503c91ac6680804f00c2377c352865b0d62017c6a181d309d208540f88ee51aca097c6c54ee5895a12cc0308ddf09d2017c6a186a50cb61ac402781d3042a07c476fc25d04a10e4626484e31a02375c187803f07223b7c770c6ad0cca1be41914edf9a02138c6eb803f09923b7a1c8cee11a02138c6eb803f03a2137c6f784c9096212ac1ac834f06ba37946ef8c1b00c20d1c1c48de30a320e44771cec503c93b8668084e31bae00fc18784c91dc20d9c1914ee19a02138c6eb803f09921be433286ad1dbf078c762c2271b150e4635686650df234042718dd7007e0c3c2648ec5194e0e441914edd86f60e246ef84e900aa0cfa1c8c4e31bae37b425984b109562dec5bf8359069e0d746f28ddf183601841a38043072200a474f810501153b1635686650df21a9432d87051a02138c6eb803f061e37b426484b109563b746f1832306b20d3c1ae8de51bbe306c030834706f60da404b8c7300823b1276ec4e31bae12c42568edf1dba0de276fcd0109c6375c01f830f09920c9a76ec3f307f23b6a38ec71d07f60fd476dcdeb087637a238ec71d0ed23aec2d4860f1bd53b562ec815f059d0d9e1b38ed51bc50d9e76d84c906ce1be433286ad1db93b6e01f8d0086cf0c3c26484ab0126009400c83671be2137c6f78ded1a0214641a78ddf068e0dec1b487050cb61a943ab81e30a1214d21b3c30f09920c9c1f683f11bd23b6c01284af00420fa4218830f099212ac0498019068e0dec1b387050cb61a9476ecd0103cf07440f34ed59daa3b6e6ef834f1bd93b666f48ed788760fa276ac4ab004a00641a383891bca0d646f64ed38e0a1de43794ed19bbe0e241a34ecf9a023b3601b81e69d0f3404049802500223b34653832d09c237bc28c831309c637c4264840b080e37ac6f4860f08663a8c743836a9d9b13846f784e31be237b426481d100763b04354865f0eb2146429a8ecb8ad2362a764c0190022022a763c7050ef21a92762c10101151a3e1878141194e19a60108011028d050626c803d07fa0c9a028c141027e00340dc814b031e1a5434b866d0cd21a7c347819d00a205ca761c3f502360502760c4db03cd3afe2ec815f08553af60df819d09121a7c3c487349d7710c421d8de91d730c542c2811b07a53ade0e883ed080237a408d81e71d6b0504759c6ab1d631d743444eaf89ae00dc0e8831303ce1a94354865b0cbe1c1433b875906d202d429a837b01be15841d583c31bc93ab6024832e9d57053c2de81731d53179c753c6930e7e1dd2752c5510afd3a860d181a104f218c416845838aa609e2048c14d0b7e0af42f386d50f121dba047c091001e023a24dc47d093514ee18d8ea08a6f14ec24f85368afb15f431385829d47146429c4ea18a5a02a41bb4e9f824a048c0da4e9d8a221d363a686b09d3715741cc4e9985fe09da74bc4830aba0e7274ac48307313a4e3c4875e9d231de43824e8f8cb61bf23a6c7790e99103618b840c9d1b1de435d47078da21c1a001c0030002146c1244e8b8cc21c72744c4e9067d1bfe32e874e8da3197437f46b38d661dec368470b8e161afa743c7050ef21d5a742c6bd03e13a0e18b832e881b138c206833284e70bfc139470b8cca1c2a35ec6b30ef61af2740c7790d6139fe39d86818ec61a020acc15902ba00a273ec15b02ae00a273dc47f01a6033c01483df08a2113c29583769cf3031c13f80f49cef01ac1044e758db61e243be4e6d810e022401447d7869e0d7461541e383a2078a3d1ce6d0fae09fc3d14e6f9cde39c4739ca9d076621d2738c3ad07462b02737cae3110e0ebc54f4e6d85020a2c3ca4e6b80c6019c0da4e6985020a2c4274e6780920cca5dbcbb71cce00b40188c489ccf2edc5e4803717692ede017803500762eda732c1cb060d) (q (ReplayFast.packedGroup 6 0x1474757465d863619720a0c30f02813c1e26b8ecc8cdf0c6c337432f862e0cba756c3171d59196e23f865a8b070bfc2c1427585fe09d213dc2ff04f50e76241839c889b11fc226432d862e0cb2199c31706650cae18b832a86eb0c6c1ba437386360dca1cbc483072d0e5624183948737120c1cd42cd85fa0b32168c2fd05a10b4e17e82d284130764104420583b20812105c1d904150fae18e83ea87cb0c741f2420383b2080a1a4c319069110be240842e885b1204216442b890210aa165c2fd05950b3e17e82ce853f077414f425183b609421a3c319068d0d0e18c8342868b0c641a2437786360dda1bcc31b06f10fa618e83e8884f12042134429890210a224bc47d092d115623f845488a311fc228444f88fe113a229c47f08a5125623e8494892711f4249449988fa12621a5c31906953afe2408ebe9dab0bf476a440d80961032782c7390d231dcc34842778406082427a82768d731dcc35c46d78ee61b5a781c06303693c062a9857a9dff1a2c3b542718c7209c40da434b80d613ec1a54efd81b203540144325861e0c92775c4750c9e122234bc64f08ce04f477586971df1331e66383f507e232aa663ccc707fa383276dcedb11760b644d44edb85be3b6a1f3c31d07cd3bee17f80d10b053be60de8ef782f2063277ac0cd03691a76378869c9dcf072c773448d88ea1232198c04506613bce7088ccb07f2394a778c54f0a9a131a777c7390ee31dcc3b84eeb88ea06fc2338488916f0b8417182db116d23b608886f287cf167c1f348c791da231a1f3c13307cd3b9e23a864f091217e418449b38a36025425482490e961b0637186c091db0b7c16c89b2918f23b416b88c69dcb3b8c02f82089dc713e427a8638852b075c14a4ee187e6309276ec31d07cd3b6e16b88e08ea71d4c338c7330ce13a4e168815b01191b0e74986c29db3031c135427985fe09e276bc4cf0a213b4613a8ecf8ab6155c263424b83aa02541254ecb9d9638441ab8df89d970d741a88e2a9d8b0d7426783249d7b18ac31185f69d7718fc3094eb780723a6a757c1d50132092a74dc4d5064d1be639986f89d0f046c01d83f51d823acc09f468b8e661a2a73bc4b5096e182270ec4ad095e1822336c4fb0cd90e6623e83b901a60e626e4c0d102192df632183068ffb3a343524759839a1a22367c099049104463bc86ce821704440d1810a8e9f034c084473d8e7a136c26b8e1c8e7b34342698d0e823f047c37a470580660c8a14ec0291cfa0a7416746fd8dca1ac63c486c28d2f1cdc347c7810d2d1a26068810e840f0764103466f81420dda336c1d91ced19ae295837706e6008c30284c68ccb065c079466182f610e232fc48301ba3a6a32ec0a106f1196e30283dd08a117e637685f58e7e1cf2299c1cb061512c60238e9f00510cbe025832e83cb13440f24393814a12ec25a82508723020c353811f8ef619ba001c0031bd9020628c8de280a3040406040038006306c680822d023e02046f184c9072613846f7851903c61aa432f875900a23b2c29940518006306c680822d023e13241c984e11bde078c35586610d121a9432d871b0e0a19640408de3072237c425885f518e601241298d650132014419645f58c1e37ac28c8313012e0144207836a80a30fb428c81d106262df43078deb0802102c6f48ca70b0a046c75b8eaf00a205ec1e9440f886211c21c9c0031836340411681d1023e13240f280031836375c1ae811f0102378c18984c91dc10c862fc86250be9047e0188d0081030c841c88df1096212b4040830f062a375c6f484e11bde0de421d8deb0c1e1ff2040c3210006306c26484b1095a02046eb84e11a0237bc116837703c61a9432d86fd0726047c6f243938ace000c60d835f09921a9c354865d0cbe1d3c3ac850f094614d20a8c35f1b91047e76e838906ae377a072cee90d51020619084b1095a02041bc40858e4a1e24346408181020e446f8868f0642000c60d835d063e12c425684ab06ee2a5c20784190792111c1eb81371532021402780550d61021600183911be20c8460d835d0cca1bcc32d86fd06f61bd432e866f096212ac7448ddf01ca0d240a7806b010a08846a140e58006306c25884ab16f62dfc5be8ddf083a0d241c9872500d201ac33681b51a861a340db822102de0212040c3911be21a3c190800318360d7433286f50cba19bc379865b0e361bf425884ad16fa3a1c218843b1d7637a42c283d3079e001c0a8811f06ee3b746f28457152e11b44b38aa3153a06fc32084891d7a1ce4072866b01021a440b74e87864212c425683789b9303a41dac56707691a3e1fe83f707e2329c6f58de902521a3a332c4c9096212b419283f707e23b6c1bc43218006306c1c88df1099237246eb835d0642000c60d80a118e600b426486f90cca1ab4680822d03c537260018c1b014231cc01680a91aca0754049802100320e446f884c9096212ac2708d011bde08b428d81e30d4a1aa432d865f0e8619dc3ac86bb1bca37246f58e871bd20c542c284a909d23b42743c4b1095e100476b4dc98c1e14e235dc02d01d202d2347c4b1095e0fb41f88ed880071a3c0018dee86cf089c0f1400389920e446f8800309c2375c1b383210df219943568d0103a23b94771468f8d763402190c30f06420fb4347471d896212ac1a346bb8a62000c1c884e51d0e) (ReplayFast.packedGroup 6 0x3a6a806c6530be5402e06680cf00513c86790830aa01305e430082f8a00f175c16950058c9e07241d7848ca007171c0aa82bca00311a40c74fff829e16f420f4ffd8d5e1a8a622cdc3188a08946974ffb845233d27fccff91ff6340c1128d8c9ff708cc1168ce69ff32ff460e822717c53fde2348f710dc23c227fac48d1fde1b6636c87409fe739f40148299059d3fc60ac842c8963027c0ed84b09fd30b747f44fef85ba05342df82bc9fdb18042a287469fd716f42f14fe9829a3f6a096c131025a06d27f3c3df08dd3f96022808c9fc7246c23488aa9fc30e741df4fdf93b626dc7b8893e9fbb05340a78a589fb7191c7aec1c51eb93f6603d8f8a9faf157406e839a9f5f05547d74fd585f63f4e36e86e69f9f2ba47e78ae49f433e841914f1d83963c727e8c60302fa1b6c17d4fcf875a2a827e6c88915ca0ecc574466583761a0c34d86649f9703640ff827883170f5c21540e382f206ec071818b01c2039c34f869102d5038e34c86950d22199c071816a9f93014c0f94fb18aba3ec27e3c07b02e53f160ca82fa9f8717fc30a4fc1850615ca7dfcae508d225fa7dec04301153eee0ab82ca9f731c4c39d4fb788ca071474d4fb582be10b274dcf091d36184a750c6411d413ece77e82789e4f150c7934fb181ba09e27d7c5c705753d867b087109f5b01bc07a4fab8d221a7a7d4c24d1d313e9e36d866705f2052414782ce9f4b07d413a82730c6206bc1684ed181ba3b427d1c67d0df51afe33186be9f4314447cfc6ff0de93e7603781e904853e6e74d8f089f3306a40874f97808a0cb27cac6910dd20c2a78cc1cb1e313e4e184818f1f231a6c3764f8f9eae0c927c6c65509353e2e0a681728d0b142403e86848eb719f43ad4f898ba218e22ccc5990c713e1e2a582689f0b1bfc3534f838dda3e062fa848c9eff00e405c4f7d8cb23dee35281e69ef305e40c74f778c860c227bac1bb0a923dce234864109153dc60bc860105f53dbe27183329edb190c7b5c3091ed318547b3c75d0dcd3d960fa82d1035e160a7b1c7150e913d8639384209ebf01ec07a4f278186065c7934f5d891a3c140b94f5b80920cb27acc06f03d208fa7abc6af0df53d5604480bf02153c361838f0d02e53d4e73e82d09ea3032c1c24f4f8a7e131a7a6c0bf017a00a27a5c45508a60f5c2394757866e171c0aa84208a9318040bc84690c8206fc23a87350e6e1b6c347875d05f60be40c6818f0c2a184c3c680950a36161c08c85350eae3a34088874304920a542e285490e8d3d261d9828b1e313d1e064838506ae15d27a2c27f018e0c2479080f28f0b151c1408f250eca15ca34ec69d0f093d0e0be860305f53d06128825a9e7f091c12d4f3d80be081a750cea109151996332818e9e7713841954f398a8a0e0a79bc07d01e93cd627d83489e6706a40844f3182f6118c21cc5ff08713cbe7838f2d81ca14e2795c13d03193ca6318842c9e4f0bec1238e989e4b06f4791c64d06113c8634186ec9e3f034474c4f1d8c9e0c2278dc0d11dbd3c6632783091e2f17e42454f158ec215d2789c545066e0e123b2c6ef0ec93c460e684969e1f073424d4f0d8d261bb2785c17b0bfe0f2c21b4ee58e1e19fa76fc5531d313b462ae8e989d8b152c135468581ea1a142ba4ec18bfe10da750c6151d371d7439b46a18df21a82360c6c10d453a4e0ce87488d0b1a143b24e898aa20e6a743c0c901e939ee67484d919f139e632089b388d23c22463c0d504e522de2a982748dc31b843a0478d8c26134c30a478b819a39ea138c2ff04e11e260ea89b2853b0bf414e478789be150213bc1d904ed1e0617e8e928eff0bfc768477b83b23b92244c64709111de62698ede81230b74048477380663b123b6c8b7118d1da60e88e868ec70c3c74d4705861e1c12367c51d0d9d198623b86608e7f0694750473386223a22398c03b1d8107960e881e48cd70c6c335436789a20d9a0efc1d103bd09260ea824886db0c4c1b646f1838e39e2245c47509150d06188834083e7074c0f941ef83a607ba0f8c1d303e10da61898368852f075c14b4323861e0c8a193c30f064d0f4618a83d0867f0c4419f43cf862a0f3a1eac31507a910d623b8434887311dc21c438388f60e0a377c6f10ddd1b8637886e08db31bc436c46c58de21b12342c6f10d09067639f819c8d371cfc34d47158e7e1c52371c73f0e611a0e39f86828d271cfc349400d8dc60032357c6e30d5d19f6371867c8ce71b8c33946638e66198a38cc7330e3119ee399867a8e3f1ccc38f47618ec61d82389c7630e251c8e3b987228e4f1dcc39347038ee61c0a3aec7810efd1cbe3c0872e8dbb1e0436e47478f121d1a333c7890ccd1cb63c4872c8e4b1e24392470f8f121c3a36dc7890db51b563c486d48e971d743b446cb8eda1b2a33bc76d0ced1b263bd86c88e871de43a146598ef2196238dc7790e3518863c586208e931e3431047478f0e1882254c74709511d163a284a88e871d0c25446a38e9612a2350c74909510676351819c8d3f1a840ce46678d3e0672006c6670019198e331800c8cb31964006443788ee10da20fc479083d107623c841c884311e4210438788f60e1a1c0c47b07010e1623d838486d70c4c1b543d3862a0f4a784c4750911121e23a84869dd7072c7754331862e0cc2733c3171ccd14ce32785329d5f))) (q (q (ReplayFast.packedGroup 6 0x2d6c027805f0d9e0cfc58e854706fa00c4361808296432d645a88b2516412ca63aa86af03c12c9617e820d045608b481282ef16352c865908b24964f137c2dc84bd0a812c965898b8896432d4458cc03f20e52c5e1058b1589561d8e25a85408ea33a9c0b746c385063f043618ed88def148c33746d189be16e2350c6f70b0e1d2c2d342a3807e1b440f1429184724092089c11320aa0a445c28b8b16922e3427482a3163a0d5c1168031164a078a151d055170a13a48128239041a2d8c5bb85690bc207847c2850c8523044c151905917560a445aa803f0d422c9c8128239041a2e0c0f185e10da31a9c37f90308d4300fc3a8429197562d442c382fd05fe0a44106822d0406081481286d1003212d428d8251162d0a8e08986a116a62ec45b9803f02660a8c3b18ba28ee7028406046a1a0aa1a845a58b6f172e00fc09982a317221d8e10683f103c61ab437c87628d430d3c58c8133054608343508b55174a00fc1f886f39f1e078a350c2a3041a04cc1a784e9061e0bf417f8291169e16141f886f3041612d425b829f0042049c1288b3b168600f40ea851b0d420c92379c34f061e0bf417f804f0032006c02f829f162a12f43b982510de62d0c0ea8b9c85470bf417f8203040a006c82d4291807e41da089d05505fa0bfc148811305462c64590801b00be0a7c25b8595040a2e3c5cc8b2916ae083459a4b2196320bf417f8203041608342738b2116922e340f08b258d4e1bfc287856916c52c8617e82ff041612dc14f8127040608340998b2116aa2e945a0803f03ca0fcc7c74b2185fa0bfc10584b7053e049c2738203041a04cc5908b4f16760fcc01e83250dea1bfc287856916892c8601f8b9303c92c6682a82fd05fe2db45b78b4716ea00fc58c8203041a079410684e90d4e1bfc287856916bd2c6601f805f16321d46116907503c50a8e1518b8f054e2db2151d055069e2dbc1538b9882270bf45c58b9516a62ecc5d88b73061e00fc0998595053e0aa45d182a30026044c0108b3f17020fcc0f386ad0d161be409f83251d6e05a41a68b3901822c940808b9e85230a445d54293812a02d2148c29105262e245d68751007e41545b2820d204a2c8458f8e8f069e1bcc1915077869e41ce0f18b938d5a1be41914b65807e2d3482a81e30d5a1a9c37c86ff172615a45b2834f06452e4e2878745869e2e4a368c751007e0c3c5a681d70e8a1a8c36886af164208340f24b21a0aa0bf417f8203040a40940278019096a2c7c5908377069e0dec3994b4da0aa0bf417f84e709d2082c02f8b1e8ea3146401f905503ce1ab435486f91dd20c8c29a834f20ed0a4e148905516922c545a58b55069e4094274820d168a15a428787511dd20a4c7768b4c852741c47428b428523415417e82ff20e608341168203040a2d245a58b55009e006425a84e700660d741288b4305222d341bb837b0e663a3c37987048523146c18781d705fa026419186f30e8619641498291148d41ce8399058a0ef15a45b25073a0e62d4283ac3570d5a1be4382507397122cd659a83570e092cd60188b34a0e30bfc837c52d0152094259acb350df541b659883d0973b13a41888b9c96272d6482a8b130992138c27082ff05fa12ac102820d0416017c256801904a212bc00d829f20da013c5d58b9305fe09445ae8b5106ae00c45d781d509d20c4483781e50d4a2e7674787430e66147428d837b06ee2e72837c58716e141b65948b27163e2c9458a8b171632146c18884e903a2161c3a186a503c141ae7c2850ea0cf146c3a14b139626419a834c51d06d1419e8148b2296272c4c5ac50659232418e16c8a60966b1abc0f24b1380de415417e82ff065e3ab4741800f0022004c01582030416083425a84b704a20a7c5898bab17262d4459e8b5d16e20c4402a81d109a2025408c8b34a0c3210c1408886a0bf12d41bb505d845a079282dc4b7053d416682a8b92a0af00c40f24b2b8c520bf43198b2a966711ec065819c965b0b6c4064b2b85de16d42f74b1385fe094459c8b3316262cb4595835700aa0ddc0f2837b0d4a3a3c3994b358cc6078a598c71f0d592cbe2c6874296572ce45958b3316622cd45898b2d165e0c440eb811900aa02640f286638cc61ab282ac2fd05fe414e27d806b04153a8e26b81e701ca3a8a828c08b209f0064060504d8d4a1ab43548e910cf63ba41b480b5075614d2825cf910319412604b86ad0cf602e2823c3890a7541160308348a087026428e836a9ccf138c73350418b2616e281fc2610ccd399e2048e6682670bf4099859f053d40f629185409e7f02b479f503b8cee02d281cc43b08e11d7e3af85749dff161c08c8eff052a1b4c088868b0ece04fc81bc2e30b4d3bfe16d82d9027e3bfc2d3424b8a36092a33bc6770d5140d635386ff0d523ba426885690a6a128c286434186ae13a402a8340a067138c1984eb3807604fc75981e2a0630d3c2748ed6a05f163409083d0a05b079c2d3902b8e961aaa814c0451d05409e31486330bdd409617e82ff2047017c1014fc18a8e3f02744c3bb1d1140863008746a03f076c0ec82748b3b19442bd45998b3a166280ec6010c293ea60148efd1f51406e01d81dea033138c75650179d3209e412781f9098d4056312842c9f1b07341de8f8ca02714942a050118c4a18c42bd500f8b7a053c2104e9b8c82) (ReplayFast.packedGroup 6 0x74439844a9896a081a22fc52d06f10ed6265872902a33e140f1407380920114025802b0022003c27184e1065201cc0a883f51882003c008802b02a20fd4643800f002200ac0a883f5076a34aa207c23319f10ed60078011005605441da83f51cb90ed60078011005605441fa8e5b045a13240f186a50d5a1aa4747867b0e321b2c1fa84ad08be0ddc1bd81d7081e0ed420784ad16d636cc2b4828d04ba3d021dac35f0769103e073840f163a369a22fce3d1b82039c1e6440f81ce03a46d943cd812e02d20a8cccb17aa12b426484ab18aa0f34207845f192632ec116837703c60dec35286ad1d1e1c640eb8cb507120544662445f895a13242558c8f196e0de41bb822d03c61a94747837b03ae10c438d858508be0f5420d8349195d117e11681e30d4a3a3c1bd81d7001632bc11681e30d5a19ec35d83891979103e66b8c911972161411683cf06f20ddc35286ad08620dec747871b0ce2075c65983490712106c66183d506be03a40038082879b0f3466643cf845a415a1e6cc8f0a32025c11681e30d4a1ab43548e910cf63ba40c3836b0d7602d429a853906f610c422f80df0ac20f0c2388cbe82c7159c29a4073895e12b426484ab0056004c008800f062a0f245ad8163081e01cc62b8c4918b207442c2905d0d4a3a3c38d83cf18a614643a184e918a20d2420d83cd189a3afc14f43cf86f20ddc218837b079e075c20d834918a101ce0398ccc879b08b42c2812120da415a039c4ad099212ac6478b65045a078c3528e8f095233140398cbb06ee0e241bd81d7196901ce11681e30d523ba4356867b0d4a3a440e88315012e146403984ff079a0daa254c22d03c61aa477486a503a20c542c284a9196e13fe28c87430a6a13fc54b44a98b0a08b40f186a50e363a3c1bc837708620dec1e983cf000e106c1a48733195d103e2648bdb17922f745da85851e0e1a94355871b0e9616a42d3860f0bc22f5c5e782a1179a103c5a34163895a00ac008800f16da058c5f48585023612a45ac83d308620de45df843308e22f0a254cc3f0b0a046c78386a50d561c6c3a583d30ef210c42388c3a82c7161408d84ad09920c545bb876702c6074411681e30d4a1ab438d868b0cf60f4c761843103120de423880731c6d058e2c2811b095a132425581630e3e2e120ebc4e906ae015419f4187812e14641b4416382c61a1c38d8b8682c71dac2c285a70bbe178469485a902360c54761813f030e058c5c28e8b19f61b4c0eb82950952142c54b44a98c7a1adc5b184eb00a607c4254825d0a3609446714b63857a2d8636a86e5060d1d9e5b08767044208d41068b8d16c62e2a5c6c4ab04122e2e1508cda96c70afc7fc476789562d842c2811b17161d9c3b5871b0d160f4409f841b16c605a41a48357054233fa5c5c4c90b0a169c2f082a100052e1e2c2811b170b0f4420d83491a260d5c54b4b61845a2d825c1c3571c592dde2c2811b18ba08b40f186a50d5a1aac38d868b0e960f4c76185a90862118c5bb4b8189d63f225bbc47119052db65b68c8696eb13a41ab851096e70d7c2b3850e96df0ee41a34b6d9882046c264802b062a2d9469581d1045a078c35286ad0cf601cc5b68e4680e7025c32c80b500e62a5a5b6ca9706ae38f45b5cb1d1c5d2d961af8a968e670d5c3994b6396be270a5b0c9cf16bf0a841224b5b9996396c08d85851cb2349c0e88b590e620f4c35584310e961de42388e5296b3074439086af0e612c7625684ab07120d1c00c8376894312840f346b583e20a3436586b496272d445c48b1316392ce63248307167e178a589c4dd007e0fb45894b1d963a2e22359c4db0b0e078c14a81110d4907be59c86a503c6128424e82950d6607ba59cce8102222ce258ecb51163a2cda5abcf7716a7199c3724b1d96962c741fc8b3c963b2d2c59e8ba707fa2d4c26e803f16ae078c3528e8d0226074c5b3825f0d9e2c7481c8b9a96af044c107821116d60ab45b04b55837a3e4a5a9c25316b92d3e0808b24968f04845a34b4d89ba00fc0f34b4b89ba2d2601f8b12968f16341e94b4596661d225a1c25f16cd2c4e58981e6968319242f1830b167f1bbc3bb4b3b8c920c2a59cc1ef094a0a5259ace8103e12c960209050963f004c01080c0963b0fcc5d04b1b83c62c4e35686f9064d1d8e2f085a68e8b0784072c0e50a691ca6274856706a6143a383c0830ea6143a361c56d0a1d1b06274850e8a1b1c1c1b442a38c1e3a8a08fc033064a047c04142918a3a1b0475741139626044c14884d1099e2d22148cb8b09ba2d4a089cbab16b22c4c5a8811320aa18a417e863305fe1d142ee82910be2137c58d82a3170a1b0c5928357096a2c7402f820a85472c6c82a82fd05fe00fc0f182a30d4e1bfc286806f0e52139c12282048a1b415417e82ff169a2c7c286805f0ac21d8c1054b1b841a08ac116902516350a465ac85dd20aa0bf417f829105da08142738b350e5208b45914729807e1ca259ac2ff16b20bf4176820509560a445899055170a2c7411683570d851ca60f182a30d4e2c7c37f835d1dad1c161ae87048e271c4c3944b25a0aa2e1427481e10a821a9c2b08b218dfe14323a2cb5916262c845c490550e891b0e5ac905516262e1427481d10a620bf417f81e10d4a1ab43538e8d1d1e19c437f85110a1e15843228541096a148c292820b170e)) (q (ReplayFast.packedGroup 6 0x32466488e1b06a637f284ac2251a4d424e36486a6843308cc10c822519bd3a260a7816c8da7071436985a50c323a227dbc2ed1f6d1d463a885e2a12318047d3508f878215f2846c15f05a5422e0bc819c8ce707d411e434180aa0d043398082a1130d34685456f875a15ba843c19f08a13d867b0838494eb0b8c16c8a749a3f324c68f4085810a05ca842c2db01753c5e0fa8e0b85ce08f2683cc911c15324e6498d06986b053c8424be7986a08cc1138be6889b114c226817f1db930d668f82251869369e3278f171b4d421619b85bd08413fd60e28ff4a107192c2464ecb83320e123ebcecb0fad15be282856ea1030ee4787456f8c9615bc246507f987a15a461f507d9f5605ba83dc12f036941e636486a703c141de3058746a0eb30fc5c18e58a0e700c41e7835700aa0e420a8c1510d813a9e0b98ea70bc541b60af82d0a0cf00fc0f14b35966a1a9282ec01b011519e62788678a0b7068424d5017837a2df2763c107202e042a397c72f0dcd19de01b829306d719dc0f141759d8e0daa0b8c175032205c282cc195031932e636b8cb8a0af0ff45a55055868e0364139504d9eee01ac2ae8c58a07324041718aa0842f08c410b8cde9be719247864ddb80ce082260fcdf3183e0d746ed5035808a022a818cab9156225bc815c4691e893dde03582069d532f7c10d8bea93bb27744e34b9d8b7e3aa4732474d81aa3dda287c4eb173a1d342874b618c92070c5b04e099e8a24c2537c14f029a29ba3ebcc3d0fae3092661c5691c1133066618cc099ab390c2b48e4499a732b46118cd4998715b42b58cd29983330c2b48cc0a02f07341df5001854e13925bbc30716ee1ba27fdc6270c6217da7ecc0110032023266ecd270436337279ac1c307423cd202ec05f00ba0b4a68bc1c509191af66978d17069e34320f8c6bd03e13f062ae83c29a4334842b58fc09a4334bc2b68d209f930e3c03583469f8315a468f411f80aa047a5b0cb611fdd3ede31386310b6617c25f2c02f17c93c360e18f0c9f6b349c2b48d289f5301bc0b94f9383863cd27c3c6ef060d3dde04f82729ee70cdc2104f6b83960e7c79a4f6383963cd27a4ce8d0d9d3d1e0d781069e8b3bac2fc8da69e6b193c7c18da69e671d4c0414f15825a0faa789c6270c6217ba785c67b079902de05b848c817716fc2f340b78e7216fc5bb40018176000405b473b81a209ca2b7c73b0ec215ba777c26f0abd3b5e0cf81a9020d19be1c5866e9d9b01841a346b78d6e0c8a761c119177d1e2e0d4878a98930ec4624474589ae1d12148c31305213ade80f8fa89d6b3b3c80b429d89860a723b1c4cd0ec53ac601b83b496e7132c5b946d38c7a1b4a0b1c4cb02c53abe11390349d5706fc8004e898c823eda732c1c11fb11e1632687849cbb071c7a2477ba04a1dea629c1bf18a5392e01b81e29c6300ec0f1472989961ca2712c3a31e2507260e48f4888c31184785448988ea1222682c4dd1a09309e0ad8c26970308845c04e23837a3dda6fdc1bf1ee537de1878eb68d9f07543674da78c9e3992688c0d31d11341601f832299f7067c0d4810c99c70d4c1ac8d048e0b133c3824b4989ba0fe45a44cd79ff2088c1188bea99a3025428d8248998b10ec1bc4cbb8bb23ed265cc5bf057532de2458fb9070932d6318862d0b423bc2640c069068931662798346985b01940da4ac1985a22141d28ac0985b0ebc1d0887c985330a41d783ad110d30a644283b115c5309e0fd82d0870f08bc11a8ffa81df032c2a5838681d3309c61480e901de31b2614cbc101d63012613cdaf1866039c6404c2387ee0ff46684c219842308c62c83571859308e6108c2918460d4c6134c219842316465a8c2c984330a46104cb598b20d7c6fb4cb385d20bb41024c2d985a381a62cc35b18b1324e1a783591a213246648834f069a392a648ce3106b2389262ec4eb03e131661ae83511c4530b61af83551bf530a66168c35069e30a2616c359069a30b2241c48301a606d262bc1c302dd314e22e8f0898a306f40e381c3100d31362338cc89893151406486ed0dd61a0c38a87611e8e03d25eec555098d110e053844306f12f6e2da8320979f06fc0c64bcd837a3de23a0ceeb050e1d043778532977f161c14a4bb583122ece01d8eb503c51ff6268850e8e63074439887fd0d9d0146020809f00a127764f583a113b92ec608c82948e0340ac0f146f3807e1bca339c6730e012e962708eac8d87134411386c29747075426590668df7097c35a467d8df619f41494367806e0d9a19fc37d067d2e7e7488186973b13ac029822103e12e660e5864f061617e47754325869e0c925cbcfa306452e567b1838497271a340b94b91808608e45c7c05f01192e362688ecc867f0164278833e971712b481442e585ca3aaa5c3c48109061de251acafd050228d25c2c47d08fe11ba5bbc7710bcd18467b38610963700fc58d4b6d859e0b4414d81fd098d2dae0658f8696cb0c2c5b1cf150dd52d6e7b3861296b3003c2558e8286e7148c1b9477980c20d123b5c5bd029e1924171830b0dd21a44393877102e61d9e21083570bcd1cce32185ff1ed5162e2c58601052d1c7e0ec823c8e3301ac79a46d388ea11942d284891dde178a35dc6510bed1ade7cf850e8d17067c799467980b207c2338c0970a3241322efceb10cf1169e291837689ff) (ReplayFast.packedGroup 6 0x2bd45748a6f097d1f9616a806f030639b425990290fca105421f84188fcb1f6c0b38af5097e05343f24805809e04043138f0f16091f6e40282810fb52c160278089017a040425c863701f218d407f81b5160a052403782d515e92c1638f823d1cfa24b257ac1671f0237cc7044abb8c920c1a25cc31909712ae64c2902b15e92ab67df8b0c92df3efc57641298252051a027c04f1572042c2bb851f12de0ee4582496f809e2ae40858577073e056c28f8631160a091411f838f03d210b416a8aad12dd0ae60a682b8957309640274a15957640ac4b8496f8a8213843eb8a1512de40ac55c4aad85aa150427087d7142a37f432581cb21060b9c39c89f90dae3fd48018aac9f930a045134c33986611526e7ca7712be40ac5384b778502289c5bb85bf21c512e618d84b919ab034c1cb4b778c922dda619c45307be11ca53acdef0ad237b2475ca7511b60b6c475439180620e440ef4c2b9a0237bc6eb84d7163124b60338f98879f094c6b9404f809e4394035823e87172bac234897c82ab0eb4874404f8c4e013c7878155048a0b540b3903106ab0e2c1aa835f06a630aa1aacc3d06aa38aa1c5cc331c420d5c721416799aa15b42b58e58809f055406f820d0c6e18d431390eb017a03ec081816707723c445468f87160a439411f82451d5a12d4294804f0036019c0f48fc903f60b540da82ab0542060c23687d707163fc455b438ba0fe3ed41e78ccd006207440ef8dcf0d49059e0aa90eb077e0e2c1c7839f01be24b40b343cfa0fe0f3c7da4f819ec22bc48158b0e97070a048158a4482cf0914173820d04a60aac15090e5047e013c0f4909d20fe33347da89331706059c1e78f80a13b42747048f6316c229c2704c7671fc638225c1d07f199a3ed44998077203607443528b831b9f38e46bc8dcf0626026408c8658925b0b541224301860224b2876cc271fe543661718932925b0c0c1718767125a24e447d8475091a16f486c50eb84b6439c00c90e49f0340c44fc8f811ec63d827c0c64501761dd47c090e98502288a5c1c569170535de239846f080211526a7cd7704be353a873c52904a13d1e6198e0506ba390a49bc4f30685056e0d08f4680db033c0ad806c91b7236c49b4a8d89562a32872c23f048a0b9c7cc49f9850227e2871c28113f5232e14088ca94670a045194ff1897e2d8452f44bf924e24e447584bf1165236e14088da9bfb0a04467498b837a070c4598281114925761408a0c92670a04468476792620a0446b45e39a262fa41ab8d2682ab15f47c690e3017a02fc056854f0aa218dc31a8631073e040c07d8245047e37f416a81d903d23fc41738f9900ce06d40aa8f63149e241c5b08ab282ab05dc2a18f630bc6190c0aa81c316fa1bb434d8933031e3efc3b38ad4926725744c541559ec623a44958933123a16fc0aa429d984e0a727f8d0b51fe1432e0d090caa1c7153412d823f048a0b9c7cc801904a143860ed825a960b2c142af4a15942a2ac24b7c96f050225224c1ca9f050228424aec98312a225b4852895c960b13d411f4af192aa0a044c94a8d895a157a539c17b02f22a322f1cb05156a29cc51f90a515e112fe2df85e2897312e425f4f998c6e18b431a86271f3142767b18b089f0f149c1bb4f6196120a0451e4a1585022852032c065068d3b2e2de83371d9610820aacf6102aa064c7c3872a9f333b8c1054995833e3e624c8c337213a3dca4b0c985132a25c44b08991029a0e8484b471185ba1c4286fc2e3205543260d090c8a1bb0b8c3b350db85c6434273ace752039436681087348e2318f40dc813d0b4a1d42381c47b204110763188c271daa057c62c859f085d0d8619b814f1ea21c4434887030e4e05b41b083f308393ee61d08337091a3ee47a850d7803a0d1a683c0cb07423d82648cc911a0d43560ec823a8bc706f45be8b3f0bc5434e25b84bd0abd1d9e0a785bd038619245be8f0d0dd21c9c3b88766a0b306e482c8306a1a304f40e1846b16fa416637486ed0d221a6c82c4751829a16fc3a850cf85ce42ca866c6ed02f22cca65cd0210dc91a7e65c869ea19706bc08750c9835e0432863c28f217543161ec842aa01b0bb42da900c897f12fc2af50c383b207741665059a0b205ba1e7c03107220f3a5eec55917b9178e31e85a50bc54306233813d090f121c782cf0502d942fe31b86351d3e051a85ec2ed0b5a4032666cccd0ad2332a0aac1551ee51dbe3b78c34883f1dc420f85a31fd542ee316863107b216bc2d050858a0a4212023c047028d42e60fa82eb048542de1ec815d8856109c0ae8346a16b0c7418c84268b17162c2d4459f83ba0c742cf84c6a1670a6c16750b18082023220fc5c702aa18b431887270dae107a6a8cded044e34023b7c5bd0e4a1dbc2f34cdd89ae078a30bc1db03b21cea2f4ccdd044e17a220fc41f1f5e0f2414785a08bd3083c6a845e58bd2185c2f24cd78b7a179a117ccd7045e3fe2857c601215b169430950ab9a9a097c6b950a995460e8456350a79c8638141a78e20a14b032c7b0c1551ec11a7634e818c968b16f45a250a3829e3c32850c9010742243217bc60105ed3e6e7cd901ca13f0e844e64f9385c63e4a7b0c3370b8e3d8284ec7130709426e113820f17e942660a790978c823d726f3c14d1be5377617380029bab379c6ee834f1ba937f67e48ecd047d)))) (q (q (ReplayFast.packedGroup 6 0x9fc46c4023802a008c060437198fe0d5c642430385361682136cd1b215635cc7198cbd0e62391a0dbc00f209d02de13f8a16809f226445084691055009605b8f8d06e2013c05b8551004a0c0c0db826d0d6a40e402780b70aa2021c62c8371004a0c0c0db88cb04da40a4853426da14224520dbc5510a860e7c0db814902be09b448388d7123a24ac06585bd132109b60db8149073e154423a86470396123439a826d119e22a448180cb0cce05e4478426d83960e7c323848d0e6a1c3c36d86b10e721c9c0db815f0aa2150c70584b903d2091c2438ecb11aa032c1364487924622b47b888f486072464012c04f016e0dc4012830305c6154446586310112192c3f987f51de20b9c24390ec8c97192c35ac2e71bc9192e32590a92056259a181c02505c6013c05b8371036e05241cf8025010e154462c806f060640a47ed82e7086a2a720dbc10501fa18dc31a81b5036e12e2181cddd06e10096572804f016e15442a7854d06e2009446588db0c621ad416a90c30112150c0e283031de20a74243c0bd219242ca181c7df0ffe1fb440183031f71009602780b706e21ad42438ae5009e02dc2a8854f0a9a236c16a8543038a23a4082839f0c62430c0378e0b0972091c58290e702920b1c01287db1de123a64c28955131a0c0c7dc89708fb7071486087db0c9e12323edc7390e6a1a4436d816d026e0acc2d78aff1ee22a22243c04f020a02dc2bb839f06e21ad416a80870aa23164037820d0c5a12e411e853b160a06dc0a4815f058e121c3ed8ab315de2c0c5568d77066e38a2243c1c505aa1f6c27182b3026e25bc24347db899213942db82b108e625bc6928e531caa33247578e308d6b021c2a88c590fb6232c81486b515c9236e173841c8d6b1ad450a48cb8a7e15f23edc577010e154462c820d1bba40a4173843518550dc61b882d5009e021c537476785b6237a25cc1010aee096a1b8c0b706e224642a88543097222c4474891d0c9206f42df847b126a2aec65c88f8897302dc1b8855121423d8a1b8c04f010e3e641b882d504790dc6027806f016e0dc404384b90a7e1f6c81485770ecd1f6e3ed8de7149d1f6e6f38957205629523b3c55118b21d9c3ed8ad5029e37ca3edc8cb1e511d9e2a886b5a14e192e85483a1205625ca25cc53f205215dc2a88c5915422b942a88ab90742429a1b8c37105c6013c05b84b906e115be01b8cdc8973021c2a88c5900de15f41cf8f931be605240a6814f1e5229b221acddf1bda0d3c6eb4371809e02dc8318371020a15f21b8c1910aa201bc2be839f04b625845828149037205cc34886e91ec62df45864191820215f205bc371032202dc29885430ece236c0e58647086a22cc47d8363127110d62b78dfc882f016435a4371816e0964499819b951a065628f8540832302dc28f819104b224cc546854083230dc40c8804f010e01bc20b823d1f320b8c3188f811616262c5be8df30dca2a3c0cc81950336424220bc371009e064403782d505ce379c6e743718322264c58480b70c9e07142988a91161e0d8e2348f9a83230d8c17180b70322147c00185408323013c1b182e700de0b546f98191029a27e42828b7686c7013c04380b71ec22bc412c81cb0fb6147c037891f125e3efc11e8af501a63e64147829b053229d40cf8105097239b45ee84e109be0a94325825501560d8c1b8846f12de29cc78487350e6e1cb43478bcf027a28cc20b83c9086a0a0451c4a7581a63d84086839f21061cd436d8281148a4024506492f85aa2e0a48fc64b0a3e0524864839f21063d7439c82d50d2208f40b6892d058e04dc2a084df056512fe31b8635025641ea05bc4bf016e24cc48f82d514e9247e49784bf016e24cc0e6804f00de096c582814915e637cc45988d911f6247c4c590cd15752bce46d8af1161e2a445798a41037205e45be847b01962d4a582c6370c6a439c0db8ef494eb096c2948fbe9267073406983b9021924be05b81cd097e013c03786370c6a096c29490e7036e03340da810d02920ee47df82d5126637cc57881b902e61a4437488eb8c9a0c1a180c2cf04720b4a0dbc0a521cd02de25f804f010e18b412d82470a52439c83780cd014a2c1405b81b705aa3efc2ac8301072e0d243248f4b05c61d9c45988fb125e24e40bc860105f61b84629430191d618dc31a8543073e04140da815f060106de02784bf016e2c1412d90e7014a033403786311c1229d408681b71be606640ca819b029a373c1738f81151e2c2c55d86011fe33e9c3724f8195d640ac4be4a7580de18dc31a8105036a232e0a48df2816f02dc86c8b04816f059c58284bf04b6439c05280cd009e01bc31b8635073e04140da8149016e0b9c53a40b78c8a37cc3b38dfd1196072c28280b6960b12fc12d82471ec22bc40e58b051f022a4458783031fed3efe2af84f504793e067b084bf04b62c1416a81cb15e2439c05280cd004a43840b3804f1ec2192c46d806f0c6e18d41cf8105077e12340da873902921a44860816d146604dc11e892d058e0acc2db85af17b92c167b08af117063e02402c03f007632aa25fc04f020212e405e80870c4e20140d387e515ea3c3c25f4af58c620b3c537cf9904791f960ee812f1cd912fe02782d5100a069c05e80ff01f2040425c806f0c6e18d431882ab055a0b9c3f2812d02fe10ac237841302ce) (q (ReplayFast.packedGroup 6 0x30141ad8d98901b077446c480b80762f42403c79f1007368c6cc834f1b791f8e2b38a9e8f2b1f8c3ca8d9b069a36923f1cd951b420d3c6d847e18c9a2d8c79247dd92fa0e8c4b947d988ba2b2a3e8cdd506b20d4c6e9475185ba1d423d6cacf08ce25f2027c649009e0c2a3d5c12d07c91e9e28285748f4b31b46de8cf31aba134433b47a18c9a0c2a3cfcd9919e61e7626e8b188f370e9c54a479985b60b8c47146b382321aca2b9c64d0ae51e5e11c873a8f2b0d4c1ac8d908f27070c0b645339f0614ca3c8cd8b1b7a17846e04127824e051a2fcc13d189912360e5864f091a17e478e45718c9a15c23c7c7651e451dd609485a08e730b9c8618b6c8dc306840d781088dab093405e825a8d8f072c0e181bd1161185630081790c291a762ff817b08c610da30ac69d0c2908ee137823a8d6b37ec3708f708c8f062c237448b91fa0b64525441f82fe30ca20bc4f1082d1076467888881c70a2c482404f967e1792012c04f004a09fc4684025804a013c403881f18a2207407188f5083e154440a847b0c7a202c3c787910a9e15342a186310d8e0b9c26390b3083a203c0a4881702f218045a2441f804a038c2a8881508f6207431e8543101a206c2df8abb0dca4084407404f809e107c13f894a883f00940278824817711b4229404f8c8e1ad402780e311ea009436a81b905c609fc86d8b7d0dd21b94373875d0fa21f3c36d863d0d8e189c245841f1ee2091c12d85310176407220fc54f0a9a131c3b887270aa218c450290b7140e225c20f829b13ed1b5636381b90aa2153c2a6863105c609fc3f087e3145a131c23d80c915761bb45078179033a05240a690cf0fb11b1e24588ca8c8f009407186b50d8e0e7c46587390372013c2a7854d0c4e18c41718b7d0dca1b5423d87a50f26191c263877505ce22723bac1b905c62df437286db21b618f401285430ffe1e5c42946d583720b8c5be86e50db61ba43b887270c7a1544422879f0f4221a436a900910b20a3c1738ed5112e223239cc02511151b1e35a80e311ea009439c877509160b8c07188cb004a038c10681b90f4a11ec31e854f0a9a15842a1863116fa1ba437686e50e4e1dc438a86db0706191c3c984c70d8e1e54173829b21663b5444b8149211621aa3cac6db21b618f42a187950daa1e5e810900910b616f414790bb10b91e563ff88528d8f0a3441f86c71e923dc23c9c1d90f261e6c36a8e0b0f2d191e0dc87950f3a05e430086d50c8e1e623d2c47b0c7a06e42a180cb0f2a1e4c41f82e321b62df47788601108e1b943a386db0b7a402486388488eeb06e42a88631108a0b8c5be86e50db6122c43481790c021b547b8885904c20b9c5bc8fa68e7306e42a886310f4a1e9c428889305c6032c23d8abb0dca21cc24581791196199c7788149029a433c43246b5919e218a245c54d0aee43ac12d8ec904a1013e35a848b0e721ad424587dd01c61544027863103821dd4171827f12a2282451581790c0211ec5be86ed0dca06740a689fd0c8f0b9c7d3448b81c6013c35a85510ac2191c0e58803113209fc45287ab0f5a233446984690a920ea42454803809e038c35a855105c609fc413902b10062532413ca2d10070ea47c947dd84fe28fa3ecc27f14011ad602780e30aa200942a186310d6a2064425889b104e21b44478c5105c6217c0bc860108f6032c5be82e71fe11ad602780e30aa20094318864703961ad4403880b101e207c40a80cb0c0205e42348475123e40aa35ac88b05c640ac412404f81c615442b080250d6a013c45688a90fb223546fd47d984fe1f743ec85491419013e01286b501c61544318884f1122032c43888a10c0220ac0bc864f009e072c23a8803123f3c2416a881b1f4e1cd248ec4af0329038e0128487123e247401284b911ea0a2c07189048fb711ac79547a38c7a26ca071c2e703821e8c31882e304fe254c50590db14622df437286db201224b414781371daa0b3c3ed814908f2038a48fc025090e24743f68025038612e432482e7123e20a4426886f05c62df47e981790c02150c31890091ee20a3c1308ed5059e1f6c0a484790b7a3a4a48fc025123d24b631882e7218640247b8828f048e0b34159825b03fa16dc2d7851f098d1b5636a86db1fde097c7b8492b9cea3dc248ec02511bb121c25c87f50fff053416e891c8feb1ffc3fa489984fe237242fc649111e226c42f886d038611ec2df90210dca2aea44bcfff1fd60f242d18cb48eeb03240638a2a8d6b1ad444c40bb88ae124a048c14d012202ec0f48775112e08fa491c56d0ad6398a48fc281108524765b08f591be523e614588f8920b09fc52148f984fe28c247ac02511e9225644a8281108d23d60db8b2521c923c6037824491d3400c48248db839612323ffc28b0ffd236625f802891af18dc31a892d1e06082a46ac3a91589233e13f8a26915b09fc4aa48a984fe291244fcac110e9227682d90b2912f1a4c7d44863804a2222430c04101151fd63fa88609037206c1718b2c9037207416c88629007013c7a288988fff09fc4ff47f5850220f23f9c27f14491fb64288281113d1f7e12f8730816f0a2c05b464b8c9621e23edc7df0fb621223efc27f051628da3edc281112d1ce613f88d68d6b09fc51e464b8502210225cc4b91cd209fc52044b99cd22272243c48705160a0440544879036) (ReplayFast.packedGroup 6 0x2d56321817b08c62d52619c5d305360b4a615cf2502f23f5217cc61905f1303e068873b1d3206d42ad8dda97eb173c2fb460789ae181a5f8c17103863e525f1c4d103c1255e2918378816700e41918fa30165247e4ab891f13ad2f7e5dc90e080030d6400044d989aa133c26c8e62979f133c26c8e5a80032e5c0004bc59bae37a41f98ca68c0f00dc3034bb9898212cc2a04749997619bc4c5458985fe19542a98638894b194417585f6852b0bf40ab907b03e7173c167411d85320b2a02bcef10af5002601b81df0d4a3a3466882630a36135c3548ee902223a0435781d30cee3a140dd863f023a07cc00480570b121a8a08ec4a509de0a543a4811d033916262c48e9281cb135c072856e973b14642b780370e8a1ab41418f0a9033070c0e388189707152c85245398a3614e25bfc97515a611a45664b7b83aa025432c45df8bbe04fa380c0e70e0d07c612f81f08b53136c38085a896f3138481e4b35809203020f8c095166a127c24e81f104912cd60f18b350d4a128c7468248966b2cd40f14b7788d206fc74d4b6d8c86276a5b1c5b10b56131a2c9cef10b01060627184950926067c32981810b2610142dc4b5388122cb20c0c4510c46124a0bfc18102fd2b2e0208aca969b073424a4b458c263d9c55d4b3f9ece0c22596c4e306552bc618d84df15e12c661f0842a82ff05fc0144b0d85ba2e72582cf69060d2c0e7c883068ce340a408546078ce23c1a302c6050c0e131a57fc5511d292bee7e48ae895eb034c1cd4af3814e0de23b9c0490ee52bc629184c695df194c51c4acb814200a244fc09f00511a7e1c4806a839311a40e441178396369a08ac117022a046434f43a9913e2a741d48a9495730bf42e78638955b16ec31882bd151b07a413c42e58a7a3d3a03cc1c100f20b9247cc2850c9a23e222fc0a908bd24be1dd80d10b0601ae035892e951339ac1054a7598f231fc1a78c84925f13ec1a345e98bd224ba539c4db205929be06c820881ab14ec06a837694db166c2cb86388ba3174431c859b085d29562708e8281ab035474c4a4b88023cea2c8c90110ea01e44df458f8b22163c31c4a45850a071c1d28f369487032c7624a4196fe2dec0da4a3f8b9617242634199861606643748691145928f60e382d91f2a399251dc2ed048928de0e38a36947317342f74a379e4203d2519c28b0f4128c61db85510caa1602516c1c11f8d28ae4db82871501285e30e8574934310944b8c069069123e62a380c70d0920de6028dbd06ba3662416c82d134209fc41b489591f222524b0c96112e208ac10f8cd8926f0d0c49b864b89ee18e205bc0b70c9520b614582811059285638c82790aba24da507c653092d283680f80291dfa017c13c4a0b841e088c6a24a09838e226a503c4ab066528160e383089403071c3268c4906111e9e32287a681e73c8407949ff8976435a032c4b700c925866c6896119cd27f66db8d9b07e6328a4fcc04b065927de1438545074615d24eec62d0c4615ea4e4c6230c5617ba4d9c6490a67072c29949b18ca6126a4d4c6510b01198e33181de8e0f01542b484cb046613a41ab8706927724ec14089429347396c1ab8e2e90a7216c429499f87fa224a3e8cdd50fa237641a68de0915b0a044d145298a5222b2439c4dd10e5265e2e890c49323174c859498d8a963d424c5c5d920d919be27d8f768a4f149c337468587621a123c0c7810ed925c669e821119e9233e46782e112e1261627a904c92e30b5c52947818f020b4402090c8871f0e3c62c4961842a34da4abc28705022672448c89105c2255a24cc1cd093119f633e8322838b0714782495785be246235cc0130036023211bc2370d721ba2496ca3315f50e864968e7107422b0a4aac015003a02324a8cef3129b2d2c708493580c23162497ccf31b7a085469d484b90960a1c13e8a16925b39c4571491f84fa2892482c043217d23f6270902891eb069c22847dd8fba259a1d3c3a713b923962bb810a91b306f42b9474f839a0ee43a748d581a2041a469cded0436350a2b8c5710f41216e13e82871475086610c885a919f272416d89a89197272417188ba916b231414088b49163265c14089b08ae715cc3d048ad89ea3bba454cbc5043e2ee2452c8bd05b226aa44ec13d20b11d96605822d19ed0e9e4ea83a71399157e279838f0abd15c63b2857082130344084489b8ae63c8a44cc07f02e51dae0e1876a8f371e6c54f45738eca15ca44bc09920d118d631b8635025a3b7210cc21921363aa2449cb4d09ba00fc7c74891917a0b8c4ec488f969a3d5c682488d89b6371a435c88d10d62fac5ef821f17c521ae435822b04222fd2435c86b183922364468229846a08741148cde911b223466d82211a05223611682131a8921ce26a84cf1a5d21c626884d709ba3862436c4f5040d21ae10a8bf090d339ec26d84dd1b3d21962c28587181d218e6cc8dc107fa328242fcc0904562f8208fcceb023e33a22d4c5850b5121766d18c0506ae36f242dcc051b7a088469d48518542214242ccda506fa36aa429c9eb0502267a407c80f180636c41ae8d9490a30b4c177484b93360a044e34849980a33cc1168dbc908f0b7c480484585de0a84846483f87462732415cd431bda088460d4827875a275a40fc5091de52076285850915d1205e16d88e4902b135c2658d26901f))) (q (q (ReplayFast.packedGroup 6 0x26160f88b87010a29041798fb11df601841a3894d034606bc4c2865513ce423a589cf7116233f4c80b49e784aa22da4c2c4f705fe160431c83c11cee125c21e842a85e71c647d8877883e3021417f8b8700c20c64047808d21623f6435c895501a2011450a894d00d613ec4c2866d1da224cc1de815f05e60ba412a82ad0cae139431c8605030607c40f78e9485e7021404780d1142a01844a6866d02be01ac768808d008a3b5412782f304aa400244fc89f13ad278661489be929b3ec462c8278908b253469346478c8e11ca413c5b306410216042808e87d329b41f4478184fe266a18fc9e110650216042831f0cde2c443c08779108a262c3b68f63213e26fa3c0c085063e2c44337882714820eec2c086250f0222b245ad02b127922b649f902b13b51e0616a8780904f021418f8b11115a22d442588271f2522c61dd857c877b13dc2ec9044810b01844aa90b1063e19bc037833506322c440428779068e211425584b713161db44f383bd116a22b46f388b0877b0ef432a859293cf1db44f688c31bce26ba042c93313da230c17181c3010a279c4228df3131605344d7484585de176442249f19c0a391c1fe8cbc915b22b44f84af781a60eec08648d388d206fc750431f95ee247a10bc31f042e234a588c66f0bd12c1e21e860895ef2bdc1dd83bd073e19443bc8b070b6a28e2583c66f066a17a44ce89cd139e22f44ed89d50196152c0e1864308ca32da57bc91f0ca21604520c55112691f2e0e689b08f731f2c14087b89417147c290863893c309fc4ce489f851620ca439cecf098e149474c487193122bdc8158afc8fe727ac4f088c50bf2250a380cc4d191d1bce28f85251e3d1b0e137825a8c1b3ec47c3860c8c5f0a1c14288868c1b14ec13a460b9a12348c1f98c8e8c0f21c44398d0d0996342a2b6c6070ada330a303ce070ad638622d4c1cd021916567d8853a8a571fcc44344ef8d863e141b3424983b6018418c8041113d001612f851b18ba0014124400180720002276c47308de10ec20a44a99fce11ca205c41f08dd083e25e820e87df0a1c13e83ee87e30a1413e884287df0a1442642978b0e0a5a1a5c4cf09d61ada179c31903b213ec179866c863f089c50540eb8aa60092000c4cf01d60002187c6250c621602179c991098d0bc644b870b0d9d0ade26e86f2846319bc3368ed11daa0d2a111c2310446349a042c14f010a403a154c6530b9a17da132c0d104f101ce19680730655098e069855107763a52125c5cd0855084e329908084231764846420f849e1dfa0f8c1b5020a023a0f7c37903a612a2016c02d0e0107b6295844106f1074e22f8ed106e906ce20589f883632c741c48e83001e004482f8346834b004c196413383ea09e2094c2d9050215ca05cc2d91f15002e11690728013394c2b48e54800f06ac0048b71026618bc0038451174e069431484971742044c0d881b30c660a9c15282a116a22ebc59e8a410be6136c01d83ef023608442d48eb31766118c23482e3160d001e0048b7102662e8408981b1036606940d58007175e161415282a116a22cf452084db00760fd408d821103c63acc355874b206d001e0048b71000e2e2417e8595053e004c07b400996a2044c0d281ab036206cc00482ab1482084415b82b1175e136c0038b89009607843528111177e04845d08407025100260048b37167a2d4401d80071712044c05c80451646014c10981df0d4a074c5d684d70015074e089825516ba07c45b340b9800e2e2452a8009166e2d4459e803b175a3c1c26b86a50017096c08c811305fe41bc1878b9b175e0c4c28c809703d900265a88b3d0076044c1298b5d04b22d9c5d6820f04be337428d86a51d1a3a04124800518ba2eaa003cb5100122eb401f800700162dc41588b3d023209545ae8113036206cc0d281ab16ce083c12f81ef056e0ab4520400796a202e40058b71175e00fc26e8009175a044c0d881b3034a06ac12a8b5d03ce1a940888b4b07fa2cf41558a41056e08445df8b67000e07c205cc009175a096459b400b82662e841538baf07e22d2a004c00b175e00245b8813305522d445d08b3d07e62d2a004c009015a0c7c0e98b12801313b45ae8b3716a2025401c851b00162ebc26a8b11022606c40d981a503563dec746824b19a20bc4179825f04c609947838f2f0d5a1aa433d86f91dd202e405a83230a6a0ab40dd863f0d0a290415b800889db074c59e811904a62cdc01c800b175e0c3e1298b3705fe41bc5cd8113036206cc0d281ab055a2d445208b6704220adc5ce81ee83a7002c1588bae80171354187811303a62c4417f8c5307e22e840998b710b0e2d4401f800b16ba41bc1298b9b166e146404b86071e0e3cbc35286ad0c16183474887430cf6061c27884ef09da02d40648b9480172d4401f8c5307fa2cf41f88ba102662dc426a81130a36079c3528e8d022231fc5df800b1686092263fc113036206cc0d281ab056e0aac52041ed8222074c2c381190e8619640f68bbe98a72d2c5a84669881619a2240c4811f111e367b881790d6a1b7c1cf869b021a02b475547898b320a7a2e2c4af0a81170e14583ab1135102636d84690c0205e47b89021203a1e3475585c30b8a1e220c9c419198a105207bc4091edd03c6078819301ed285e32286e90dd61dc43b08a170bcd313669283fb1a55) (ReplayFast.packedGroup 6 0x11f42cc44b188fa12c2096c47d025909c623e827090bf11f4771477b88fa1dea31cc47d1d3d0e1e23e8638836b11f40da422f85aa0e1c117885e974718f48564751827a1d42581c1bd16063be25c2c47d14da3c524bcc47d00d20d1a0a0cfa302811f6681d8b8c8d833c1c01b903a89e313c43a145c98d4e1bfc36045858b0a2e8a23ec47d170a2ea223fc2d914b911f623e847f08bb116c5738add08c625ea22dc45d1302116c4bc445d88ba11a4570445988b2119c3ec445992f211644ba459d8b96172431882e50b391c76196832b001e1c725d3c0c90a9609fc1344b9b8c62189c2ac85550be717cc539c5b30b5a131a3e0c66f1975007653987c1003a076400a8b9a970f118c5c34ba1827a2fc25cec3d708512e6e045823e8a2b046428a4b958a8e16c2034c06918592e4606d8028970f05ec760872f202d2dc6337865f00d521ce30281828cc718c431385f08a2b0744331451388da125c0d0818a893b145424e85128c9713cc325400d801a21ca02bc00d00ad2d9e0068fb2841f00341074b63801a2d8a565c00d15951816006860482ff00340bf4593801a164a506c00d141928fe0068a3e96cb00347a942e5801a0b92406c00d10191ce6006873896c3003487647e5801a1f925aec00d17b92d6e0068eb696af00348054b51801a3ad25a1c00d1fe512c600684b0967b00347674b37801a3d3258dc00d1de11dfe006877e961b003473e478b801a1e2a0acc00d02b12b060068e6c8053003401444c7801a131a15dc6e90dca1b5c36d82ba955f166c21e83ea8a6f183c29b4a7383b217a2522c03b1403161c53948f983ba0764174801e835718b42c041878356061a1b1c1bf06c5236e1458a0090cb190c502430d8a8e0c323dcc8650f710ea656083a89033071c47c44c58192291214ec4c50539193e32788da8267154c09941cb83962062519c1c71465162623e8588823b055c08e4a41801a09742418efc81230b7404843618a960d821b1c64106c51f6e0dc87da853b174c14e49e78c9242121a0c3570681277e32190ae91af338c649429185c637ca0eac1d505211e8e0dc87a289eb13d446b496185ba39924a0c5c92179227e16c8b60913b034c74a486584fa120a3e7c5090c2f070c16f85b0869b071c1a644838f9e008e30b81d903b622dc0118bde85f311c424b42bb85f20aea04ec00d01a60bf40af85d90602120c3f2809d02191c9619b870f0e4a0e1430e8f728b87170c802482d8aba3e1a402c5770af2163a3f8cab512da118c55747eb8c862d6c182476390ca30542c68c3887df0fbc416472193be250481589e48c5f18bc44f416982d230122d8c64d16c916ae00685ab0b623ad2386c3571ba51c263288f008da3152c68345338c9e14ca342cc19069e3072309c35106ba3782135c54704d5170e73f86f084d707a4135457582f62d5a26ec5cf05a1130e32285051619129e0a682dd1f563992250c64905c6227224fc5510af510861ab842087ab03ac2bd43d381a204ca1e8c247051e0bda1e5c2e120550a26144868486db07a4521436585c6405a1a6c5450b850cf63ce8ce68677339c19cc79d1b0d0c761df83c70637034c1ce43198c8628da18bc33713190c3632682810ae90bce8258a0484af06f40bd818c835b17fc3218612830f06b431c412189ba419a00fc5cf0599005e7698186801b279c00b87eb003e0234106808b01be003418b83190636009c26e803f03c61ab433d8257069a0d3c85381211c71095e00683190fd6009c01f80df13ce0c5c18d8e1f1c560d64853812182020f3453a4059a14e0d341ac8e2a804f344c1a78d26801b003402c83ed004e005c0a3400d862e34240e8831d1c1a0c6c70083191bf21fac18688051956046c12b8e1302420bcc006849f094e079c352871b16361962179c4c300b20fb44b0831704ae384c36882f3063a38341e587f0801b074419d8339066e003432c87210d4a0d9219dc1d106da0cec3868709067a1abc745836589420f52090c31706360484700433b801a1c341b64257862e0c6c700831d1c1a342402c880512c20c3412b8b370b1a0a9c6e54257862e0c646fc84e91c21016618b8d0900b2134470841218132025c6b5825718f1016618e83171c1a2904090858d1a12074418d8e01063237e43f5830d00b220140f386a50e362d1c1e8833b067a0d943a14059862e01641588e1480b30c7418b8e0d14820484684831b1c020c646fc87eb061a136c1e98cab00b2375c3b181e1045638423b1c31d062e38342c686ab0e961d8c7084059862e0c6c70083191bf2279c00f830d002e2e440458d4700b23844351835318f2040470246a383a21a8a520c317061a1fac18c8df90636380418e8e0d1a12372c1538e1507a62902351c037012e3df21e9c58509b6074401d84ff02361a94357871b07a20f4c19d833d0d460d961b28658966f074426b85191ffa079a58dc33d07a92c6626e8b1a94830a9465549e78fd60c6418b87d6930b3e7c36044a58b9e12924b0c317063a234e6638e15199e0fcc7284217842e2582456c0ad1ef10ef630088d285e7173485a41f181ba3a5a02bc4ab096e015a0f7c8ad13a9021604282f303e2290480f80610632261403584fb0cda0ef40af8fd913ce0b940478263163207ba4f3c1f1010a279c2be81f096470a144424b1d88d625ea4f3c92f011d)) (q (ReplayFast.packedGroup 6 0x241c52787ff15651846321861116f93b4e7828ed31dfa3c2a53dc96d1ee229ea785cf8d1e0f297448a87ff15c93c161768ed29dc709f45114ed385de194477190111da53b8e177853f0a7a3e3477e86511e0a3b8c0ec82190f913c16328853f0a7a25547714445888a11ba22dc48508b505660ac842a88b711bc22d8f039ca63494714800b18753bf677e82d504b23dac2be4efd9dfa3c0c085442f81122b040ac812d085d3bf677e857d1e070e7c16a8f629dfb23f416a82ab055a3bec20c84571e893bee2328f449df33c6c12a8f009deb03347a04465890a1192726c12d166d1eae3bc87ab1c52394c6648e0f1c9a0d3c1f98a9691c3238420c4ef388e610f420a47a98f7a1f1479a87a89de304b41f44eef84aa3c6a232cb7f08ca119c4c04ecf9d9e37f2771ca3f1da70ab42f74ecf937e09f45084ecb83ea3bea762cded1bbe000c21a83572052306a760c28f201138be717898a882f097c20b4eb7820a03f40da448189020e1a68ac28d2126077a314c6250c5234521bac0a706e93ad66cc8b4b19e53aae119822717d13aa64318cf311263662750c1bd06151c960a781730e4a1a3274fc6430b463a6e3088308971b00dc3ec42159bda34046398d4309a22e34275821520d532de2a6854f196d217e089885e9d2f320474b465d896a197274bc66f200e0d0a485cb6316591f063e0821085c30b7c170890a9a8335041108c16849728e4202824a9d27069c0558b0c87cf0f9c4694af385fa2c3401481b5025e0b4a4d7c17f15e5230e46182d9135d26b616c89ac9d17106420a843f08dd3a162468acc83d707ac521422f845e3fe22dcc58f0b71016685380591bf20d4c70845d58baa13f273fc8d30e4139f60a48b6d1e1a22f273dc9db13b222f44e8863d214539d654c8aa1120239c60a782908e432b4c390897515a20f2c5664e6d9542240454e8fe9149939ae31c812d08291ade01f84eb042a1ada734c2c305dd23e658682ee8a3b2e3c47c450d895612dc2dc433f8a3a02641be850d067d23e67ec8b0d1395015e17488f900ad398e2e782e90bed015e3288057202215ec2f8854d14e527be24689ee9ca316d45964e33842238be0358cba9a5330fc72c8d29001638b25acc20516b2080a70fc35d1815233e4678dca94a733cc6028dbd0016368a470caaf08290b6e529890b05b6238270ccdbd06b236620b0c5cd02c1383680886ba8fe3116c3f84a5385b20b8c5294e0992322b9484b8aec9c0f00f46454bb582322ed2446c4d7111937f62998a9c9be71e648324b8581fe2e126f4c5d7059d379e43d889f10a9379600383868bcf19142f34b8581f218e456049c58b1e29b420a49c3970a0e1a4bcc2a1055604d20a1c143005124f600389788bf322ec4e2893d0bf2270a68fca3f0bdd345602080a115960564096842a91af235c68f90891a2937862e5820a9b9f001c6e74ddd9daa1c626eaca6d1db906ae31181aa9ba7040c07d81b49b9f175c1c34d779e260bfc13a8e9900c635da662c0191989272e16882a105a522d64e588b51389372e7b189c49b8f29cc7894dc5881600a213cc25d09060bfc1c382790bae13e41044da7927e1ad44db49b585b226d26bbc85f041133160078cc4890312042ea84c69927324c7b188769ae70ff4643477585621dd21b8c371178135164448813113e215a658c425036932a6536841294d3249c16c8a6897a70ff41fd8e0e97a3192c1a3435197a232b45ec835119612f465e8835d069e2f4a5e8cbd106ae32a22ebc5d70ba6131a474cfef11d1316662c83ea9a5f0974241855b0aae2d8c78941c5838a345a691d0190641321680c82b28fcb1f946424cff94e60aca2f6c5eb0bda0e1a67eccfd1a060d3c67f4d1b9a4e34241a78d12956f18e41594a519a12323c1fc8d249213294455b889f121117ce31886270aae17ca686cac116ae02aa683c6290c6e15ea682c1591901338e00381b499bf173c2f842c983d2044c2cc82c91416131a66dc1e9022606d45868a88998f3d8c54e4cc580362832383c02f0e0d330e444887f0b4a222a3aac2391e791ade26786b68d5f1d543578120997b0b9c8294cb98ca23fec2c04cb794e6198a65ac85f0415329e35d832109be28fa649c85505b621ea2bfc6250c6215fa3f2c0a50fc9299616c8a6498ff136c718436b806e0dac63f4c85825606d263fc03707992dee28c80e482eb14640ba467585262dec33a4841908209f441844498892061a62ec237061531663028452854736fc6368da91b7633cc6e0803705452e163028b8498a7025c36045df806a177c1e64c4d826a2d5a016cc2f005a387a61cc4950926068480a4c2d880a2cb260cc2d905c6298260ac795126a203a338cba509c219c2607c1570269193e1d6864e8eaf0ebc299472b8eae0b6c39586ef15751d7e1d187250ebd2ebe5d78225044e311a606c46d0316189424b4bdf884610f421f838700d20e3a5eec06700c606d2192c4cd07fa0c925d9c0a503692dde3008b76851303242a28288975f33e46e2822d18192d861738b60975b09bc8734bab8c6213dc44e834688fb135c0f0406988fa01a2325c47d0c95201623e8804941711f450543e988fa0fa23c4c47d0f112ea623e8c0e852b11f414a47ab88fa1eaa2e8c47d0ba129b623e8a6c8b1f11f42c7493788fa24da544c47d15112ae623e8ab88b33) (ReplayFast.packedGroup 6 0x8c0064129838604a2192c03d064919ae4ff8d048cd3407c5b3420f895a083a26ac64d09a918ee0118b508b87008c3bf41bf837e39e22bac1e910bd0bce0dd82f286270c4c351447788ee15d22dcc523032515fe17f8ba88253151c094450f80ba3b1a277c28b1411135628489f6894b0884287445ba1862d0a1f8c8911b150c7e1f8831e88ab3b54100859e88a333cc4478d98888b32641fe8d7a885f383c70a83fb195510466758ced19b233bc19f8ce087770ebc2e1412f9b3e35f46748a45193503561428840814b35944ea405d9f1a0172046c2df16b1017606a805d0ca2398a040c2e903e501760468259011a094c78d805d017a02fc04080a501aa15f480888b1073e04bc16a87c11d2e07bc7b18a9d0f7a2172097c2cf21862c3202ec08d02020964052808101aa15fc02e90b0811b04bc29e80d5011a056c040853f058e0b5408583bb014a10440ec82190f51104604080d5011a042c1dd815b025e14f42bc853f058e02942eb82d300d60b541cf8ef9072626d4767885d0a160b2e84a8c3c858f37a40ec82ca825f023408583bb04b614ec12380d502b6020480882d300d60b3c16a89dd073e3b5c06f812f1c6607ec22d8a4f122a2b9c57290dd15a907ee22a8453080211ca046c1fb0102029406a82fd12aa0b1c1dd80fd020a104429e853f11fa15e42bb85d700ba023402187c11d2e10bc2f484fd05ca270c40289c511a6273a217cf3d096e25542eb805d011a010c17e838711fa10bc7348eb7088a0b5415686090832112473f442f872622446a88d8a8823035404082c7073e02947ec81fb00de404420882d30bd20b340a48b6d13aa22f416a8f5c88233cf4203c4b51e810b1e05281fb00de020406a857d21920c3c47e82d30cde1f0414e41fb9e36095406a8081014a101c1dd8105073e3c6c12380d100de3c0431d889103f626b40a78e33058e29f456d878d12ed101e78d819184aa15f20a8c8631d69020606a808102a2015a040c08102a222c2040c2a1010205440528191080d020615080a50102101e1178393912207ba040c1510542029406f85610726017c7f2825b0a7602021c9c0d5014a0544150901100de0b4410b88911cf908564f182e311810206448808082a309640a883bb2192344429f80d503ba14f42eb829b05ca13ec4e5415183ba14f410a8ca702a10b06100858282a3085429f80d503ba14f42eb80a50ac2095478d82c102b608bc168866f054e22440a842c795aa428c48a42c180de095478d821501aa02943a4877911223b1473a429d80b239d2131cc3b1b7608cc729421581aa0b0415f853f03ba14f42eb89ca814b035417380a483f738247b182911229071631e8b44825f1f5c66340a5814a0964052853f0a7a035417e812f01121c7c2eb8e0b03fa0b9414e80cd132206848648af70af215dc1c3866b04aa3a4a097c53f0a7a4354085815b11ca175c2bc8de905a207f416440a5814a0644097416da1862d92097c0a501aa02fc05e90d5161a0bf42be82432022374c0fd82cf025e2cda052c0d5094a0914044806f21c2035476582fd01be158412d824720de098c2be901113ba382c1cf810501fa2d840358093014a06d40a482c7042a40a47cb84e3056604dc334840708a20a8c012857b0c761b1c4d6816d038a1a3456e8fd114fd0856040903914ea346c01b87d90d823962040c4d5010237ba06ac2151da613bc06a81910489035610a8ed3048a13bc2be89dd2022341c10a88b11da61c7c7068089020a03f41c98f1b0aa609343ad80d5125e283421787e50c7204b4159840b083e104422cc4e3205110462088f0708b21eaa1c9ce0d1da608542778d0713ba15f41cf806f010e041407e823d04b632d410582470c760e4c0da81491be626b47ae8f0689df3bbc29f82151da61c7c70684ef017a08f41229053205204045608d1103561bdc205841f00b21fc46f98dea89df08547698245042a383476984ef047a414c1f6853f205237cc7628d011126375a277c53f042a40a40438e0d1da6158400384ef0aee15e42dc820d047a414c6f981519be231cc7628ded1a02377c266803702a113be70682151da608f4239905304160164273890708ca394c6418e411a4a13bc6dd4e0d9da6085438f8de38b3a1aea23fc47f12291f2616c8a668f531ea43e44da7825e06d2461c8c31acb369c4ed49ad922a23cc48d86b511551d6e1278f1a8a6b26b446044d59bae31cc6f78de309aa00e429a875b07992d6616b88e296230b7c16b88e6919f3d8c4ea46fb8ca217c2368c53d194d0856368876d042a094c76986d1162208bc706857d073e233c2b080df1e361bec3368b590fad1bee1178d8b1bda306c6b286fb1a85383612c82149623085412c81908f7b3d8c77146fb80a613ac37d42158f7a1b443b68214936b3d8c5724215842a15f403786d11da626d4336839f1d8a39b2582cb4b1bb126d636882150afa0e7c7698217119e362c0428ec48007000c81447c788d22a8a10ac2150f7b3b4c11786d10f791f166c683591b0d085677786d1204623f410a47bd8eda07ba10aced30ac21db46c58215010a10d2368ced30da238323ddc9b511911b4629e86511da63fec35d8ca70b0217340ec84830776085c3e487bd0f761f1436887c6956b06f453d4ab395ce25ec8688acc94f7190c5824a4f956a25b45888a7a920f))))) (q (q (q (ReplayFast.packedGroup 6 0x175c168422993160d0c64084f705a1087610e822917e509ee2ae827a843f3d1c10f8c3d06b2309210fc35f06b6384210ec21f043a30f241ccbe906ae344a13dc0dd04f5202640482e3107108d644788a9046a087463248e5882a1064211864691870adc5f048a5870e192c2ed41838032060c5ee488f98ea2ef41108c6090e7060c03448698c72011a0a2c1c30f41050e0a2814289f33afc3368427085213e46ed485f96ba0e5214fc789123a0a7a423cb991539059e0b38348908316bc2db8b3c907f2acc48a46118b4a18420f9c1f31a150dd60bf837488ef053c23b41f39c36380c6b687311959059e73b864a8007023c00181f3174a20fc080805d00822e3c0b385e913ad07ce41f808f000601748588061020207ca41fc08f000642c4030810100822e3c6d78dbd1b4617a41a989be903f17a44df481d88e62dfc44740798c8a01e20a3c1470fcb001c31c47d985fa04ac7dd47bd805204ae0958da68f57194c5fa479b8b9e17ba3c6ca0b0f0d0fe66cc8ca107f236ea224c4491de11dfe3ec881d13ae14144ec451d99a614743d5477b937e275c1d689d48ef30eb454b43e588760f923adc83f13ad18d64e689d7075620ca1d0c3a10c691c863bc90450ab2227235ecd9519de36cc4cf8c9e8d73159c67b46a1850226622e8c03f0d4114766698c2307f23982229c61b1ed90cc61708d8a84fb0b7c16b88ee815705fc22980ab1b8904a64ad88af131204a44a7427984fa0a1c49d422b89da0e72111c24f0f19085e2e7845a828300fc3f24027960a340a001c141004e085c0a080271122000a10bc827064216d419841418282009c7fd875a828308ac01383211d7a209c0a0808f01fa1d2410b87b9010a0e7c48f84511e3e3314132824f086a091c53982790446080432988c28457085c04280270e9211444488434842f05040138d8b042e023c06f8dbd19e608ac3bf90470f4909de42389be828309dc0a080271ff60fc20a0c14104ef02143a481f380b211420a0c08f004e050413b83212192037c6c5825b054e07cc76d87950cda0994837877e853b38646d74277804e0fc2097cf451561009e15682ab04ee050401383ed025e01147898fd90d720cc45c78669095a3d02097c51d025e009c13b814113923c4c12d824705d20b543a4829c8a6b384466583fd1cb50a760428059073e023c1f6891f04ca1dec3298473014a207c20840278e9209dc0978027008a3c4c7ec86b90a69009e097808504ee17740a0851d0542181c2e880271a120a74350c0370076313a14ec29d1d5e079a013cb4b004d174635e8b4b1c251476097874908a10a766858dcd1402386a097c14104b60ab413b85dd025e01147898fd90d7228345c58250825f21a415082ab10c604bc5a58c5b19ee33e467286a11bed09de13b8749053a247a13bcfd9053a050413b8b8b1e8109de15582a1055a09dc177429d85560a8415681410e9201bc04782ef0a3a003c0228277010a0a7412d824f010a1d2427282ef0d723f6404782d500de32ec39084511cf620743cd848f0ba21b0c2f4479b92a2346a390c08505de32ec123839f0e92139435c8fd9011e0b5403786570ba21b0c2f4885f116a210468d8ccd0a0a384482b8e5a8ba3034401182ff04ca09e4161820110e63ada14ec2ad09ca0bbc068802305fe43242d4825b049e195c2eb89cb0d86080426385d10539147635c8fd900462834318851c8c6b1e6c54e4277856a1c820a0c141011e1d2413b84df0f7909de3a48635011e050413b825511491dd623488ae8a6b283448f4451937e0a1c54f42938502269213bc63505d20504047874904ed08c658885348283050414984df0c6a16d41988217900611420a0c08f01be050412a8293054e08c410b87a485270504190863482830ab4149814109c20cc20a0c08f01be18d42ee82a1055609544318141025d0a4e1f68635011e037c2ee82a1055609540a088fd025d05065a58c5b19f23384645803902820a4a093c1270ee922963318f1f123d023604688a48f73008c3dc48cb850e2b8a462c0971719230650e8acf14ae04a448748b19ca6383c1a78e28911f383c4478d249127250c4f989eb06c626e242fc94513da27d435a89ba908327a44f989eb213223123f8cb5d07351f9601c8c5a8fb326fc5508507153d1ef648f86f38de6150213bc25504ee1ef2170c2e111951f067e58b5a8f7b1cec48f427d927609f44a947ab9c360fec70b441192fa2b8c8158aea867f10444478d911b2634e46ca833f1aa91ea6568890f1ce22b2231ac8fd0c6909de812805f2046034413b478d8402131a31ac6350eb722446808d8b1bae354404284350f3918d647e808f0c6a24cc3a4875a8eff36f46368d991b5233cc01c80970fb11d6e7ec85a705de0ad416a806f055a0a841558e330e421de473a891f1a36097412a8e7b103a396c3a8c7511af1171625e85c487d7106420a846d07d518d63a482550c691d4671c873119951c8643487508e031c04447842e8c6b195c15582a1055a0bbc17e82b505aa01bc1c985e9058a0b0c50585410956132425784e11e7a1d44042862f19763c7c068829d020a3adc74587210c6a234a3a8ccf31b8236046508d9910c600ec76188ed064d0f9e1f683e68e930174047470b9a4e224c70846f78d9e1c2c82146a383721d422d5c0230b5511de0de8476801b) (q (ReplayFast.packedGroup 6 0x1e7a224c84b10590e3e030838e80030ab4224807900060bb411c800104ca018416a8b1517720d1c1a480d3113a0aac29a88e109da123c14e88df02aa104229ac1cd1e1e18a42d4448f90e62a5a224c00100f203f4082839f00060b9c176823904ca01842988b15068e0d241dc86570556238400388c111a604b4224400180f2000c17680790006123c03082e710c2022c02182ad0a62157c00083ed1d6a0fb405b84b9108a141429540018002218c46c8a968003121c25c87f501c6225431e85a50d4627c429a8e150002321a247c079118e123a2afc25500c9123e03c800304720f1c436807900c22c541a4808b0086000c17382ad0a6222d41b188dd0a62123c2488951082a108c2cd80070abd22d61cf8531088622d446ec41911ba255245ac531091e12444a88415084622d24a8c47112a2255643188d892a32254469800717bd2396003864a91bf106446f8e43159e141456848c785da000a449c0d715960e5a429c01d163e2b2a138c085126a3ec4012407984e220dc03c427991ca31aa138c271118e0bb412a825904f2247a138c07904e21f5a13cc0d11da2143a138c8c704b20954298806512a20bbc33782a10432247413c893313b6214c138889292a3095403287ec929f0194829494599162d2c64d493b88f63fb2463c079043e01e446387d6923b084474b48c7923a01e446383ef106d24763f688c784aa231a3f6c5c3047d038e07187ec80cb3b4403240d9942a036406e8344918f3b441e1406580ca01ac25590548807100c82048b5800e282a428c0fb1fc116562ca906e881f2ebc698840f17dd1c36544823e8c6b07dc014434d80ca19ba055c3ef0c6a275c2a3899c80f30ab412c80ab0a620b5403c88bb02160e7c1a6893b0e190d3611f82e7118d01e612a80ab00f20aac11f894504e609d445a81af0c62214203cc91d162a171412a80ab055601e43378205040e207465d801b07d501e62988ed1116a01ac1a682ef197601e248ec91d041a02dc3cf491d84b2095476883c3123921ce43989669023379c408494398a22aea450cb0f05162282386c2190e1924ee0e68107019e250a463c1cd03d2044c76b892e9177073446a48b58ca60ba44e48d7690f3323c15b8caa90db3ec413283c2909714ec46344a989520a1414388788e1b212c45d89c70e1a266a22fced108be07c240ec0b710c62a5a380c033007a2f22055c25504b202aa350c5c5162a137c5788195073917e66cc82b719e5170e65e866e895320c414589c6878b1c6475f90528587288c1408ae281b70e5c1ca80db10d9073e67c879d1b3d0196768806b0b86019413940ab839e02ac1558b1508e60ab41768f1305860bb41748cb31e3e0f12161c2190bf1073e05582ab164e11cc380881c8157073c17682c3055601340e7823f03d2044c5dc865705ce0ab420c841508de12a42768b150b8a0f5c7798b570bb60e1c0558ea903ee0092161c2ab039e2ee416182ad06c702dc75442c3809a08fc0fb82ad0832105423784a909da3bcc52080aa839f073c10c82d5116909c61b186a0839f0ab40e782e91e260f1478f893a839f0aac1568415083201345958bb90cae0bbc16182c51416166c0e784a908de13b45ab80ab1d5207fc42541cf8cae073c138894587de3aa2138ce8b04e1250e58a8206878b14c449d8ed1078924ee58a8204925f2c5454443c5869a0f147378be719de36c41168c02923b03a443a49078a6615cc57140d781ae2e422afca0b0abe0e1a031c063073523be6148e73153d1e16095878880f32a8454f887512022a643bf807888872a7c4b38785142106d622181b491db18cc215459b8b362c1a388c71115d52366567887f0762230231ac635127e23644eb48df9c82391c1fb8e048893112431884231ba91126505855f1baa11246584883979e136c2688e1a90e72a8448090db1545130e4b3897f115625f441284c312b121ae55f8adf0756220a404c93f08d6276a386c1c30a8e15ca2f5c5eb0f1918ce31586310c66120224fc05d0afa127c1e046d190660ebc4ea468582ce006400d88728c27119458e8ae68147028c5d943bb8776023216bc70d0c261a12121c05d063d047643a827f1421035608e805d003a1b4406a41b5871a06d210ec6431d35085616f82d711bd047606a805d003a0874121876d0a7a14fc2eb82cd05362c6c08e898b05fa21ac404825901d215e410a838691cb31bc1ae8bba906b20d407383fd97aa0ff462048359ae63152415cc2501ce31e210ec21d048620ac4df482f80ba21d2410c835104220ec1b1882e81ab090c06a470d9bb21c3460b478193aa276c49f8363136d160e486898d11a1035680886bb13ba035402e85830b1219bc3eb82e10f01160e80886bb0afa0e7c4488ff91bda306c6eb835d1b9508766f68c1b06ba375a06ad0110d7615f410e83b701aa12963b682e1077708a43eb421da0221aec02e80d5043a1db416881af0b060eec17040d580ba15846c58ded183637bc6a18dd709960d74252825d01a9238620a842511c91e066c580d581aa1e02454c901149a227c55047818f0220c21f3c2531da1085615282a707ce238410a43bb93aa20cc4ce88bd00f60eea447c4e1065d1eee2368e7684fb09f43dd434d906227041a689c682130734084422980d608a22a4c05d078106fe2a481be82d3362c0b48ca086b7) (ReplayFast.packedGroup 6 0x29a151c3b900d6040c07d81d9166e082c09684ab1d5a39ac46987d7152d029e02e890880cf04bc02e83bf07ce0bb4173812f047e170c11f80df14a6017432b83bf017a02fc08180fb004a214413787d71eb63a0c25584ad095e082c54480a706f2019c5ce85da84df01744c1420f9a52349c6478d130e0e2fa20f9c62d0327094c78f412f863623540e680d1047e09741768bb702b63b5c10682d500ba096c32b812f0e321a7c0f9847303260a8a0f9c26f05da0b9c0ec855f132e18ec19481f3041d064e06f846508e6395430c881503260f362b4828c83271b34364867b0d4e078468c83cd18bd04be18d825b05420b5406f8a5311aa073402e83bf03e2117c218824f0daa23540e6823f03f209745db815b1dae076410680df1a521a141f6819307be083c19484c707ba196c22b812f032a1ff46938ccb1c9e077c5988eb88ffb20e42b48d14825f017406f8391025d101e5368978872334a483f8fb50ad20e4402a8e2a863708fc1738ed704b641bc18d81cd020e2a240668406863708fc2e1831b01be34a46d48c6d0fef314c679431b847e170c176805d004a0c6c1df47f5968e3ae4652459788de11742cd4423884613dc2cb85da8f3f3ccc288470d932a1c323c1c4ad0fe11d7e7ad821e8c97135c796856e8897192c1a4418780460afc0ff8e4d0b41029e1ce80a70896061a367c6cf133912a606584a886870d141a1800f140d1cf625583428e1711a44ad46cf939a26ac5c189d08897112c1bc46af891a25b226cc4d90e7918ce5fb86cf185d021614e808500b10b2e4248eab059518666448d2d1cbe314c71f45c98a0a285a285c50b0a0e2ac22b1cb3702b504d62b1907681af06bc09a80d6864b0c942e441c58c3207122afc9c50abd0f6e6798d990d5e18ca010c02107b605622e4c0910e1621e46fc8e151a12172463f4325856e024438588791a2634ac4c283248eab07d47d845f990c617e239cc8c317fd1c465698ab512e9157e47084190abe1052351c88504fe288a342c47308ca166e2cd8f02881711cc1ef840a8cf311a444546418aea082a31ec1f9047918d648b828b102518ce6de8d3b09d61ff2089c1e9022615e42bb82c90f1118a64158d988ba303a4410459b8b3636ea232c465107d166e61d80e7190513f61c384fd0c09157e237843d11490b260fe82c88a3f1344594851084370b8c53240058436001228ac1b710a5085e1748216899b14842cd44c385ce000a25cc01d00ba1fda204c641081112a62a2875e890f0224686445583b2336a164c1dd0591112622a898a888707d44c543fb967a3a621f7c6250c650e5e2eb8738841f093431a419f996a08fa05bcaeb07562b1a055ce95072e15641a4407991160a2c575400d841e01e446382e905da02dc00e800109c214c416a8f1316f22c542e2800d1966086405583ef07f6273c2098e83078e004c32984971472067c62c40ab9b5e27844d881a31d2a02aa1f7c219204e138419583c7137e194c248846d14721a1442e420f8002138403c801d05da0ba41f7800d8a822c542e2820f14de00321fdcca11b820fec6dd43df804204d41ef837881b7197c33780da88770c4402a8514867f0f245c340798002138419f800305de150458a8525174a3a0c00782a108760d1c22183c300f1110e741800f068e0f0c1aa84a888773a0c0078ed107de081c10c8211137e0d2442e434f99e636f4602822d06e50cfe19f834f00010d8e1b1840118710d8e21384290c4a416a19fc33f05ce0d8a1b9cdc1194233cc3598d8086c700042708e83001e2c5a19fc001067e07d41a7433f80020cfc1a7c8fd047d0cfe11c825903d2095476883c300ca0d54115c0e9102107ce1ed8978833738d468e8d751c921cc465f419593463102094c1f716b502de447800080f330146de8da319e603a4005400180f2000c1568000816b004c82e409191062f3c68784cd1a1500061558255016a0b9c03c88c70472083400082d5032a132404880b7004a1e5475440b784ba1cec22480b70986038c46b8c9103c21a9409483ed1632147c0f98df506a637fa094ccc305162b3c52f89170e222ba2071c87505162a7a048c5430a620e7c0718025033602441dc86c7120d024604883c681c71cec7e040b78f2a0cfa05ac079016e08e413282ab000202d402c89831d5102d603c8239016e099406f8bb90556083400085310202041407e82550456200c68d88830ba20784356867b02520fb420c80e308da0ee41b98b19171239ac5608093016a31dc6338c4f18fa1f7c63141299a36200c1cf82e7118e0b5409488c10a3a10bc1a788b1169232ba094c0fd020a0404043808908ae11c40bf812911a610ec6868271800e04b2094c39f025228d4496806f000e09c40a48eb684e32ad4148860111ed08ae1cf85310885038e11583be816f0aac1738079118e08e400082d501c60164764806f04aa09d405b82710b720cfa071c3c710da0246037853104e2106422b836310061fd40718487097205340e181730c7a1a4c23680910a0a1e0c7e1901d151509c640e8271100511267d884488a6b2b4448787ff14ad147e7468e810d9e359c33c8d3489e70f7c4bc42718972038c44a85a50c7a09c2247cd9b056e33d2138c4b9090e1fd40e185bf029a3a9a000c00109e601e449a855d0eaa000c106838f0a3e1e1c7898271053a))) (q (q (ReplayFast.packedGroup 6 0x18ac3128575020508de03f81c30c9a142411b834e88470b8c455441f80b23b3410f44158556234a031c7191fae018a209c2390005102e030808a81cb15bc07286a709462c82203c87f075e2b321fbc07b10650fbe4878acf152e2b441ed887e87d708f400141238246374a1f4c0372092392a1f3c20d000608ba1f1c3150b090f6e14583b10331058655c8160877f15241df43c185161724519439983d209921b9c02b0af50d3e14382df06150cee1db8ea48653053c51642fd838616f41718b4082cf194c55c82fd07720e6424c8af50882059a192c00318090c7e3898316861b053c44c4199838201ec32482e3033228da169c08700050b16001810a851b000c087427580722e5c7bf426d85021e3c186422b93f60b64468421985b2361c58c8ce6841f375c58c8d0083e731b46df87f71b51079681c833a834711b41eb8513092e18ac8434063a0a6018c1054187953e21d41d58a9481db0964076823f00560bb4173821f03d208aa076c00101da08e40158561041a0a741ed40ed800200ac17680eb0b02195411c8ec905ce0b5415582ad04aa22dc0c380ed0239061e2dc84ed1df611946a78a2281db09b435183af033500ae00382ad01ce23f400088c70aee15e42b0802b0782130c16a808f041a08e47d882ab04aa03b420c8efb08ca332472b8dbb1a9e2f4c51740ed88e613b41f680ed064a200c68d8187163238546b58e010fbe351a0cdc85710261ffc444402b855a00aa0cac94b04fe20920c3cc8f163232aa015c0e711fa000446383b70a7e14f42bb857909860b54298801d032a08e405a8ec90b4e0aac12a819b09020fbc2fd818703460184766808b1cee00ac21881f3087a083429a851d085e29440f284450d4a3a448218e3707ee38f20f9c01d11da234c0d3844f08ae1c420d1c42709fa0fa20cdc0b500de066c6ea88d30f51066e4e283ea832b000c073c2ad04b2039a097cd8317f608b467240d78352035a076c415030e108c1c340e78556007400685610af214f429f8d1f05420954076820d05ce08fc4a781e901ce1f5c19288110bf220d431440e783d2253c1068579003a14fc29e8d1f14aa003c07383c106f63b4465a820b1cee10c44548f3b07da2edc42e819506e2178c09781df0b361a945258e8f0e361fd47278c3703ae389a073ca550022003c79d81e9129e08342bc801d0a7e14f468f8561076e169c45483ed03d22edc42e819506e204bc2cd819b04ba178c0ef86a50d523a34365863301ce0a320cdccb50f76082a097cd4501ce2fa46088bd509b62ed2076c2ab04aa0a840068579003a14fc29e8d1f05aa14c4177812f01da0b2c3c041878832133420a40ed8a7e0d3429e801d0af215dc6e785fb056a14c416589bf05962edc1b98195030e0c7c76f81a3092e115c0cd807b01da29ec464419b9076314453d418797d230443598bd4825f003429f853d003a15e468f82ef054215dc12a827504320ad41558bb7063e0dca081c2c50409002600481030016017406f825b20de061c3bf8c6f19ea36ac6298dc28013040c00582ef0542017401188bb0daa096c76b815b0cae093c004804d09ca175c1698bad0446101c3e040098206096c127805d1176195c0ad8ed70046002c177819b1f6215741628201070e00242378473025e1812004c8bb176e002c17782b505420b5402e81f305961fcc1a78465001107ce00582ef04b6093c0cd8fb1058a017445d86570aba0e1c100815b1dae008c0978ca9098d04be1948e1d09e61f02081c00b05de0a84081839f00160b54097866f0432247418d88ce825f002c097818780ba247a081c253020603ec00582ef004607cc39d8f1f058a061c59e84c91e3e149c12e80df00ca294c10782cb137d083e06f82cb041d020e041875316e90f7e1eb845c87bb387c6ce439180d61f5a005c2ab00150cce1f184708637073406983b9021d066e085805d077e143c45d8ef4823f289c4fd87ff11a1029e4be83ad12f5002e150800a80cf017433880008017019c0cd80a7047e066c2e180df0016294c2e182ed00ba009457a83a08017170c06f811f19de300c6d8800b1b41047e2e1835504dd029e11f85c300ce042c12c81e903b2432c4ca8f5505da0b9c10680df039a1c3408784ab16ae25e45a6831b0122308405383330722047c5508aa30b4a073a1c8cd21198215b44cf89228667308402e89830d790c6e20083328337042c12980bd047e076486589951eaa09743ac81f703e63c7c76880290aae3e1c205841f08ba066c3ac82b780ba0e820c1c2811451019e033825900ba000415b84e11dae08fc0c185410b862de429081fb0b2d0ade27082a380ba1bca0c1c067039a017412c8ed711aa08fc173892e823f1f5c2478739023e0adc0058d90825f037c529406785da0b9c097810301f608fc0f481d9041a037c03383b900d6060c12e81f7166e04b4095825303e63c7c31885270b422cf42648a5301be0c6c107c20f1a520a8c41c90790799083e1078d2900621ff43a8819485472fe45f58c3117b21cc46234183847e019c1dc806b025e02fc17682e70206083406f82530546006c5ee818314a60ee4035839107be0f74236841287bf10c406f8447087e0f7420c8e830992083c0f086a50d523a447748d2907be38e48218d7887bf15a40ca85371e050f767ad87d6872307a406f831b8722) (ReplayFast.packedGroup 6 0x2b405f80bd0efe11443b788f913a2276c09180a521b6405c4e786ed181a1a6c4e984630485048e09180a5029217741c941498246029402e8b23050a222c1e58824824728c4001814900ba048c27883910bd1052603b81490a7e048c814822f0caa154c02e8372829301dc32a8f00824726dc4e689bf0246274c0a4805d00ee19542a980231e0214fc29e85d71b9e18141608201035e0dcc168414980ba20cc03b81c70caa02942ee876d13563c0429889db0c02184439589cf03462742091c05d10662734064847b137e02940be81491356048c45e414982fa180c218805d10662734064847b00ee071c4df86550aa602942ee80231e0214fc29e85d71b9e18241b989911f4e052445e88910d1a28b2121c1bd1ef228aa0cac1cb030611a40ca4183830624fa0e5c8cb13a90656575828713b5064e4bf8a8315da1fec3fc8f74814b02944ec8193050a22220c9c0a513b201741438ae883070a1c4be40a5814a047e00182ca814b047c0018077014a22ec0c18d2f0325060e00389bf000601dc45d81cd01a224fc45e805d13ae273c4348f5b027a0d4403282551999029608f88bd00ee24fc0dc89db00ba275423480a50aba060c1d389cf1bf604f439b868f1dee26da052c9db00ee24fc4ea846900ba275c31f8f1f048e26dc052856b1255060e6978076823f18bc03b87090a7a008c29f8a3f0ca2154c1b985f680ef047c03b818315d505c604e831a82770084199842a823f01dc09d8afb023e0b0c0b88281122e0b8c208417191a2437c4a5411f823a01dc121845d02762bec0b882810a0a2344171811f05ce37b20b8c1cd122e437456b87ff14be0b9c137824507720272091c1c1094d01de03b83ed00ba05c4121813b004a083409182e304be14fc0ca86a30caa0dcc1229029041d065602e81710246072c171902b0329097e02e824302e20b8c09d819f0afa3dac35141718276107203bc07700ba048e468827f102501de03b805d08ca04ec13f841d143a436c4a5407782760174444887f05c601dc44286d3111501de02e813b19860174121820d0276222443f80250caa16041cf83b710fa047442180cb0a96048c171817100ee04f4412417180ba222432482e303860c1a03bc6e90dda1a443b8871502e217941c28077068108ae1758e2e82cb3cfc7b8413b84860bb409d8281097205946f1897c82cb04ec14084b904860594244891682cb04ec13f8243050212e417681651bc641820b2c13b045606f4121828100ba059480b86e90dda1b9436b86db0702297c0a68a8102f23dc412f8261057a187c0ce438185da173c1c08a8082cb04ec140824300ba08ac0de82ed05b2297c2e7816505864034567813d08d62a0477b869507031b6c0bc8f7120121804130828f1f4e3b5423c8ad682cb0a040de847508d23bac39a87370db61a3c1c08165150205e481f8f70870311a40de8ef7150108ae09d828104fe0556445805d15d504ee12184f7023a1174512864d11a20bb44a5822b144605543278f630e6a1cdc36d868f1452070c234850f027604f450e8a030b6a10e45bb900909a63bfa115c94b05da23440e184f7144a13f41158a290b9e403450e813d08d6143c34c86950d221b6c387872d0702287c1098e2e8703234409e814f0f261184037831b1436280c1d18545066e3dc437b83808a1f3bdc50144fd929628a417688d121a22f6c50e42438486247a27bc11d0906167427e84f705aa1aea27ec05d10860e7c1d289a90aa2286a27bc05d1086071c7b186a31462234450d807b01921c9450f82ed055113ce02e853f0a7a194400e8d1e89e30a1443a44ed8ace1ada002ce8d1d020012267cb9f0d4910e680e86150efa04dc36d8ec1056510de1458e2284af118c2ff817b037a1bb434d86e304ae063c21c84370236177a227c4eb089d12de3ad89be8963135c2688dc288171bf4791421b8436205c490435789d60f8a18fc4cf1f41014e0298033099e13ac1ae879e862319347504083841a164403e807f102501561ab80550105049618884f082470c7c61a4047808e04940918b1e87f7001c5c2417589ae05d21a7c1c3069d008600980208607174c1814209800e12c2101c0450815076610484b703b212ac1fd8202881311d420444e58082224a26dcbb90d41088e0ed8222899b07342368a0e84df0b9c717411d84de0472261c5cb0bed12be32985f70f56378224bc469077b37ec1de86b50e6e14c4123868f115a096a1b9c3730b01123e1768cb68913167417686ba88530efc2be43a980ba0ea2213ced1048e30aa1f4c0d10c750d1e215842909ee0d1a1eac20d00050e1e5d2800086bf0d7c60242ff8c9a190c5754175812e15bc0ba851907d2118c32541cb88ca222a0cfc65507a9018e03180ed80ba03b2031c2e709c23a0c814800f00c6189c31686370aa6067a031c4e12052292c5d282ed05ce017401581cb05fe0e1c11f830f03f2109c06c8063075203a41aa8c92884f109c240c255129d072e270902914962e9402e802b08ae0bb417382d500ba08fc2c0830f0fda07a432a842701d20d5442a887710f623a40e586d9091111c62c085511829119613f8a2888bf0b64535445da0c20a2c295444f84423a745c0444590c2110602f83ea870f0c3c32a81ab0aa60e1a0f8c0d903e110fe0058244887b001c005442f83ba41c405487bc8207)) (q (ReplayFast.packedGroup 6 0x29742898a5b067e0572057c0a500ee0b542218c188047002c03c805d05fe029403b88ab122e238c48d875503ea006c486873b123211ec2a2824711e618047b886db0dba1b9431090170b7a0b542218910801701e400588ab037a246c3d9805d122e0bfc052807704ba23cc057891905da065447586ed0dca1b9c34d86db00461d747b8861d048e102400981cd122902be02e8917056a16fc3cc80230dca23aa011c6db00ee3dc41238ed11e3e24342a18702801701dc057824f014a01e416c805d05fe070c18386e90dae1a44005814d00460bb405d826503d207e415c8a73051e0acc09b8c56817701742ae8529047902be03b80a500f2002c78f873b015e3edc15186c2815f0b6403c805d05fe070c18386e90dae01dc39d81e905720a3c05281f71e3e155c2ad862d01a20534556800b004602fc05e82ed1f6e33fc1f48143024d004e176824280170b640e1807900ba0bfc03b83070dd21b943b886db00163ec439d8265048e150c00985bf015e02ec4b1870312e502ee02e8f711502279c53c40af80ba2bac4f38aa2802725fc5768f711505002e16c8079029a017417f81c3060e1ba436b86e70eba1bb434d86e503d2227c15e897f15da187400387fb056a01dc02e80a504ba2a0c0bc84090fb62b9456881cd04c2004c11c800a80f302ec05782ff00f2072c0a480a500ee0bb431a80e310ae22241b2889f0dca07a47d8811281c702bc071411390ae219c444888710fa16fc49d40bb815e052417380a4815f029403b8f17015e195403b855306e6001c052812d015e02ec0b780770046067c11e82450a7a07dc0fc80b5098e3ef40898805056502ee29f819e815f04b40c1816f18a204b40c983b7037e02bc08a819b00ee02940fa88b7048e2aec37286db017620944b1898112ce01ec3008fc5052102ee55d86e50db601dc05281f5116e091c09981a90b2a128405d8a8514f2437453e813f85ce110a05dc1791e860bec7b88ae10bf602ec569411580ee02940fa88b7048e22ac479891b0c9224ac298817c815f06fc0b78193076e31440968df304de22ac40987af0f66238c479890d0c922aec0bc847b01922c0c37686e7033a045434d875d02a62f3405780b10cb21a1c479891b13be04fa137c12d1be606fc0c9865500ee0294628864915761b9c3ae87ff148e298c7808531203906fe0b78193076e0e7c628812d150625fc444891915422b140bc807b08f603240cd872515b206fc530814d033a1bb480b8aec837f029403b85d904fd066e052807705aa19cc60c419382de0e7c0968561032605bc0528077033624543ff8a5d0eaa0efa0cdc16f073e15841378f930f5e1ecc47981bf123505be09680770aa6158405285810c4a19540cd827f1be6060c0b7427f85ce3d92137c8ab05c63d120b2c7370d1e1cd436d81651ef1066e3fc87fb15062bb44bf81bf15c905be05289431e8a066c374869102dd060e6f98c51014a25bc55d819b0dd21bb434885f502de3f8c80287ff149905be48a8a5d12c22a72096c0a500ee0bb4013c0070046167438486510aa617c42c7863d05c9006e052807705d607d42e7873f1eca08040a44013800e065403b814901a2029401382470246004c00d8639025604b41598253021a0bfc1cf823d03f2070c18386ed0dca17d436d8d1703062dbc130832d02dd09862d785b707d1048e12680231582235411d80bf0245009e00380a5029201dc0ca80d101be08340118f1f04e601940f481f7048609bc1308639166e041c12d88fd120a2b041f680931152009c67e8b19171a31c2137c0770292034413981e91e3e155c03280a5032a008c4208787165a091412d81010fa222a2130c0070c4e0acc25f829f166e096a121c00701a209cc0fb8f1f0aae156c0118fb714e60a8c12d86d5017e2cdc4068ab6832b001c03b814901a202940118195039a08046f982431e3e09cc318855b0aae07dc5398fb7201a0a8c12d86d5017e21a440682b28487001c0ca8077014a05240e6820101a2008c126824f04862b0431c812b047a01dc6f980a50046097e0fc8cfe848701dc12988d4840303440118fa503ea1f641268265158208ea0cac077029203440528023032a3e943aa81f50e7e1f6412683bf15821a220cac201029201dc60c847f05b2297c5238959149a1a5c1d68a5704863c7c1238194848716d43314201922a245c48083ad029201dc12182010e75090e48a891712020eb40a480a500ee008c0fa81f91be608042f98f1e8403091c4d6416f886a2f1454b4149814a01dc78b81cb01c6219c0bc88870c9a18d41008c5110ae0b6418386e905761a44147824302de18d409b813d056616d40a4424383360292071c63504be090c16c80e284bf029478b807684870a2c52f40e383960a2c52f80e30dda405c57540e38d26038c73286348403029403b814d029e215c2218880839725f41458824832b291c4ac8a5d0d6a298a0c9c88903262b920c1ca7f12f63dc4573417d833e10a20a4cacf051621fa094c3b1074621f2061c54301862a32091c1290cd102960918149014a17743bf88911bd905260038123014a177403b8023029218bc068800305de05f43ac81cd117617a40ff8b370c720ab412c800882fb048c0ca81cb05aa3d120a4c2d503de048c00180770c5e060c05285dd117a275c32282d50046073418d88bb139a) (ReplayFast.packedGroup 6 0x5c61188b9282bf016447e8354814f0b8c3b3401f9156007c053897700161dac4b341158016362a053c01f0846007c4b3811512f6002c4d98757014e01744124115822a195402e882512ce007c455800b03320e944b98551073e160208ac00b003e22ac171864903860c2c4b3811512b225f428283db142e20941cf87dd039a05c400f896712fa22ac171811512b217640af800b127e08dc0f489ca822b22ac4b3801f05ba04544be800b0b7e14142f387770dde051208ac01f0c920174412800b1479007e08a801f090a05cc053896682e702bc00f411580ba209400f800b12ce0ebc24640af8016123200fc97f12f6007c02e882512ce28c44b983a5115601ec06489811156002c3218a3705aa0ae200fc97f12f622ac4be801f015e259c412897d0c9a0b7c0e1800b103208dc144894b03d23ec44b940af8c9a22ac1a786eb0ec2259c26a821312e5007e4bf897b127e045417682bb12ce25f4455800b003e09ec052c14f03860b642e381450dd21a44393842102e5007e052828f115625f40e1800b003e256416c814505821ba42d886d70a86151c80183991295007e4b388ab029e1934329800b003e07d44a584a9210225ca052c96711560af416c8959014a25dc2e7900d12ea3c5c4a582ed03861edc05789730fba23c41b042bd92fa0bb44b388ab0386002c0a286e90dda1a4438a82bd12b202944bb814f02e601bc16090b90426252c18b8972858307341cf89b0857b22ac00581450dd21b5c7d782bb855225da08ac97b12fe24fc4be882512ce0bb44c088ab0c9a002c15d894b022a28f44ac42bb915601ec1d8864d0016031c51b82b985b209ee3d58958822b0bac00581f5003e0a3c4b1886511b61b944b986db022a09ea14fcee5062d0a560058dbe852719245f8429195362e1c4b3428597aa3b8461b427f800630220ecc1d90bd109ce45c82d9134d085e0ff8216830718ac2e6818280b7016c1ce415d82ba10ac0d78afe84df00c44054265904a19e444242619ade35a41fa8c9684bf002c6368cf31b7e2dec6d441cb8396211a121ce0f0f3a3492103c575040d05fe11e824500be190209ac17f026908ee0bf907c833b05fc0ce423182fe199a115c17f0e8d08161028e0719d1081601f803b193508063eb811c83ef101c54b41cb953a06fe3e38966836b06d427984df0ca2017400e85ad0b2506d602e801d0a7a00ac65341a99bba253a0d1c1a30c4a188c089418f80ba00ac11e417f80162da20bbcf1f000e0812093c127056503ce0e380f282cb19542bd4123801620da034c069068900be0178a1c81770a1c11b402f817600bc2418123159a01740b2892705be21c20b2cb7f121e02ec16f87408247000c3ac839f01a201740b28e990246150c4b58989115e0a1c3e7416584a622ea091c0d10006073445d80bf017a02b474c82730c4e048c788845702ca2c340ff817f19c505960de805d046215fc0bb818f0d1e1b9c4758b7d15f9048e0688e990c4e073417c40bb805e273a03ac0d103ea09943a68631010e0224579402f943a3c5c02e8483017600bc5348870805f287424180bb0d8e3c5c01780750246059416c870b08bd05963ba8928824719347848ee70e6a1cdc347875d02461ed449488e7115e23dc20485652039048e39b875d05b2117c4ad8a4902ca407203ac7c9124900be3638f1701be23ac37486ed0dca1a4434d86db16fe3d144008925130e2be45438aab14ce3bdc7b88bcd00f200bc09c80750ce902ee78b853501a207341768243049e048c05d812b0fca097c132419b855a10f20b2c53102c9065626b8f2d03c505d66798dbf18da36ec0ba8da8832711047de418b847e170c1224007800e10fa051c0070145039e00380e68307001c2254009800e00220bec0070f0905be00381b482cf001c2f5412b800e04aa0a9c0070f1905260038bd08287001c2f64069800e01a209fc007100904ce0038788825b001c49b4127800e1662089c18b07ae23d2071cedd000e434c53640b983823d7a057c0a50b9e403432981cd184e034c1dc816701560a5424c862d0aaa15647db83e514e60c0c5ae40a5842608aa03cc1c3017101de1438292808f0ea41d0402387f6000a00dc007008d002e00580af003625645318077202e1b9436d802280ef01e402e82d50329008e00580af00361bb4523869b0bea002c057801b14c601e402e8a5f12b2008c03b80a502f23dc43ed824714ae3c7c3188a4d0c9e403452e40af8046002c03c805d05fe01dc05780e3022606e40bc812714c629847ee8a590c020d9423c85bd0dda1b940ce90210db63c9a093c02300f2017400580af01c6044c0dc82ff014a01dc0fa81270db61b9418382d50e7e0802093c07900ee02940fa82650c621cec12380e300ba002c01180af022605e417a828f05ce0b32089c2ff014a01dc4be898112b225fc4bb81c30eaa0b8c55d84790b7a25cc7f686e481c702bc0118079014a01dc07181f50e7609945418a7d1ce201bc173823a81c7002c52340af801602bc0528077027e291a057c113004602bc005807900ba0bfc052807701c6070c18389590dca07d410886db07a21cea08ac24705ed038e0898023015e002c07180788227002c0528077027e298a071c179014a01dc80b86ed0dca17d434d86db0fb63dc41238ed11e3e1cec31886270ab607d45308a570f46)))) (q (q (q (ReplayFast.packedGroup 6 0x41404387e50052024c0058cf31b7a2e34636409780ea064c0204075800e002c0209029008a12cc27182b300ea084c06f800301fa0414043812b0052024c6798dbf0d8231b203ac10120a10106008800b008210343c88245045e2762031c891022901060058245012d00563098b7e80233944190400789c20cac0208bdb0022138402086531d060054007802511fa001c02e80e6800f002c0b3879b1a3e00347898075096a1494003817710ba207a020c8fd0016010412283f080831384741800f004a23f4020823f00560a8c173805d162d0106012800b005601740204011804a23f42708ead1d06003c0088c2d00c618943138579162a2de41e3831d02b60d22031c02509c23ab447e800b00c6083404e80df04aa1e9204ec0e70489018e008802509c23a0c007832f11fa002c031802b012f08bc0b488bc80c70efc02e80d300c6054c0c184da80c7017400580418efe36f2008c4e1065e009447e839f0016004442e800b120205a416a8dfc8023010401284e11d0600441978ead11fa06c40314075830617ba033c0831809018e1df837b001631b46508da9059633cc6e0809718fe1a94748889706d2357428b8250808300941df82551da1009601284e120523ab407440258ce20104012800b1b5e20cc0948b7901b617a2020c0250ce2002c6d784e1003a04a481485c520262de442f80650315009600584e10ac212e4012830f035614f447e882f06563a0c11f8245001e0044031885d09f60d2426383d90226255c0ae402580ba20cc47e82ca8027000c00282d50e3e009400980bd07f5009616a871f01fe021c07c812b166d004e05e82530026000c00282d50e3e010411e8051035200940fe8b0d059e01d4318862500cd01d616a8c8480cf040466a80671b5e107c08e406782023c3c17540258202000c00282d500a208f40d48cd500260104043820d041612ac2738e8304b2181c0f086a70dfe37cc2ee80590a220092009c003000a0b5438f80ff0202014403a865f04a60b5411e81f90566004c80c841f05b5014602080a10a2a03e4043810101fe018438f823d07f6094c0d48051105a3a62028c051096a12f422a878306e901460148377135e2bd460784f4800b000c02080050142145407c8087020203fc08a82390c1a018403382ab00a1019e0508271166e12ec26084b306f23a0c2238ce31342019c02c811c80cf1e543f3406181fe07741614051800a1454001811504720404033820d04a6002c6d784b1013e014464a8d611a66354c6ad803b1c6207d41da86a500c202746ab405180a234fc2b3851b0e89014625884eb194238c402886a51afe36141f181f51ba240646be405189d602840e88e310d4a1c6c0288db9062a16343a1851706f210c45a383ed07e63e5c6ce40519c621a9438d803b09d607441da851b03ea01446cb8315165d0146020832d1b4636d41f68050813f12c40e88dc31abe34f46c18db71946406c28d858d0d4a049438d8da500a20fb47cb89fc813b1c6c028406187da3e5c156826080a340bc5a3841b086219748224005800a0082012c2bb0016216454a4021801636f2002c00500422c94080805900062c940808025113a27fc04380f902022eac39080ff008202f459b827102b100960018b25000a0084043810101fe014411c80f9129a040414e88c70049014604387d1047a1c84035889d0cbe02747cc4021964a0014001820d0042002c19c805d000608341c3879d1b390086080805d0fc60b42002c003000a0084592805d01f2021c08080ff20323ab425987e31b5e2cdc3f2812b0566047412987968043010482880050006008408080df041a045411c80511b5e38846a68569082e0f3a028c3530016368a010c10100ba3ab425984ab00820cb41448ecd00a23b4444e862705ea00947878daf0ace1042002c003008200141448ba5065a3ab425584b31d9a014410181011da2227417a80251b7d00160028b25020233545d28e2d174a040401083531c890086020832d174a0404722805d00de0e841be87cb06c6240c5538e71154900160028ba51c75001600282031d5a12cc020832d051201840808bab00422cda028c0610082014404f824901822eac010400584a6000c5928101022a35c410682391b522f8c35286a7000a1bfc6a587291a9109ae0858cfb090d0906063864d140a1b94358826b04810c064c982e311650bee0058df31b150be60058d9885ef33a45f0835d19e909ce3298cde842b08541394231a0a6080200bc231128a005c67b8b4b1b39005e00b8b4b09fe364c2678c6a802f316c6768ce9002e37da17acf130aaa15645b1903285d72bd415b420989d20c7a0c3c0030eda0b545ed8edb06423af459683bf0fae0aa4329812c80db01b426e4129830e04a456183a5110d041e3f282091582041a0d6c643167e06b216ec39f00ba0a3406984b682df14ec296816e85a3002c6d740e589ae039202dc06100b50b3631281a106010b0e56080f902550b0611789be857b00fc380403d807a00ec5f241a388da068a041c59101060fdc45e415b82b610aa15dc00b1b610ae654d896708c62a8a147c43d04810a2681484ab208909ee32a833a80db01b40abc1570ac508de053848a816f002c00f886b16aa02dc445423199f22d2c6cf417982f2067436f82fa8427110404541f586b213b20b9c59f058d) (ReplayFast.packedGroup 6 0x3b2006c2ad001900ae645822d1945003601580af001900ae057802b010902be02e8001800e0002050c0af00ba1dea02bcec3025d00be54b8057005e0fbc08982ed004a0044017887f00ae2b3c1d88113041a002c05080c10432295a050c02f10fe015c56783b1003e044c50e815b15a500be01281c300ae2b3c326800b005e0b5418586e90ee2044c17682e715a2279c52b402f80ae2b3c06d83a3157a034c1cf8025038600bc2a380a1039a044c0058f230dca1ac47aa823d021a0c6c19681e9017a01641338061048e06a206dc02f0142002c6d783b9157a032c050800b1b5e0ee455e8025038600bc02b8acf1e4609b437685050e2a2b4471282a91591028602b8acf159a0eb406d405780ba21fc02b81f7074a28c455e405780ba21fc012800b03322b4432881c102261fbc05082d505b2295c569848f00ae173c55c85310df617ec74f40a180ba21fc012800b00f602845188abd01920c64569411f8a122e52050c00b159a14cc0508b988227273c54b811300fe0092089c00b0649021618780850d76044c042857d02be0b8408a41138afa0214001817701aa2e942f48cb90a6201740898a310ba1044e1148112810b15f429e805d003a02140c0854f1b8e0bba042c0850006047c1aa89be810b15f402e801d02ee0214172829b186608444b8408582ee17a42be819100ca06ac02e88e50caa02bc6d7811d010a000c2988ba50ba106064d482ee82ef15f429f866f0cda0d3438c8b71049a088c0e983e109f105b6337866d0e32112475f416990c6005a0b3cfb11e810586328849e82bb053411d412b8256388a0adc283018e06ec71181598dda09043418fac8033003c00c81ff02d9004e07c80ff166e09c400941539e1e1894345874f0dc224f421641498c021faa09ac2e3022904ae3978f30824b08340ec41238eca08cc1138bec82271db4177811481e73b441df40e986b20d2a073c39f05d5014e110805281770b7c05d406180c2000a01fc03f04dd0376326834e81b7002c74240d78016211a061c1611bc90216042821e815f1b444df409f813e01740df83ad0715028604f805d003e1eb42338778813f027c1d781be813f1214132409788a6226a03ac5ad0b6618ea012c025122a002c7f18ee680cf168c31f80a102690096480801f004a027c005891710260ec46d783c3012e243c06180670016246c2358025122e388c373875d015e035c5d188d112320bb403a40af815e246a061c00b1236388c376868300de1bc446880d7015f1804479409f812e002c04f83b912663d6c14e409f812e243c48d8025122e002c4868545074636bc00f846b1c461b9c04f87e10eba22f428289190ca602bc05bc8370e3a2172057c1cd011203f40438f97028e218c2d18ebb0bf60524401409f8a12002c1d187e1003d025e04f8813038e025c0128917001602dc0578919112237cc28280c104da2342060c755078636ba057c0af013e204c0e38097004a245c48d863f0016007c7118c49121a030446880dd01861f8430d80d7804a245c005842711e5030e01289170a120c842d588bc8183246c00f800b1c4602bc04f8813004a245c40c8075117902de08a80af813e025c16a80af003e246c4098025122e0b540e3863f00160bb445e80830a12206451b8c5d0fc2030c46840af813e204c0128917012e0f0448c409f803e009448b809f077224342a28097123618fc00581bd1c461f8437285051232194c2668f111226115c2ff81ad0456168c050c5bb0bdd027e1688097803e0e7c01289170762204c0e683ed1236002c7118257122611b424a407587621b9435886ed0d06151c76c8f9d0de1009e1e38dae804b01744098025122a24041d780ae804b017440981c70016009c48c8075117a224459d86ed0d062404262890d076e09ec012809e80eb01d4518890c80eb009c48c86490caa017440981c700160dec0648097000e010416a8b3b0dca1ac448083a501e602b402e8f0104b6091c03a40979202025c19a809d8016200a04bc05d10260e94064837b004e246432481c70016048c0378e87146e19fc6f9870f1e2e160a013c7b10b3a017404b83b7121a0e7c013809d05da204c064800b01060c6448d409d8caa17da04bc09d0af9009e05080c112020b5415489110022025c013890d066e017440983a5001623442c180b70e2e01bc362836d01a9025e16a89010022195404b40c1876e027413d40b780ba204c1cf83b70de20a7c48640a185aa1eac046409f80ba023c10f8900813b24040128651012f002c2384075902623445d3890c8097002c0148dae8083012c02080518406000c00e8007005215f40058daf00220fac02f8075013a01443c88ae911120eac04b8ac480a302b40228e671ede1014249818100a2189c1ca80b6813b017c00e8daf1cde025e58f84e480eb012c0208003041a080c022801d000e00a42be800b1b5e004404b80751cde3f343c884e3081a3dbc20285af0fe20a9c06b409799ce363c6c68c691d62362203ac029009601041f581e90006001c2be8011001637cc33980750f222ba448c8a270a8e22240e0840b1db101d602280f7092a124c15382cc8097010400380290afa002c6d7801120523e5c00184e30f222a8457483ad07462b945628b4d1e1e24cc200862700a22272014c07500960cbc02084b3169e025c06f800301fa)) (q (ReplayFast.packedGroup 6 0xe601c867c8067002c00c804b009a00cc54e404d8012006401281c30016017454f8f230dca1ac43f38933152a01340d780d114222dac123804f00de0b141358067154239c454c8f0f169a189409d406780121f2a027c0090032002c4998a95004a070c02e8a9f1e461b94358804d01a2284452181e90dd21dc40278a990f96017454f864d004a2a8481c8cd705fa1dfc2d1828e809f002400c800b12662a5401281c300ba2a7c79186e50d6201340688a11148607a45b580cf035e1bb438a86e90e461f2c81c80090f962a8454a81cd004a037c7878b4d068e054c313845715460f2425585d508060cd426c80ef0132013c01784a10b4a0ffc0598c86809f11b4148404d801216a2025c00905a100ce04f8ee6803700241bd8b6b008e042450840198016002414e400d8216002600d86c7009a012c1cf8067006600240068018809b0024019804b073e03f402688c88033013c00c8a931f2623fa027c8b9009b3e4c4ec4019803225947b18469046e3c6478b895c80333e4c4538f6308d2029c78c8f1705022332006c497003d0026027839f009601a400f84691e32006c36383bd00ce0a042418f6305aa00cc004800d133208542e7801902ae020414c82a7009901a6019800d00d228ec4a34069801a28ec03482d50096019c0198009003600341cf88c90f9a09f44de85cf0d2e27942da89ef00ee00640ab8081053201361528b37009a198c3e040698066012c1cf811708ce276c019800905da083a033c033009601744eb804f00361b1c1cf805d1ed60c04033849700ba23ec7c98a9080cf017449c8f93161d012e07e801b13aa012c143801b0d8e0e7c01282df00ce2a7405d811f03d23ec4511406780360efa027c00d1475012e00d800d0096091402e893105da0b9c58487ff14e1012e00d805d1616263c49886c713ae0b7c80b86e50db6012c42d801b00ba263c5478f71048e03ca025c05d0036263c585893113ae0b7c80b86e50db61ba43488ab1009601fc1868b0100f229c41748ed51d822a3a025c01b00ba24c44eb8ab100fe0b7c4c781b9001a2c24285804f052630742d18137009501561768bda801300247288054802b0f7c00a40558052003421e82d5001a0b2c00d81ee801300a4000800d00aa0aac0044055855a00a2029c1231889006e006801b00a6091200dc05500a6224400883b9011a08a400d800d0fad006e029806d00360ee4006839f00ba04740128a11152a2a7c06581c300ce26fc039827701ba141c281877f0dd21bb437282a900221a4438a86b115323ce45218b6b03d6053c0f4844f01322ccc6a0823502d6061413a406780a6025202ac11500a700340cd805300aa0ab45774055877207340298653141e0154034805d00da029422b82d5001a0e7c3eb8201004a0bfc03989bf14222a5454f8a991546140c2a380cb0386051428085730dda1b9438a86b100ce0e0c134814903aa17f42e0822a80d304b40348131155d029620081a501c5015603680530ca60734507805516a617bc081879b077217a40524055816e014c02a84cd00da0ee4006800b004a007c3eb8a11152a2a645518a9b019611da05bc01b039a0ee40068ed700d1015602a802e80e7047402e802500e626fa02ac05300da0ee41cf8055016e26fc17486ce816f00340368415073e0174157860b050a08b4112802500fe01ce5088a9f0a8e185a02ac0530ca61774036801b0772003406f8b2d13f20cac1a18073065a27245db84c9001e081c2f48c371c9e015471340a580ba00947ee800b13ae27344ce89d1137e26ac32680a50951014e15582ad00a501b600d81cd001a2352029c00d00970004004401b8016006c019c00d0595006e006801b10ba03f44df401b80360b5407e83b900ba01ac2f489d70096228c45f80330621012e1dc80fd00ba01ac2f489d700360b540a289cd00671bac3b0839f077203f403585e9017e02f4335800d00ba275c4df85450f4e27643298033106e3ab4125873c80670ee407e806b0bd2003405b89be8037096407e800d00ba012c69180330f7202f405f805300361f5c08e8edb042e01b200dc05301fa00cc02e87b90096348c32980fb039a003416b811d1ff60c843d584c31e3e006c0be824f19fd014e07e80330096040469182a90772003402e822900d603642f4811d13ae061c2b48c1e8067012c0808d230bba03f41dc800d01be04145fe8d870066014c0358d36806700341dc80fd009604040828d891b1e132c5fe85dd01be361c01983e700a90416082885d0f563b6a082c2a90ca63af40964101809603f41dc800d0016363413b80110775012e1cf804b01fa0ee400684a5022903f6006819b012b00341224089812a1afc6684013810e1c7c009400d80060034080800b041a037c3d2400d83b600340018087011203f4082812f085e02a42ca810708260aca097c2550202037c00581f28257002c0ba40758016218a006c2b100ea00342868459001604ac23983f91d6904ae0018087041a2dbc40340758016000c106810101be1e9400580030112040407e81050b6a037c03a814720de00bc00f8025027a312c6518c9d118a322a006c45907da003200dc5b50035044e1568114807b00f464640ed851a432c4ca8c4c81b7000412d40c180020452057c12b0d3a10cc399405b80b60efa006c00b1d6900060068001000e) (ReplayFast.packedGroup 6 0xc155825300ce0ab403b8095081e015c0158bca80af026c27f86a5022217a409282b5057e015a03bc2ab00a70ab40a8401380060aac129800b0026026403b8cf3055a0004446801f00a6301c6058bcb00760272029c001006222340298263013b079c3528e91013a183c2318d63208636b204ec1e70d523ba475185391ab102661fc82ad083200ba009c00b0556094c0008013055a36fc6798ca11aba370428d803b0c1e0652009c00b1b750016002801280a300140284095800a2cd2048c0052069023e0028c50811700140944087800a3ef2042c0050169020e00288a080ff001404140098012242a03cc009173501de002877280cf00140db4061800a3b2202ec0051065012e002886e808b00242634043800a20f2020c005108500d60028830803b0014444401b800a213a00cc00510510046002884c801b00141e14009803a001600880050336001416580090142012a004c009169a0014004810b001a00640e68011000a002410f8e6700923ab40d98f5b087a12cc20082a101d90036002800900ba003400d875f153d006e02e800d015a11b400f800b15d62d5456f40198032002c00882d50096193400d8aa3006a159c0128067003e051455090db0dd200bc3b881a319ae2a6201ac019000a0c6c00c801b004a070c005801105aa2a542a2857100121f2c00f87e7004a0734002800900ba2a843bf90db1eaa00bc087846d0f15006e005801105aa01045518025152a051437686e50d621b8c34d8a9b0bfe00940e187e90016004416a804b000a037c15c801f0cc22d540bd8b87031a0dfc05680350236067400d814b0ce901060208019953a004416a804b013e035a008c043008a004400c40438086018409a802480c3012c02e8fce808b011402580431202002c05082df0395010e0218045800a0912021c3e7039a0b740254041800a0c6a01cc0051649003e2da800f118e3fea007c00f006f00a40b2400f8072003c002808f0ca602d476480410086283c0228037082612bc15481f0808b0e340f680c31572050c0b78e9902fd010e01c80450086124400583f9005d010600283c280730014045805f011e00de463823c806715a429b4027953e008e551802920222774019858904f6009c32180232072017400583050dca1ac401b825b104625244b48247174d00de0148033202227742c4857d004e190c1cf805d015a208c72e89488067009c014857d073e002c3574027805215f41cf802320723d8c54e800b1c461b9436d80290afa0e7c80889dd00ba162401380ad04b6091c7b88a78804f190c43a8e5d1421008e32882ed0bee00560149010802723bc013400d801a001600980010006005400280db047200cc29d852d0152059a00ac0130002000c043820d00120014864804b001600547cb8023056e034c66a80ab175610ac2008174804740a425680050026000406d8009219207346e480a31e81005600180050026036c11c8594802701040058009053a002c0258003041a0054009809100060834002804b0016037c0e780231b3633a463585e1006e19dc28f86a91aaa128c774825502c63672011c003041a0014025800b01be05043ce832319ea316c37a85e100721bfc670849d04aa1ae200acd870f8a0cf2002c003017a018400980050e3e008c159400580160b540028cf28027012c005801500064064106801305aa000411c800500ee0abc1024013802a000c05e901905a603e407f804b0016004c38f8ce719ea33a459b802306b209c46458cf107e600bc2da9038802b00240258015056e3c3c31287cb039a0ab422c800b0006043414e8f55010e0334089845b05b50056001820d1266002c0048459053a4324156804b1202044c81c82d91ff6293407383d30b9e137438c83c50c8e0054121407799ea336467b8ce90ace03a2039c5dd040a0be43ce8cf5041233aa036cfb1008d01a6034805d011e013c014820d0ac208f4222806d0d3e097a036c05d011e0834028809d00160792023c047077e0b42034c06900520582034c04f00d2017402840698caa00a408a8749202215ec35d838f01d6200c81c4063838e031c0ac8308809f15f4014c00100ba007429e8ca70a7e00a41cf8073010a013c0238551073606bc00e8115072e37ca027c029073e0214000805d003a14f4653853f0caa28c424d8115034200741cb8076805300040da8063005206d41688579000201b42a88073073a06bc02e801d009e0bea014c07911fa01cc04e806d05a201e4291800100ba007465380c1005215440c7805f1f7a01a40fe82da80f3000412280298e92000401480730fae0b02014c2d1000200a2036c06d00f20004122800b0a7a017400e8ca7066101e6003806d00e61f5a036c2d100021d2403c806d047a01bc02e81e910ea01fc06380c9142501fe00581c701ea19fc34086b10dd6219450c8a43155101e647e8073013901b6000823d00be15dc02e801d00d900de09081df17c600dc63d407785b6086c1d2881a80e701dc042807900e61c6203bc07700fe0004040c719047901fe00180010a7e09541a6802901a901de03f807900e701dc75f807280ff000c000853f0a7a05b400380d480f3000411e4077884a13ec000853f00e614f40b940738002120411e406d9f7a07e4034c57905ca04fc093404f800214f429f82c705920d6a026c3fd1849))) (q (q (ReplayFast.packedGroup 5 0x2c3d08003006a17241cf8006807b016c01289d907b626fa01bc05b13aa017402589da8037070403d8e888023009401b801100360b8c024899d0ffe04541738042806f004401b8a2707b62842008c0111446010401b8a29003e10dc37286db0ca601244ce8941007a3dc4501403d8092267417684c3104e01145088041006e28a446d8a1b00f210dc37686e307620a2c0e3824705e23cc45108ebd06de379402b85cd0a62025c22b8055089900465148a0300ca004401e803f008d0196020804b8392007a023c0471eea0ecc01b4049841a00dc4ce8041142201f4005850904fd006600c804916260552015cc4303122f1a014c1c51671009e02580290ffe009a002c00b000900562d290d11231001e40780071b5e36fc00a8dbc80130024015405b8012275a029c0090115013e00482fe8097002404140498012012a00cc009003100460048010808f00244a9403f80121f5201ec0090fa50036004800c806f0024512402d80122ba2014c0091271009e0048a76802b00242b3835f153d0016002800980120052011c0c501e900260048002802b0024005807f1809002600a8039001100560048013048900260058027002a002401f8021041a00a42b08023008e09e41ee82f7009215bc3568b7b0df2364c3828c00804f002401f8069047201b200ac027009e002406c81b1007e005401e820d005204ac2378647034e07ea013c02d0016009a016c0090aa63314048402790ba008a004c02d001200a46df4009804e0024016820d0ac236a45bd8cf2804f00b46364009806e013c2b08009005a06c442e80268093013c1c48076806f00dc00485610fda019a01bc009048900b60168009031500b6011800906e20024014825b004600840148561107241d426883670d523ba4776906f005900260058029001200dc02780690556014c12d8091012614b402d40378aa2011c004c015005200dc32a8a310a9e1534011806500120124035809380c23d02035c23f00d62172004c0090bdd01960058023006e153c518806480ef1584033c7d7004d01964018ecd106d015e2aa852e807f195401f40498052067a01fc0291e0100f601489dc80770af401f803c8027094c1558013001600e4024809501260a8411f8ca1041a00ec173894e80930aac005801300020ab410684d9040a33cc0f186ad0df2218c1938d98807733cc602803b1b0210ec6d1402b92be22cc44f89928027002c01582ab0026015c00188368027000467984b10056004c1558253009203dc03380651eb610046508e310d4a370469d8dbf1aba36f41ab8db480cb019433740678006217401589be80af0ab42fc402b99e6) (ReplayFast.packedGroup 4 0x1d12007c00f000a0a841178002801f00145af400d80ea2c62003c005009a2c62002c005010e017c15583ea800b00141ea800304720004003800f001a40a403084ad0072059a007c007000a0f5400182390002018481484ad0072059c02982d0800f0f54002800304720184003800d00260dec000825b055a059c296800b02d1001e11c806f001636bc029837b1f62004c00082d504b60ab4837804f004a007c5d08016800b014400283d5001e0bec00283d50006001c00786730022002c00d4007800a0f54007800b053a001a00dc39f07aa000c0278025022a0b8c01680630039003e042801b001e008a00dc01b0565008e15480030102016400580728037198c32982730265001e81c81148007276c02d805d00060ec44df40038006006c00f805d0016016c01281c31e461bb433280b10f861efc37286db0d0600d412e864d137e01fc0038023032e0bcc09c80891fbd006e01281c30016017400f805b1e461bb434186e90d2200dc4048463005e274c0d189d1137e01fc07881890035000e01281c30006002c02e801f00b63c8c37686e30dd21a4401b8653015e13bc04b89d30c36202410e802f0b4626fc0d1879b13a20234194403580b60094005805d0022031c0e18f230dda1a0c4df8007876202e2001c03d004a276417181c300b6)) (q (ReplayFast.packedGroup 3 0x8fc0f482e705da0b5400782ad003e15a406d808f0012009c1238019002e115c5ea801508021d8c61b801b188230445d88769030a03840a68170802b023c017813d1232005401440178ad21aa477484d7041a003c00280210056183c5e18c1301ca061407081190b4a005c759402197ae00cc667401f800a3012008c01300020a5401080110016135c106800f1b0236a46368ca102320dac189807100490046106803103be1a9474780db0a760dec0eb800b041a00c40ef86a70dfe368c00881b11b5d00760028c3e803700145e040178d561d2c35281110b0e0a5c5df814d02ba05e409e858a802308342b38b730946) (ReplayFast.packedGroup 2 0xb19e6000400282ca8003000c00080050489000600082950556004c156820d000e00240064007800e00247084007855a083400280090076337435486cb05ce08fc007879d06ba001a007c6291b320f3412e823080130aac0088001003a0044004800518790026009820d08fa1a940888011000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25845 : (runProg 6 (evenMask 217) (s25845,get4 s25845 0) p25845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h116
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s25845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4659,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R Z5442 u126 126),Z961,Z961⟩,⟨Z2167,(R Z6798 u88 88),Z2167,Z2167⟩,⟨(R u63 Z3128 63),(R (R Z7743 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z163,(R (R Z4870 u38 38) u102 102),Z163,Z163⟩,⟨(R u32 Z1191 32),(R (R (R Z5677 u38 38) u93 93) u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7017 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3395⟩,⟨⟨Z392,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z392,Z392⟩,⟨(R u32 Z1623 32),Z5857,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2654,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2654,Z2654⟩,Z3651⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1998,(R Z6482 u116 116),Z1998,Z1998⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R (R Z7496 u44 44) u88 88) u108 108),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4751 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R (R Z5476 u38 38) u102 102),Z980,Z980⟩,⟨(R Z2214 u44 44),Z6839,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7777 u44 44) u108 108),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4903 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u49 Z2511 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3463⟩,⟨⟨(R u1 Z426 1),(R Z5034 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1733 u38 38),Z5998,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2731 113),(R Z7276 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3706⟩,⟨⟨(R u79 Z743 79),Z5219,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2035,(R (R Z6654 u44 44) u108 108),Z2035,Z2035⟩,⟨Z2961,(R Z7532 u88 88),Z2961,Z2961⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4803 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5506,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2329,(R (R Z6877 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u63 Z3267 63),(R (R Z7823 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4930 u76 76),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1370,(R (R Z5792 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u113 Z2536 113),(R Z7155 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3525⟩,⟨⟨(R Z484 u26 26),(R Z5066 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1789,Z6162,Z1789,Z1789⟩,⟨(R (R Z2800 u102 102) u126 126),Z7333,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3764⟩,⟨⟨(R u15 Z763 15),(R Z5269 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z6726 u44 44) u108 108),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z3030 63),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z4218 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4835,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,(R (R Z5623 u38 38) u102 102),Z1132,Z1132⟩,⟨Z2355,Z6920,Z2355,Z2355⟩,⟨Z3324,(R Z7850 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z356,(R (R Z4981 u76 76) u100 100),Z356,Z356⟩,⟨(R u32 Z1412 32),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2573 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3596⟩,⟨⟨(R Z562 u76 76),(R Z5125 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1840 u44 44),(R Z6354 u88 88),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2859,(R Z7409 u88 88),Z2859,Z2859⟩,Z3829⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5295,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2121,(R (R Z6750 u82 82) u88 88),Z2121,Z2121⟩,⟨Z3086,(R Z7657 u116 116),Z3086,Z3086⟩,(R Z4366 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4734 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z967,(R Z5450 u93 93),Z967,Z967⟩,⟨Z2179,(R (R Z6803 u88 88) u116 116),Z2179,Z2179⟩,⟨(R (R Z3175 u93 93) u126 126),Z7752,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨Z179,(R (R Z4874 u38 38) u102 102),Z179,Z179⟩,⟨Z1201,(R Z5691 u93 93),Z1201,Z1201⟩,⟨(R Z2477 u44 44),(R Z7031 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3417⟩,⟨⟨Z401,(R (R Z5018 u76 76) u100 100),Z401,Z401⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),Z5869,(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨Z2666,(R (R (R Z7252 u44 44) u82 82) u108 108),Z2666,Z2666⟩,Z3666⟩,⟨⟨Z689,(R Z5175 u78 78),Z689,Z689⟩,⟨Z2004,(R (R Z6550 u44 44) u108 108),Z2004,Z2004⟩,⟨(R u49 Z2927 49),(R Z7503 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4765 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,(R (R (R Z5480 u38 38) u102 102) u126 126),Z984,Z984⟩,⟨(R Z2237 u108 108),Z6849,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3252 127),(R (R Z7787 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4911 u76 76) u78 78) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1324 90),(R (R Z5767 u100 100) u126 126),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2524 49),Z7128,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩,⟨⟨(R u65 Z441 65),(R (R Z5041 u76 76) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1758,Z6026,Z1758,Z1758⟩,⟨(R u113 Z2739 113),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3721⟩,⟨⟨(R u79 Z748 79),(R Z5237 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2039,(R (R Z6676 u44 44) u108 108),Z2039,Z2039⟩,⟨(R Z2990 u26 26),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4807,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u22 22),(R Z5591 u93 93),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2340,(R Z6884 u82 82),Z2340,Z2340⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7829,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4936 u76 76) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R (R Z5796 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2541,(R (R Z7163 u44 44) u108 108),Z2541,Z2541⟩,Z3546⟩,⟨⟨Z512,(R (R Z5092 u78 78) u100 100),Z512,Z512⟩,⟨(R Z1815 u100 100),(R Z6194 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2824 63),Z7362,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3773⟩,⟨⟨(R u15 Z767 15),(R Z5275 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,(R Z6731 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R (R Z7573 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4841 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u31 31),Z5635,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2364,(R Z6947 u88 88),Z2364,Z2364⟩,Z3331⟩,⟨⟨Z366,(R Z4987 u76 76),Z366,Z366⟩,⟨(R u90 Z1424 90),(R (R Z5814 u38 38) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2597 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3616⟩,⟨⟨Z579,(R (R Z5149 u78 78) u100 100),Z579,Z579⟩,⟨(R Z1894 u38 38),(R (R (R Z6383 u44 44) u88 88) u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2872,Z7447,Z2872,Z2872⟩,Z3847⟩,⟨⟨Z917,Z5300,Z917,Z917⟩,⟨Z2134,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2134,Z2134⟩,⟨(R Z3097 u44 44),(R (R Z7673 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R (R Z4555 u38 38) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4741 u76 76) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,(R (R (R Z5464 u38 38) u100 100) u102 102),Z972,Z972⟩,⟨(R Z2184 u108 108),(R (R Z6813 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3199 u30 30),(R (R (R Z7760 u44 44) u108 108) u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4881,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1251,(R Z5705 u93 93),Z1251,Z1251⟩,⟨Z2495,(R Z7051 u82 82),Z2495,Z2495⟩,Z3434⟩,⟨⟨(R Z405 u88 88),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5935 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2671,(R Z7258 u82 82),Z2671,Z2671⟩,Z3683⟩,⟨⟨(R u15 Z727 15),(R Z5188 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2010,Z6578,Z2010,Z2010⟩,⟨(R u113 Z2943 113),(R Z7522 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4774 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,Z5491,Z988,Z988⟩,⟨Z2295,(R Z6860 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z7795 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z258,(R (R Z4917 u76 76) u78 78),Z258,Z258⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5783 u100 100),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2528 113),(R Z7142 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3498⟩,⟨⟨(R u65 Z450 65),(R Z5051 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1762 u100 100),Z6050,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2753,(R (R Z7291 u82 82) u116 116),Z2753,Z2753⟩,Z3739⟩,⟨⟨(R u79 Z752 79),Z5244,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2049,(R Z6702 u116 116),Z2049,Z2049⟩,⟨Z3005,(R (R Z7549 u88 88) u116 116),Z3005,Z3005⟩,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4812 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1075 u93 93),(R Z5614 u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2344,Z6892,Z2344,Z2344⟩,⟨(R u127 Z3295 127),(R (R Z7836 u44 44) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1392,(R (R Z5800 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u49 Z2545 49),(R Z7167 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3555⟩,⟨⟨(R u15 Z525 15),(R Z5098 u78 78),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1822,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1822,Z1822⟩,⟨(R u127 Z2840 127),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3795⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5279 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2107,Z6738,Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R (R Z7626 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨Z146,(R Z4847 u93 93),Z146,Z146⟩,⟨Z1174,Z5647,Z1174,Z1174⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6972,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,Z3357⟩,⟨⟨Z376,(R (R (R Z4992 u76 76) u93 93) u100 100),Z376,Z376⟩,⟨Z1464,(R Z5834 u126 126),Z1464,Z1464⟩,⟨(R u49 Z2610 49),(R (R Z7209 u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3620⟩,⟨⟨(R Z589 u44 44),(R (R Z5155 u78 78) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1912,(R (R Z6430 u44 44) u108 108),Z1912,Z1912⟩,⟨Z2881,(R (R Z7463 u44 44) u108 108),Z2881,Z2881⟩,Z3860⟩,⟨⟨Z940,Z5310,Z940,Z940⟩,⟨Z2144,Z6767,Z2144,Z2144⟩,⟨(R Z3119 u116 116),(R (R Z7681 u44 44) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4600 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4747 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z976,(R (R Z5472 u100 100) u126 126),Z976,Z976⟩,⟨(R Z2188 u108 108),Z6820,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3237 63),(R Z7766 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4899,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1264 90),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2504,(R (R Z7077 u44 44) u108 108),Z2504,Z2504⟩,Z3454⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7268 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3694⟩,⟨⟨(R u15 Z735 15),(R Z5210 u93 93),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2027,Z6598,Z2027,Z2027⟩,⟨(R u113 Z2953 113),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4782,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z5501,Z1004,Z1004⟩,⟨Z2319,Z6873,Z2319,Z2319⟩,⟨(R u127 Z3263 127),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4925 u76 76) u93 93),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1362 u31 31),(R (R Z5787 u100 100) u126 126),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u113 Z2532 113),Z7150,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3510⟩,⟨⟨Z460,(R (R Z5055 u76 76) u126 126),Z460,Z460⟩,⟨Z1772,(R Z6090 u116 116),Z1772,Z1772⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7310 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3760⟩,⟨⟨(R u15 Z759 15),(R Z5255 u93 93),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2065,Z6715,Z2065,Z2065⟩,⟨(R Z3012 u126 126),(R Z7555 u88 88),(R Z3012 u126 126),(R Z3012 u126 126)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5619 u38 38) u102 102),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2349,Z6900,Z2349,Z2349⟩,⟨Z3317,(R (R (R Z7846 u44 44) u108 108) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z343 79),(R Z4963 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1400 32),(R (R Z5805 u38 38) u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2549 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3579⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5118 u38 38) u78 78) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1830,(R (R Z6274 u44 44) u108 108),Z1830,Z1830⟩,⟨(R u127 Z2849 127),(R Z7403 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5283 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2112,(R Z6745 u116 116),Z2112,Z2112⟩,⟨(R u127 Z3063 127),(R Z7649 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4361⟩⟩,⟨⟨⟨Z158,(R Z4865 u100 100),Z158,Z158⟩,⟨(R Z1180 u88 88),(R (R (R (R Z5663 u38 38) u93 93) u100 100) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6996 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3376⟩,⟨⟨Z380,(R (R Z4998 u76 76) u93 93),Z380,Z380⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5849 u126 126),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2635 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5160 u38 38) u78 78) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1922 u102 102),Z6467,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2899,(R (R (R Z7480 u44 44) u108 108) u116 116),Z2899,Z2899⟩,Z3866⟩,⟨⟨Z950,(R Z5433 u100 100),Z950,Z950⟩,⟨Z2154,(R Z6790 u116 116),Z2154,Z2154⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7736 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R (R Z4613 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4688,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z964,(R (R (R Z5445 u38 38) u93 93) u102 102),Z964,Z964⟩,⟨Z2168,(R Z6799 u88 88),Z2168,Z2168⟩,⟨(R u63 Z3140 63),(R Z7745 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z164,(R (R Z4871 u38 38) u102 102),Z164,Z164⟩,⟨Z1192,(R (R (R Z5678 u38 38) u93 93) u102 102),Z1192,Z1192⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7027 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3397⟩,⟨⟨Z394,(R (R Z5013 u76 76) u100 100),Z394,Z394⟩,⟨(R u32 Z1624 32),Z5858,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨Z2660,(R (R Z7235 u82 82) u116 116),Z2660,Z2660⟩,Z3654⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z5168 u78 78),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z2001,Z6486,Z2001,Z2001⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z7498 u88 88) u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4758 u78 78) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z981,(R (R Z5477 u38 38) u102 102),Z981,Z981⟩,⟨Z2229,Z6841,Z2229,Z2229⟩,⟨(R u127 Z3248 127),(R Z7779 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4904 u76 76) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1318 90),(R (R (R (R Z5760 u38 38) u100 100) u102 102) u126 126),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2514 49),(R (R Z7092 u88 88) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3465⟩,⟨⟨(R u65 Z434 65),(R (R Z5035 u76 76) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1735 u38 38),(R (R Z6010 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2732 113),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3710⟩,⟨⟨(R u79 Z744 79),Z5220,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2036,(R Z6662 u116 116),Z2036,Z2036⟩,⟨Z2965,(R (R (R Z7534 u44 44) u88 88) u108 108),Z2965,Z2965⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4804 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5507 u126 126),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2330,Z6880,Z2330,Z2330⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R (R Z7824 u44 44) u108 108) u116 116),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z300,(R Z4933 u76 76),Z300,Z300⟩,⟨Z1375,(R (R Z5793 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u113 Z2537 113),Z7156,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3536⟩,⟨⟨(R u90 Z495 90),(R Z5070 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1812 u100 100),(R Z6174 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2806,(R (R Z7338 u44 44) u108 108),Z2806,Z2806⟩,Z3765⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5270 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6727,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3031 63),(R (R Z7564 u88 88) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z4219 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4836,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R (R (R Z5624 u38 38) u102 102) u126 126),Z1141,Z1141⟩,⟨Z2358,Z6922,Z2358,Z2358⟩,⟨Z3325,(R Z7852 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z359,(R (R (R Z4982 u38 38) u76 76) u102 102),Z359,Z359⟩,⟨(R u32 Z1413 32),(R (R Z5811 u38 38) u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2575 113),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3613⟩,⟨⟨Z567,(R (R (R (R Z5129 u38 38) u78 78) u93 93) u102 102),Z567,Z567⟩,⟨Z1871,(R Z6362 u88 88),Z1871,Z1871⟩,⟨Z2860,(R Z7410 u88 88),Z2860,Z2860⟩,Z3830⟩,⟨⟨(R Z887 u22 22),Z5296,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2122,(R Z6752 u82 82),Z2122,Z2122⟩,⟨(R Z3094 u44 44),(R (R Z7662 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4368 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4736 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5451 u93 93),Z969,Z969⟩,⟨Z2180,(R Z6804 u88 88),Z2180,Z2180⟩,⟨Z3182,Z7753,Z3182,Z3182⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4875 u38 38) u102 102) u126 126),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u32 Z1202 32),(R Z5699 u93 93),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2478,(R (R Z7039 u82 82) u88 88),Z2478,Z2478⟩,Z3418⟩,⟨⟨(R Z402 u88 88),(R (R Z5019 u76 76) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5870 u126 126),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2667,(R (R Z7254 u82 82) u116 116),Z2667,Z2667⟩,Z3668⟩,⟨⟨(R Z692 u30 30),(R Z5179 u78 78),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2006,(R Z6558 u116 116),Z2006,Z2006⟩,⟨(R u49 Z2930 49),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3882⟩⟩,⟨⟨⟨Z35,(R Z4766 u78 78),Z35,Z35⟩,⟨Z985,Z5484,Z985,Z985⟩,⟨(R Z2238 u108 108),(R (R Z6851 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3253 127),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z244,(R (R (R (R Z4912 u38 38) u76 76) u78 78) u102 102),Z244,Z244⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5770 u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2525 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3493⟩,⟨⟨(R u65 Z446 65),(R Z5043 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6030,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3724⟩,⟨⟨(R u79 Z749 79),(R (R Z5238 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2040,(R (R (R Z6678 u44 44) u108 108) u116 116),Z2040,Z2040⟩,⟨Z2994,(R (R Z7543 u88 88) u116 116),Z2994,Z2994⟩,(R Z4061 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4809,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1048 u22 22),(R Z5596 u93 93),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2341,(R Z6887 u88 88),Z2341,Z2341⟩,⟨(R u63 Z3272 63),(R Z7831 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4953 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,(R (R Z5797 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u49 Z2542 49),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3547⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5093 u38 38) u78 78) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1817,(R Z6198 u82 82),Z1817,Z1817⟩,⟨(R u63 Z2826 63),Z7370,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3774⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5276 u100 100) u126 126),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2084,(R Z6734 u88 88),Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4843 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u31 31),(R Z5637 u126 126),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2367,(R Z6949 u88 88),Z2367,Z2367⟩,Z3333⟩,⟨⟨Z369,(R Z4988 u76 76),Z369,Z369⟩,⟨Z1429,(R (R (R Z5815 u38 38) u102 102) u126 126),Z1429,Z1429⟩,⟨(R u49 Z2598 49),(R (R Z7206 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3617⟩,⟨⟨Z586,(R (R Z5150 u78 78) u100 100),Z586,Z586⟩,⟨(R Z1896 u38 38),(R Z6398 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2875,(R (R Z7448 u44 44) u108 108),Z2875,Z2875⟩,Z3848⟩,⟨⟨Z922,Z5307,Z922,Z922⟩,⟨Z2135,(R (R Z6761 u82 82) u116 116),Z2135,Z2135⟩,⟨Z3101,(R (R Z7678 u44 44) u108 108),Z3101,Z3101⟩,(R (R (R Z4556 u38 38) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R Z5465 u100 100),Z973,Z973⟩,⟨(R Z2185 u108 108),Z6814,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3200 u30 30),(R (R Z7761 u44 44) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z194,(R Z4882 u126 126),Z194,Z194⟩,⟨Z1254,(R (R Z5707 u93 93) u126 126),Z1254,Z1254⟩,⟨(R Z2501 u108 108),(R Z7052 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3437⟩,⟨⟨Z406,(R (R (R Z5024 u38 38) u76 76) u102 102),Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5954,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2672,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2672,Z2672⟩,Z3684⟩,⟨⟨(R u15 Z728 15),(R Z5190 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2016,(R (R Z6582 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R Z7523 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4775 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z5492,Z989,Z989⟩,⟨Z2300,(R (R Z6864 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3259 127),(R (R Z7798 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4918 u76 76) u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5784 u100 100),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2529 113),Z7143,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3500⟩,⟨⟨(R u65 Z452 65),(R Z5052 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1763 u102 102),Z6066,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2775 u22 22),(R Z7293 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3756⟩,⟨⟨(R u79 Z754 79),Z5245,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2050,(R Z6706 u116 116),Z2050,Z2050⟩,⟨(R u90 Z3006 90),(R Z7551 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R (R (R Z4087 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4826 u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5615 u100 100),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2345,Z6893,Z2345,Z2345⟩,⟨(R u127 Z3296 127),(R (R (R Z7843 u44 44) u108 108) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4958 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1393,(R (R (R Z5801 u38 38) u102 102) u126 126),Z1393,Z1393⟩,⟨(R u49 Z2546 49),(R Z7170 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3560⟩,⟨⟨(R u15 Z529 15),(R Z5099 u78 78),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1824,(R (R Z6222 u82 82) u116 116),Z1824,Z1824⟩,⟨(R u127 Z2841 127),(R Z7398 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5280 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2108,Z6739,Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z7643,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4357⟩⟩,⟨⟨⟨Z148,(R (R Z4848 u93 93) u126 126),Z148,Z148⟩,⟨(R Z1176 u88 88),(R Z5649 u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R Z6977 u44 44) u108 108),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,Z3359⟩,⟨⟨Z377,(R (R (R (R Z4993 u38 38) u76 76) u93 93) u102 102),Z377,Z377⟩,⟨Z1465,Z5835,Z1465,Z1465⟩,⟨(R u113 Z2632 113),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5157 u38 38) u78 78) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1918 u102 102),(R Z6438 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2883,(R (R Z7469 u44 44) u108 108),Z2883,Z2883⟩,Z3861⟩,⟨⟨Z941,(R Z5311 u126 126),Z941,Z941⟩,⟨Z2145,(R (R Z6774 u44 44) u108 108),Z2145,Z2145⟩,⟨(R Z3120 u108 108),(R Z7685 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4606 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4748 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,(R (R Z5473 u38 38) u102 102),Z977,Z977⟩,⟨Z2189,(R (R Z6824 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u63 Z3238 63),(R Z7767 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4900 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1265 90),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2505 u108 108),(R Z7085 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3456⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5028 u38 38) u76 76) u102 102) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5982,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u15 Z737 15),(R Z5212 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2028,(R (R Z6610 u44 44) u108 108),Z2028,Z2028⟩,⟨(R u113 Z2955 113),(R (R Z7528 u88 88) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4002 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4783 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5503,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2326,(R (R Z6874 u44 44) u108 108),Z2326,Z2326⟩,⟨Z3264,(R (R Z7810 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4927 u76 76) u100 100),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1364 u31 31),(R (R Z5788 u100 100) u126 126),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2533 113),Z7151,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3517⟩,⟨⟨Z470,(R Z5058 u78 78),Z470,Z470⟩,⟨Z1773,(R Z6102 u82 82),Z1773,Z1773⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z7315 u44 44) u88 88) u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3761⟩,⟨⟨(R u15 Z760 15),(R Z5256 u93 93),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2066,(R Z6717 u88 88),Z2066,Z2066⟩,⟨Z3018,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3018,Z3018⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5620 u38 38) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2351,(R (R Z6903 u82 82) u88 88),Z2351,Z2351⟩,⟨Z3318,(R (R (R Z7847 u44 44) u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z344 79),(R Z4964 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1401 32),(R (R (R Z5806 u38 38) u102 102) u126 126),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2550 49),(R Z7176 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3589⟩,⟨⟨(R u79 Z555 79),(R Z5120 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1831,Z6310,Z1831,Z1831⟩,⟨(R u127 Z2850 127),(R Z7405 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3817⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5284 u38 38) u102 102) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2113,Z6746,Z2113,Z2113⟩,⟨Z3068,Z7650,Z3068,Z3068⟩,Z4362⟩⟩,⟨⟨⟨Z159,(R Z4866 u100 100),Z159,Z159⟩,⟨Z1181,(R (R Z5668 u93 93) u100 100),Z1181,Z1181⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6998 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3378⟩,⟨⟨Z383,(R (R Z4999 u76 76) u93 93),Z383,Z383⟩,⟨(R (R Z1471 u30 30) u31 31),Z5850,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2636 113),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5161 u38 38) u78 78) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1977,(R (R Z6474 u44 44) u108 108),Z1977,Z1977⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7482 u44 44) u108 108),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3868⟩,⟨⟨Z951,(R (R Z5434 u38 38) u102 102),Z951,Z951⟩,⟨Z2155,(R Z6793 u88 88),Z2155,Z2155⟩,⟨Z3124,(R Z7738 u116 116),Z3124,Z3124⟩,(R (R Z4615 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z965,(R Z5447 u93 93),Z965,Z965⟩,⟨Z2170,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2170,Z2170⟩,⟨(R u127 Z3162 127),(R (R Z7749 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z165,(R (R Z4872 u38 38) u102 102),Z165,Z165⟩,⟨(R u32 Z1199 32),(R (R (R (R Z5679 u38 38) u93 93) u102 102) u126 126),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2454,(R (R (R Z7028 u44 44) u108 108) u116 116),Z2454,Z2454⟩,Z3399⟩,⟨⟨Z397,(R (R Z5015 u76 76) u100 100),Z397,Z397⟩,⟨(R u32 (R (R Z1628 u30 30) u31 31) 32),(R Z5859 u126 126),(R u32 (R (R Z1628 u30 30) u31 31) 32),(R u32 (R (R Z1628 u30 30) u31 31) 32)⟩,⟨Z2664,(R Z7248 u82 82),Z2664,Z2664⟩,Z3661⟩,⟨⟨Z676,(R Z5170 u78 78),Z676,Z676⟩,⟨Z2002,Z6534,Z2002,Z2002⟩,⟨(R u49 Z2920 49),(R Z7499 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4759 u38 38) u78 78) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R (R Z5478 u38 38) u102 102),Z982,Z982⟩,⟨Z2230,(R (R Z6843 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u127 Z3249 127),Z7781,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4906 u76 76) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5762 u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2515 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3488⟩,⟨⟨(R u65 Z437 65),(R Z5038 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1736,(R Z6018 u116 116),Z1736,Z1736⟩,⟨(R u113 Z2733 113),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3716⟩,⟨⟨(R u79 Z745 79),(R Z5221 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2037,Z6666,Z2037,Z2037⟩,⟨Z2977,(R (R Z7536 u88 88) u116 116),Z2977,Z2977⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4805,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5508 u126 126),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2331,(R Z6881 u116 116),Z2331,Z2331⟩,⟨(R u63 Z3269 63),(R (R Z7825 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4934 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1376,(R (R Z5794 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u113 Z2538 113),Z7157,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3543⟩,⟨⟨(R u90 Z505 90),(R Z5071 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1813 u100 100),(R (R Z6178 u82 82) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2814 63),(R Z7340 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3767⟩,⟨⟨(R u15 Z765 15),(R Z5273 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2081 u100 100),(R Z6728 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3036 63),(R (R Z7565 u88 88) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4222⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4837 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,Z5630,Z1142,Z1142⟩,⟨Z2360,(R Z6929 u116 116),Z2360,Z2360⟩,Z3326⟩,⟨⟨Z360,(R Z4983 u76 76),Z360,Z360⟩,⟨Z1414,(R (R Z5812 u38 38) u102 102),Z1414,Z1414⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7202 u82 82) u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3614⟩,⟨⟨Z568,(R (R Z5136 u78 78) u93 93),Z568,Z568⟩,⟨Z1891,(R Z6366 u88 88),Z1891,Z1891⟩,⟨Z2863,(R (R Z7429 u44 44) u108 108),Z2863,Z2863⟩,Z3832⟩,⟨⟨(R Z888 u26 26),(R Z5297 u126 126),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2131,(R Z6754 u82 82),Z2131,Z2131⟩,⟨(R Z3095 u44 44),(R (R Z7668 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4738 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R Z5452 u93 93),Z970,Z970⟩,⟨Z2182,(R Z6805 u88 88),Z2182,Z2182⟩,⟨Z3188,(R (R Z7754 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4877,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1205 u22 22),(R Z5700 u93 93),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2479 u44 44),(R Z7043 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3432⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5021 u38 38) u76 76) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1659,(R Z5871 u126 126),Z1659,Z1659⟩,⟨Z2669,(R Z7255 u82 82),Z2669,Z2669⟩,Z3670⟩,⟨⟨(R Z694 u30 30),(R Z5181 u78 78),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2007,Z6562,Z2007,Z2007⟩,⟨(R u49 Z2932 49),(R (R Z7509 u88 88) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R Z5487 u126 126),Z986,Z986⟩,⟨(R Z2240 u108 108),(R Z6853 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z7789 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z247,(R (R Z4913 u76 76) u78 78),Z247,Z247⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5777 u100 100),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2526 113),(R Z7134 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3495⟩,⟨⟨(R u65 Z447 65),(R Z5044 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6034 u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z7287 u82 82) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩,⟨⟨(R u79 Z750 79),Z5240,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2047,(R (R Z6682 u44 44) u108 108),Z2047,Z2047⟩,⟨(R u90 Z2995 90),(R Z7545 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4063 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4810,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1052 86),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2342,Z6888,Z2342,Z2342⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7833 u44 44) u108 108),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4954 u76 76) u93 93),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1389,(R (R Z5798 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u49 Z2543 49),(R (R Z7165 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3550⟩,⟨⟨(R u15 Z518 15),(R Z5094 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1819,(R Z6202 u82 82),Z1819,Z1819⟩,⟨(R u127 Z2834 127),(R (R Z7378 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3793⟩,⟨⟨(R u79 Z793 79),(R (R Z5277 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2102,Z6735,Z2102,Z2102⟩,⟨(R u127 Z3050 127),(R Z7594 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4250 u126 126)⟩⟩,⟨⟨⟨Z139,(R Z4845 u93 93),Z139,Z139⟩,⟨(R Z1155 u31 31),Z5639,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2375,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2375,Z2375⟩,Z3341⟩,⟨⟨Z370,(R Z4989 u76 76),Z370,Z370⟩,⟨(R u90 Z1435 90),(R (R (R Z5816 u38 38) u102 102) u126 126),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2607 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3618⟩,⟨⟨(R Z587 u44 44),(R (R Z5153 u78 78) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1897,Z6410,Z1897,Z1897⟩,⟨Z2878,(R Z7450 u116 116),Z2878,Z2878⟩,Z3854⟩,⟨⟨Z937,Z5308,Z937,Z937⟩,⟨Z2136,(R Z6762 u82 82),Z2136,Z2136⟩,⟨Z3110,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3110,Z3110⟩,(R Z4584 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4743 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,(R Z5469 u100 100),Z974,Z974⟩,⟨(R Z2186 u108 108),Z6817,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3201 u30 30),(R (R Z7762 u44 44) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u1 Z200 1),Z4886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1259 u26 26),(R (R (R Z5753 u38 38) u100 100) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2502 u108 108),(R Z7068 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3451⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5962 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2673,(R (R Z7262 u82 82) u116 116),Z2673,Z2673⟩,Z3686⟩,⟨⟨(R u15 Z731 15),(R (R Z5192 u78 78) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2024,(R Z6590 u116 116),Z2024,Z2024⟩,⟨(R u113 Z2947 113),(R Z7524 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,(R Z5493 u126 126),Z990,Z990⟩,⟨Z2317,(R Z6866 u116 116),Z2317,Z2317⟩,⟨(R u127 Z3260 127),Z7799,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4922 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1341,(R (R Z5785 u100 100) u126 126),Z1341,Z1341⟩,⟨(R u113 Z2530 113),Z7144,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3501⟩,⟨⟨Z455,(R (R Z5053 u76 76) u126 126),Z455,Z455⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),Z7297,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3758⟩,⟨⟨(R u79 Z757 79),(R Z5246 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2053 u38 38),Z6713,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u90 Z3007 90),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R Z4095 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4828 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z5616 u100 100) u126 126),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2347,(R (R Z6896 u44 44) u108 108),Z2347,Z2347⟩,⟨(R u127 Z3298 127),(R (R Z7844 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4960 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R (R Z5803 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u49 Z2547 49),(R Z7171 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3572⟩,⟨⟨(R u15 Z531 15),(R Z5100 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1825,(R Z6226 u82 82),Z1825,Z1825⟩,⟨(R u127 Z2846 127),(R Z7401 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5281 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2109,(R (R Z6743 u44 44) u108 108),Z2109,Z2109⟩,⟨(R u127 Z3061 127),Z7645,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4359⟩⟩,⟨⟨⟨Z150,(R (R (R Z4859 u38 38) u100 100) u102 102),Z150,Z150⟩,⟨(R Z1177 u88 88),Z5650,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6979 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3372⟩,⟨⟨Z378,(R (R Z4994 u76 76) u93 93),Z378,Z378⟩,⟨(R (R Z1468 u30 30) u31 31),(R Z5837 u126 126),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R u113 Z2633 113),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3633⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5158 u38 38) u78 78) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1919 u102 102),Z6442,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2884,Z7470,Z2884,Z2884⟩,Z3863⟩,⟨⟨Z948,(R Z5312 u126 126),Z948,Z948⟩,⟨Z2146,(R Z6776 u116 116),Z2146,Z2146⟩,⟨(R (R Z3121 u108 108) u116 116),Z7733,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R (R Z4608 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4749 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,(R (R Z5474 u38 38) u102 102),Z978,Z978⟩,⟨(R Z2211 u44 44),(R Z6826 u116 116),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3241 63),Z7768,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4901,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1277,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1277,Z1277⟩,⟨(R u49 Z2509 49),(R Z7087 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3458⟩,⟨⟨(R u1 Z420 1),(R Z5032 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7274 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5213 u38 38) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2029,Z6622,Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z7529 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4004 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5504,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2327,(R (R (R Z6875 u44 44) u108 108) u116 116),Z2327,Z2327⟩,⟨(R u63 Z3265 63),(R (R Z7811 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1366 u31 31),(R (R Z5789 u38 38) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2534 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3519⟩,⟨⟨Z472,(R (R Z5063 u78 78) u100 100),Z472,Z472⟩,⟨Z1774,(R (R Z6150 u44 44) u108 108),Z1774,Z1774⟩,⟨(R u86 Z2783 86),(R (R Z7317 u88 88) u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3762⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5257 u93 93) u126 126),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2076,Z6719,Z2076,Z2076⟩,⟨(R u63 Z3024 63),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4214 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4832,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R (R Z5621 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2352,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2352,Z2352⟩,⟨Z3320,(R (R Z7848 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4965 u76 76) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,(R (R Z5807 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u49 Z2551 49),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3591⟩,⟨⟨(R u79 Z556 79),(R Z5123 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1834,(R (R Z6330 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u127 Z2852 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5289,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2115,Z6747,Z2115,Z2115⟩,⟨Z3071,Z7653,Z3071,Z3071⟩,Z4363⟩⟩,⟨⟨⟨Z160,(R (R Z4868 u38 38) u102 102),Z160,Z160⟩,⟨(R u32 Z1187 32),(R (R (R Z5674 u38 38) u93 93) u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7000,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3380⟩,⟨⟨Z386,(R (R Z5000 u76 76) u93 93),Z386,Z386⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5851 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2645 u116 116),(R Z7228 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3642⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5162 u38 38) u78 78) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1978,(R (R Z6475 u44 44) u108 108),Z1978,Z1978⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7491 u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3873⟩,⟨⟨Z952,Z5439,Z952,Z952⟩,⟨Z2156,(R Z6794 u88 88),Z2156,Z2156⟩,⟨(R u63 Z3125 63),Z7740,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R (R Z4619 u38 38) u102 102) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4733 u76 76) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,(R Z5448 u93 93),Z966,Z966⟩,⟨Z2171,(R Z6802 u88 88),Z2171,Z2171⟩,⟨(R u127 Z3164 127),(R Z7751 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z173,(R (R Z4873 u38 38) u102 102),Z173,Z173⟩,⟨(R u32 Z1200 32),(R Z5689 u93 93),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2476 u44 44),(R (R Z7030 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3412⟩,⟨⟨(R Z400 u88 88),(R (R Z5017 u76 76) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5864,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨Z2665,(R Z7250 u82 82),Z2665,Z2665⟩,Z3663⟩,⟨⟨Z682,(R Z5174 u78 78),Z682,Z682⟩,⟨Z2003,Z6538,Z2003,Z2003⟩,⟨(R u49 Z2921 49),(R Z7502 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4764 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,(R (R Z5479 u38 38) u102 102),Z983,Z983⟩,⟨(R Z2236 u108 108),(R Z6845 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3250 127),(R (R Z7782 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4909 u76 76) u78 78) u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5766 u100 100),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2518 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3489⟩,⟨⟨(R u65 Z440 65),(R Z5039 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1737 u38 38),Z6022,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2738 113),(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3719⟩,⟨⟨(R u79 Z747 79),(R Z5235 u93 93),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2038,(R (R Z6674 u44 44) u108 108),Z2038,Z2038⟩,⟨(R Z2989 u26 26),(R Z7538 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4806,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R (R Z5589 u38 38) u93 93) u102 102),Z1023,Z1023⟩,⟨Z2339,(R Z6882 u116 116),Z2339,Z2339⟩,⟨(R u63 Z3270 63),(R (R Z7826 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4935 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,(R (R (R Z5795 u38 38) u102 102) u126 126),Z1381,Z1381⟩,⟨(R u113 Z2540 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3545⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5072 u78 78) u126 126),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1814 u100 100),(R Z6182 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2815 63),(R (R Z7357 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3771⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5274 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6730,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u63 Z3037 63),(R Z7566 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4840 u38 38) u93 93) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1151 u31 31),Z5634,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2361,Z6936,Z2361,Z2361⟩,Z3327⟩,⟨⟨Z365,(R Z4984 u76 76),Z365,Z365⟩,⟨(R u90 Z1422 90),(R (R (R Z5813 u38 38) u102 102) u126 126),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2594,(R (R Z7203 u82 82) u88 88),Z2594,Z2594⟩,Z3615⟩,⟨⟨Z576,(R (R (R (R Z5148 u38 38) u78 78) u100 100) u102 102),Z576,Z576⟩,⟨(R Z1893 u38 38),(R (R (R Z6382 u44 44) u88 88) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2871,Z7444,Z2871,Z2871⟩,Z3842⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5299,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2133,(R Z6757 u82 82),Z2133,Z2133⟩,⟨(R Z3096 u44 44),(R Z7670 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R (R Z4554 u38 38) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4739 u76 76) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R (R Z5453 u93 93) u126 126),Z971,Z971⟩,⟨(R Z2183 u108 108),Z6812,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3194,(R (R Z7759 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4879,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1235,(R Z5702 u93 93),Z1235,Z1235⟩,⟨Z2494,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2494,Z2494⟩,Z3433⟩,⟨⟨(R Z404 u88 88),(R (R (R Z5022 u38 38) u76 76) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5872 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2670,(R Z7256 u82 82),Z2670,Z2670⟩,Z3680⟩,⟨⟨(R Z695 u30 30),(R Z5187 u78 78),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2009,Z6566,Z2009,Z2009⟩,⟨(R u113 Z2940 113),(R Z7510 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4772 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z987,Z5490,Z987,Z987⟩,⟨Z2241,(R (R Z6858 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u127 Z3256 127),(R (R Z7790 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z249,(R (R Z4914 u76 76) u78 78),Z249,Z249⟩,⟨(R u90 Z1330 90),(R Z5779 u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2527 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3496⟩,⟨⟨(R u65 Z449 65),(R Z5048 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6042,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2750,(R (R Z7290 u82 82) u116 116),Z2750,Z2750⟩,Z3735⟩,⟨⟨(R u79 Z751 79),Z5243,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2048,(R (R Z6686 u44 44) u108 108),Z2048,Z2048⟩,⟨(R u90 Z3001 90),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R (R (R Z4085 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z88,Z4811,Z88,Z88⟩,⟨(R u86 Z1053 86),(R Z5613 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2343,Z6891,Z2343,Z2343⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4956 u76 76) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1390,(R (R Z5799 u38 38) u102 102),Z1390,Z1390⟩,⟨(R u49 Z2544 49),(R (R Z7166 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩,⟨⟨(R u15 Z519 15),(R Z5095 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1821,(R Z6210 u82 82),Z1821,Z1821⟩,⟨(R u127 Z2837 127),(R (R Z7388 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3794⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R Z5278 u38 38) u102 102),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2104,Z6736,Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R (R (R Z7624 u44 44) u108 108) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4334 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4846 u93 93),Z141,Z141⟩,⟨Z1168,Z5640,Z1168,Z1168⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R Z6956 u88 88) u116 116),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,Z3352⟩,⟨⟨Z372,(R (R Z4990 u76 76) u126 126),Z372,Z372⟩,⟨(R (R Z1445 u76 76) u96 96),Z5833,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2609 49),(R (R Z7208 u82 82) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3619⟩,⟨⟨(R Z588 u44 44),(R (R Z5154 u78 78) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1911,Z6414,Z1911,Z1911⟩,⟨Z2880,Z7452,Z2880,Z2880⟩,Z3858⟩,⟨⟨Z939,(R Z5309 u126 126),Z939,Z939⟩,⟨Z2142,(R Z6763 u82 82),Z2142,Z2142⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7680 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R (R Z4594 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4745 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z975,(R Z5470 u100 100),Z975,Z975⟩,⟨Z2187,Z6819,Z2187,Z2187⟩,⟨(R u63 Z3233 63),(R Z7763 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4891,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1260 u26 26),(R (R (R Z5754 u38 38) u100 100) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2503 u108 108),Z7072,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3452⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5970,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z7263 u82 82),Z2700,Z2700⟩,Z3688⟩,⟨⟨(R u15 Z732 15),Z5209,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2025,Z6594,Z2025,Z2025⟩,⟨(R u113 Z2952 113),(R Z7525 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4781,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z995,Z5496,Z995,Z995⟩,⟨Z2318,(R (R Z6869 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3261 127),(R (R Z7808 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4924 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1343,(R Z5786 u100 100),Z1343,Z1343⟩,⟨(R u113 Z2531 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3505⟩,⟨⟨Z459,(R Z5054 u76 76),Z459,Z459⟩,⟨Z1770,(R (R Z6082 u44 44) u108 108),Z1770,Z1770⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7308 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3759⟩,⟨⟨Z758,(R (R (R Z5249 u38 38) u93 93) u102 102),Z758,Z758⟩,⟨Z2064,(R Z6714 u82 82),Z2064,Z2064⟩,⟨(R u90 Z3011 90),(R (R Z7554 u88 88) u116 116),(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R (R (R Z4154 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4829 u38 38) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1112 86),(R (R Z5618 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2348,Z6899,Z2348,Z2348⟩,⟨(R (R Z3316 u96 96) u126 126),(R (R Z7845 u44 44) u108 108),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4962 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1399 32),(R (R Z5804 u38 38) u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2548 49),Z7172,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3575⟩,⟨⟨(R u79 Z550 79),(R (R Z5117 u78 78) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1828,(R Z6230 u82 82),Z1828,Z1828⟩,⟨(R u127 Z2847 127),(R Z7402 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5282 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2110,Z6744,Z2110,Z2110⟩,⟨(R u127 Z3062 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4360⟩⟩,⟨⟨⟨Z156,(R Z4864 u100 100),Z156,Z156⟩,⟨(R Z1179 u88 88),(R Z5651 u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6993,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3375⟩,⟨⟨Z379,(R (R Z4995 u76 76) u93 93),Z379,Z379⟩,⟨(R (R Z1469 u30 30) u31 31),Z5847,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u113 Z2634 113),(R (R Z7213 u82 82) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩,⟨⟨Z618,(R (R (R Z5159 u38 38) u78 78) u102 102),Z618,Z618⟩,⟨(R Z1920 u102 102),Z6454,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2888,(R (R Z7479 u44 44) u108 108),Z2888,Z2888⟩,Z3864⟩,⟨⟨Z949,(R Z5431 u93 93),Z949,Z949⟩,⟨Z2153,(R (R Z6788 u44 44) u108 108),Z2153,Z2153⟩,⟨(R (R Z3122 u108 108) u116 116),Z7734,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R (R Z4610 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4750 u76 76) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,(R (R Z5475 u38 38) u102 102),Z979,Z979⟩,⟨(R Z2212 u44 44),Z6827,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3242 63),(R (R Z7771 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4902 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1287 u93 93),(R (R (R Z5758 u38 38) u100 100) u102 102),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u49 Z2510 49),(R Z7088 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3460⟩,⟨⟨(R u1 Z424 1),(R Z5033 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R (R Z7275 u82 82) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3704⟩,⟨⟨(R u79 Z742 79),Z5218,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2030,(R Z6642 u116 116),Z2030,Z2030⟩,⟨(R u113 Z2958 113),(R Z7530 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4801 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5505 u126 126),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2328,(R (R Z6876 u44 44) u108 108),Z2328,Z2328⟩,⟨(R u63 Z3266 63),(R Z7812 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4929 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1369,(R (R Z5791 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u113 Z2535 113),Z7154,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3524⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5064 u38 38) u78 78) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1788,(R Z6158 u116 116),Z1788,Z1788⟩,⟨(R u86 Z2792 86),(R Z7318 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3763⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6723,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z3025 63),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4217 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4834,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1130,(R (R Z5622 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2354,(R Z6913 u82 82),Z2354,Z2354⟩,⟨Z3322,(R Z7849 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z353,(R (R Z4979 u76 76) u93 93),Z353,Z353⟩,⟨(R u32 Z1411 32),(R (R Z5808 u38 38) u102 102),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2572 113),(R (R Z7185 u82 82) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3595⟩,⟨⟨(R u79 Z557 79),(R Z5124 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1837,(R Z6350 u88 88),Z1837,Z1837⟩,⟨Z2855,(R (R Z7408 u88 88) u116 116),Z2855,Z2855⟩,Z3826⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5294,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2116,(R Z6748 u82 82),Z2116,Z2116⟩,⟨Z3073,(R (R Z7655 u44 44) u108 108),Z3073,Z3073⟩,Z4364⟩⟩,⟨⟨⟨Z161,(R (R Z4869 u38 38) u102 102),Z161,Z161⟩,⟨(R u32 Z1190 32),(R (R (R Z5676 u38 38) u93 93) u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7004 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3392⟩,⟨⟨Z390,(R (R (R Z5001 u76 76) u93 93) u126 126),Z390,Z390⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5852 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2653,(R Z7229 u82 82),Z2653,Z2653⟩,Z3644⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5163 u38 38) u78 78) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1981,(R (R Z6476 u44 44) u108 108),Z1981,Z1981⟩,⟨(R Z2909 u88 88),(R Z7495 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3874⟩,⟨⟨Z960,Z5440,Z960,Z960⟩,⟨(R Z2157 u44 44),(R Z6796 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3127 63),Z7741,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25845 ok25845)
