import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s23572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 7822257252446690033710) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 8117504218126684389388) (lf 1728595) (lf 1728595)) (lf 68727597867109)) (node (node (lf 10403029131) (lf 79169669464080) (lf 10403029131) (lf 10403029131)) (node (lf 130853629149326) (lf 1117005965339246664) (lf 130853629149326) (lf 130853629149326)) (node (lf 5704851481) (lf 9003056024455457079316) (lf 5704851481) (lf 5704851481)) (lf 16980599019)) (node (node (lf 10134659219) (lf 4832264216) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289750364184) (lf 1004423675799896124) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7315726437) (lf 1044936275599491120) (lf 7315726437) (lf 7315726437)) (lf 2105593)) (node (node (lf 33537319477261) (lf 9150404801462079504412) (lf 33537319477261) (lf 33537319477261)) (node (lf 57729259986953) (lf 8560090965708674318344) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 8560280145480326545468) (lf 1941613) (lf 1941613)) (lf 3359031))) (node (node (node (lf 1089541) (lf 116553869975576) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 9150666020136072118318) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929206034056095482002) (lf 7453250299084138692628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1135043461982863588)) (node (node (lf 10537246859) (lf 927820693310603280) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 9298276023513268551766) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 6936777503711955402790) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852675792889672658419804)) (node (node (lf 29139004465157) (lf 954865381221548056) (lf 29139004465157) (lf 29139004465157)) (node (lf 138001260109995) (lf 6124949611188743929864) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040927463) (lf 1062963868517138480) (lf 16040927463) (lf 16040927463)) (lf 3326217)) (node (node (lf 121506840682637) (lf 9150548916650155622428) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053962173196812426) (lf 8560181037701221892104) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 9003074068540780544074) (lf 7449731119) (lf 7449731119)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 837748699420622864) (lf 2617368583) (lf 2617368583)) (node (lf 15637749897) (lf 117653516124212) (lf 15637749897) (lf 15637749897)) (node (lf 134705007206611) (lf 6936804515414115024916) (lf 134705007206611) (lf 134705007206611)) (lf 16577880247)) (node (node (lf 13892706443) (lf 756690501989793816) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299797) (lf 1004418175020449804) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718556701) (lf 8560226090190170095654) (lf 68725718556701) (lf 68725718556701)) (lf 9445872513900345131228)) (node (node (lf 3691192343) (lf 963886874261880856) (lf 3691192343) (lf 3691192343)) (node (lf 2072765) (lf 8559955857719852957704) (lf 2072765) (lf 2072765)) (node (lf 108807751488355205487820872) (lf 8707755013380910923826) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375389)) (node (node (lf 1319067) (lf 7822239234749645635624) (lf 1319067) (lf 1319067)) (node (lf 114912858300615) (lf 6936642381429482881036) (lf 114912858300615) (lf 114912858300615)) (lf 62129454063665) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 7895909104260166680592) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400973) (lf 1116992771199664182) (lf 1400973) (lf 1400973)) (node (lf 1108007568553853078) (lf 9002857866071852417044) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905641238713)) (node (node (lf 79724190736521) (lf 954855485616750616) (lf 79724190736521) (lf 79724190736521)) (node (lf 828762948696850582) (lf 1062972118746890278) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 827427) (lf 7748542331546732412970) (lf 827427) (lf 827427)) (lf 2056431)) (node (node (lf 1269787) (lf 7822176177757792567324) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465768) (lf 8117477220718175928376) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3195179)) (node (node (lf 270361) (lf 9298140890235679752232) (lf 270361) (lf 270361)) (node (lf 663625) (lf 1044912086343614476) (lf 663625) (lf 663625)) (lf 1153054011597586640) (lf 3178861)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 127005875314855) (lf 954858784151896110) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410953392339) (lf 8707854071681992327180) (lf 120410953392339) (lf 120410953392339)) (lf 68727329169461)) (node (node (lf 13624369291) (lf 1134986279256490000) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 1117009263874179144) (lf 62125695688721) (lf 62125695688721)) (node (lf 991257) (lf 8560054953404329705510) (lf 991257) (lf 991257)) (lf 16846315707)) (node (node (lf 12013723795) (lf 119852807651352) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297257) (lf 1062972120894373958) (lf 136901614297257) (lf 136901614297257)) (node (lf 893029) (lf 1044938474622779440) (lf 893029) (lf 893029)) (lf 3195139)) (node (node (lf 51131384569869) (lf 927827290380369948) (lf 51131384569869) (lf 51131384569869)) (node (lf 860233) (lf 7305739390291907379208) (lf 860233) (lf 860233)) (node (lf 139104396091627) (lf 9003056046445689634876) (lf 139104396091627) (lf 139104396091627)) (lf 3178809))) (node (node (node (lf 1409392645) (lf 1116999920441557020) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 927841584031383604) (lf 31339370061833) (lf 31339370061833)) (node (lf 5704933397) (lf 846758097833033748) (lf 5704933397) (lf 5704933397)) (lf 1135043461982748884)) (node (node (lf 10537246853) (lf 1116971880478736400) (lf 10537246853) (lf 10537246853)) (node (lf 133053390700723) (lf 1004393985495842824) (lf 133053390700723) (lf 133053390700723)) (node (lf 1810525) (lf 8560118003799113007142) (lf 1810525) (lf 1810525)) (lf 139105067245805)) (node (node (lf 83418980840614172431630340) (lf 1116994970222805016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126003273486385306) (lf 7453115184498247565320) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16040911047) (lf 1044956066809086000) (lf 16040911047) (lf 16040911047)) (lf 3293453)) (node (node (lf 121508719730837) (lf 9298239962830412316700) (lf 121508719730837) (lf 121508719730837)) (node (lf 893003) (lf 8707773004689676255240) (lf 893003) (lf 893003)) (node (lf 16175194287) (lf 8707908152260916215888) (lf 16175194287) (lf 16175194287)) (lf 3293509))) (node (node (node (lf 10134560903) (lf 963849490866044944) (lf 10134560903) (lf 10134560903)) (node (lf 32438747488267) (lf 963886874261880884) (lf 32438747488267) (lf 32438747488267)) (node (lf 134155184283858) (lf 7748461254658811691028) (lf 134155184283858) (lf 134155184283858)) (lf 2039929)) (node (node (lf 7600842263877932630150) (lf 927827290380009496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 1099000914021089292) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510666338460) (lf 9003056034351061729318) (lf 121510666338460) (lf 121510666338460)) (lf 9335178535360133824700)) (node (node (lf 5838921751) (lf 1135023662652096536) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 747672308155727880) (lf 516143) (lf 516143)) (node (lf 108807751488355205353373736) (lf 8117504239017405317170) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522845)) (node (node (lf 1269911) (lf 8855274917277769089064) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 8707529812508821061644) (lf 131405532717255) (lf 131405532717255)) (lf 111225898279994892218925104) (lf 3473761))) (node (node (node (lf 79791760605869319544422404) (lf 756683905725431824) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1548429) (lf 9298239977124063477814) (lf 1548429) (lf 1548429)) (node (lf 8120885333) (lf 8560199058696801173524) (lf 8120885333) (lf 8120885333)) (lf 1153058410315284664)) (node (node (lf 114908697043081) (lf 1134999473395925016) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107986125593821334) (lf 1062972119015325738) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 13060808272824844976162) (lf 9002920928561263624234) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 1958111)) (node (node (lf 10537361555) (lf 783712101901647900) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151111) (lf 828737101985349640) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 8560226100085774745656) (lf 7315742763) (lf 7315742763)) (lf 3326251)) (node (node (lf 1319057) (lf 837765192095268910) (lf 1319057) (lf 1319057)) (node (lf 663569) (lf 7453313345080875483148) (lf 663569) (lf 663569)) (lf 7718199347) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 819750800968704134) (lf 1135002771931070510) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120410819158163) (lf 6567788569145960087572) (lf 120410819158163) (lf 120410819158163)) (lf 112434676557187076642734132)) (node (node (lf 15944059559947) (lf 8855256889685120040976) (lf 15944059559947) (lf 15944059559947)) (node (lf 1369155862660448272) (lf 1135039055815114824) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12765696388745191309338) (lf 909818389160394790) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 9298289549712696230074)) (node (node (lf 14161436819) (lf 837769590141796376) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 1044957722653294666) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908965) (lf 1044943972181000240) (lf 1908965) (lf 1908965)) (lf 3293443)) (node (node (lf 85837127663781805736280076) (lf 1116978477548503068) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047028745) (lf 8707691939896383438856) (lf 7047028745) (lf 7047028745)) (node (lf 16175177957) (lf 8117504252211544850506) (lf 16175177957) (lf 16175177957)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 136352529055816) (lf 10000343173) (lf 10000343173)) (node (lf 12416524455) (lf 1135007169977434164) (lf 12416524455) (lf 12416524455)) (node (lf 64327135158293) (lf 1062930883168043028) (lf 64327135158293) (lf 64327135158293)) (lf 7986896951)) (node (node (lf 3154255887) (lf 9150539902853831098384) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 1004393985764278284) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241869853) (lf 7674692302657953431590) (lf 6241869853) (lf 6241869853)) (lf 141304224719085)) (node (node (lf 85771907383428) (lf 119852807815192) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860061) (lf 6124985639985762959368) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 1099005860212703280) (lf 15503777959) (lf 15503777959)) (lf 3522833)) (node (node (lf 8117414157133615939732) (lf 9150368779262130241576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 893009) (lf 9002947931467330224136) (lf 893009) (lf 893009)) (node (lf 16040911023) (lf 9003074078436385194076) (lf 16040911023) (lf 16040911023)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 1134986279256260624) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 1135024762163740724) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134155184283796) (lf 9002839851673342902292) (lf 134155184283796) (lf 134155184283796)) (lf 70926621024313)) (node (node (lf 26939175837705) (lf 1080949679992307736) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 1004423673115541524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 1044928579018031146) (lf 1827035) (lf 1827035)) (lf 1007735)) (node (node (lf 14429642887) (lf 1117012562409111576) (lf 14429642887) (lf 14429642887)) (node (lf 17181409464) (lf 7674593206973476683784) (lf 17181409464) (lf 17181409464)) (node (lf 136905372803301) (lf 9003001997752602951730) (lf 136905372803301) (lf 136905372803301)) (lf 3490079)) (node (node (lf 1826967) (lf 1080956277062434856) (lf 1826967) (lf 1826967)) (node (lf 8781650092566125265038) (lf 8560036924712169029644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419347177) (lf 3162467))) (node (node (node (lf 92918464454789) (lf 9150341744470226436112) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 1116994970222919738) (lf 1433647) (lf 1433647)) (node (lf 712729) (lf 8707800032884510294036) (lf 712729) (lf 712729)) (lf 2056315)) (node (node (lf 936836693155233932) (lf 95662343831576) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279136309) (lf 122610311200816) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 936846584397054000) (lf 1876163) (lf 1876163)) (lf 1056893)) (node (node (lf 12550627475) (lf 819740897712701468) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575395639430) (lf 936823494652854280) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 7674755365147364638780) (lf 15906726091) (lf 15906726091)) (lf 3178801)) (node (node (lf 1384581) (lf 981880382318608430) (lf 1384581) (lf 1384581)) (node (lf 7583965201) (lf 7453331359479384997900) (lf 7583965201) (lf 7583965201)) (lf 16443662515) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 9298113871936450363438) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8929206034056162730178) (lf 8707610881700160389140) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 139104933028069)) (node (node (lf 1946296333) (lf 7822257235954015617040) (lf 1946296333) (lf 1946296333)) (node (lf 63225878470707) (lf 9150548947436481200212) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139083) (lf 1044926379994775590) (lf 138003542139083) (lf 138003542139083)) (lf 68727329366109)) (node (node (lf 15944596496389) (lf 1080963973643681816) (lf 15944596496389) (lf 15944596496389)) (node (lf 94905178124558541550600218) (lf 1062972122370768988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 1062960569982206000) (lf 1892455) (lf 1892455)) (lf 3211529)) (node (node (lf 121506572230797) (lf 8043735265026314502172) (lf 121506572230797) (lf 121506572230797)) (node (lf 129206509461643) (lf 8560136001704948105224) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 8560280153176907939914) (lf 1957999) (lf 1957999)) (lf 3522875))) (node (node (node (lf 1220741) (lf 756683904919994384) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 1080966172666970164) (lf 128105521160359) (lf 128105521160359)) (node (lf 7852433429) (lf 7748434233061047418900) (lf 7852433429) (lf 7852433429)) (lf 16712130791)) (node (node (lf 9731956871) (lf 9298140877041540218896) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412501) (lf 1004403881369075724) (lf 64324987412501) (lf 64324987412501)) (node (lf 1024093) (lf 7674755353052736733222) (lf 1024093) (lf 1024093)) (lf 139104664527069)) (node (node (lf 954848892909928580) (lf 954876376337989656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091067) (lf 6936642379230459625480) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642313) (lf 7674692309255023198258) (lf 66528037642313) (lf 66528037642313)) (lf 3277077)) (node (node (lf 221207) (lf 954855485616848936) (lf 221207) (lf 221207)) (node (lf 892941) (lf 8707908112678497615880) (lf 892941) (lf 892941)) (lf 62129856946281) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 6715317483540607893520) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550758539) (lf 7822257256844736544822) (lf 12550758539) (lf 12550758539)) (node (lf 118211661586583) (lf 7748479269057321205780) (lf 118211661586583) (lf 118211661586583)) (lf 136905775554745)) (node (node (lf 82209907429028706310520840) (lf 92362466721816) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 135802102669491) (lf 1004406082137194534) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337443753263136) (lf 9002812842170206535722) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 2105591)) (node (node (lf 1677893641) (lf 1135043453861691416) (lf 1677893641) (lf 1677893641)) (node (lf 1630403) (lf 8707610875103090622472) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 8117414170323392626744) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227943)) (node (node (lf 2214830105) (lf 8855392010868080934952) (lf 2214830105) (lf 2214830105)) (node (lf 7583965263) (lf 846753699786522636) (lf 7583965263) (lf 7583965263)) (lf 1153054011731837160) (lf 3178857))) (node (node (node (lf 92368641532038) (lf 8855220860888101011472) (lf 92368641532038) (lf 92368641532038)) (node (lf 91277957943849737030778894) (lf 9150548933142830039098) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 696393) (lf 8560280123490093989908) (lf 696393) (lf 696393)) (lf 8389615675)) (node (node (lf 1543675923) (lf 1116988373152940056) (lf 1543675923) (lf 1543675923)) (node (lf 31339638497305) (lf 1062972119552196658) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990891) (lf 1098976173398310960) (lf 1990891) (lf 1990891)) (lf 17249050873)) (node (node (lf 14698373275) (lf 1080949679992504348) (lf 14698373275) (lf 14698373275)) (node (lf 7047028807) (lf 1062924286098276360) (lf 7047028807) (lf 7047028807)) (node (lf 16846250187) (lf 8117504244514963456060) (lf 16846250187) (lf 16846250187)) (lf 3162419)) (node (node (lf 30239724216359) (lf 8043600166933097791534) (lf 30239724216359) (lf 30239724216359)) (node (lf 131955422773392) (lf 8117477196528920117260) (lf 131955422773392) (lf 131955422773392)) (lf 16846315699) (lf 3309941))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 96218610196615) (lf 8043618181331607306286) (lf 96218610196615) (lf 96218610196615)) (node (lf 63227757764691) (lf 8560226075896518934540) (lf 63227757764691) (lf 63227757764691)) (lf 68727597867093)) (node (node (lf 13624254603) (lf 954842291477315600) (lf 13624254603) (lf 13624254603)) (node (lf 130853629116558) (lf 963886874261880904) (lf 130853629116558) (lf 130853629116558)) (node (lf 8120868889) (lf 9003074038853966594068) (lf 8120868889) (lf 8120868889)) (lf 16980599003)) (node (node (lf 10403094675) (lf 113254932578328) (lf 10403094675) (lf 10403094675)) (node (lf 94300641405253634983526424) (lf 1062972120223285308) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 7852597349) (lf 1062950674377408560) (lf 7852597349) (lf 7852597349)) (lf 2105585)) (node (node (lf 33537050976269) (lf 837755297430192156) (lf 33537050976269) (lf 33537050976269)) (node (lf 663625) (lf 8707664918298619166728) (lf 663625) (lf 663625)) (node (lf 68727060930661) (lf 8707854098070271393852) (lf 68727060930661) (lf 68727060930661)) (lf 3408183))) (node (node (node (lf 872488965) (lf 116561319460888) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 9298276001523035996206) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 8707628896098669903892) (lf 1744981) (lf 1744981)) (lf 1135043461982863572)) (node (node (lf 86321394720901) (lf 954842291477479440) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 9298239996915272777818) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675162) (lf 8560090982201348735014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658288700)) (node (node (lf 46732801187861) (lf 963872580610506776) (lf 46732801187861) (lf 46732801187861)) (node (lf 846779546229620890) (lf 630578717843881992) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16577798375) (lf 1098992666072973360) (lf 16577798375) (lf 16577798375)) (lf 3178765)) (node (node (lf 121508719763613) (lf 9150566931048665137180) (lf 121508719763613) (lf 121508719763613)) (node (lf 8634058124478159274122) (lf 8707754990291166740488) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 8117513262709334491216) (lf 16175194347) (lf 16175194347)) (lf 3195205))) (node (node (node (lf 2617434119) (lf 79169669234704) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160329) (lf 131948912115764) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330785941) (lf 7305739396888977145876) (lf 121510330785941) (lf 121510330785941)) (lf 16577781975)) (node (node (lf 11745222791) (lf 783712100156669976) (lf 11745222791) (lf 11745222791)) (node (lf 11363716799950966136882) (lf 1004423672578670604) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389369885) (lf 8707800042780114944038) (lf 8389369885) (lf 8389369885)) (lf 9445872513900345131196)) (node (node (lf 3691175955) (lf 981901273039798296) (lf 3691175955) (lf 3691175955)) (node (lf 16980091037) (lf 8707529810309797806088) (lf 16980091037) (lf 16980091037)) (node (lf 108807456308923179341512744) (lf 9002902918560800620594) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391773)) (node (node (lf 1319063) (lf 9150404808059149271080) (lf 1319063) (lf 1319063)) (node (lf 131405666967755) (lf 7453151215494289850380) (lf 131405666967755) (lf 131405666967755)) (lf 111225344864161882050265136) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 8043483056850111528976) (lf 40134926082057) (lf 40134926082057)) (node (lf 1941675) (lf 1135007169977581622) (lf 1941675) (lf 1941675)) (node (lf 9076798001593970114710) (lf 8707754996888236507156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956185273)) (node (node (lf 114908697059469) (lf 963862685005709336) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107986675685277862) (lf 1099000915765919782) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 876647) (lf 8117477213021594533930) (lf 876647) (lf 876647)) (lf 2056415)) (node (node (lf 3959660571) (lf 8855193845887406506012) (lf 3959660571) (lf 3959660571)) (node (lf 12027736546106405347334) (lf 8560054936911655288840) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1117024664621449384) (lf 8560199078488010473528) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3244331)) (node (node (lf 270353) (lf 9150666016837537234984) (lf 270353) (lf 270353)) (node (lf 7583965257) (lf 1062926485121531916) (lf 7583965257) (lf 7583965257)) (lf 1990771) (lf 3195245)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 963865983540854830) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092925651) (lf 8707908114877520871436) (lf 133605092925651) (lf 133605092925651)) (lf 112434676557187077582389332)) (node (node (lf 13624500363) (lf 819734301850910736) (lf 13624500363) (lf 13624500363)) (node (lf 62125695639569) (lf 1135023662652096584) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120770585) (lf 801731996492890150) (lf 8120770585) (lf 8120770585)) (lf 16846250203)) (node (node (lf 14161207443) (lf 131948911951896) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 1099000917913403462) (lf 16711622825) (lf 16711622825)) (node (lf 958565) (lf 1062952873400696880) (lf 958565) (lf 958565)) (lf 3219847)) (node (node (lf 85835946946058649289785356) (lf 954848888547246108) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 598025) (lf 7453313342881852227592) (lf 598025) (lf 598025)) (node (lf 16175177963) (lf 9003074060844199149628) (lf 16175177963) (lf 16175177963)) (lf 3309881))) (node (node (node (lf 106501) (lf 95661001654307) (lf 106501) (lf 106501)) (node (lf 57728186064937) (lf 954863182198259764) (lf 57728186064937) (lf 57728186064937)) (node (lf 6241820755) (lf 936830091722620948) (lf 6241820755) (lf 6241820755)) (lf 2023543)) (node (node (lf 702640716170477700) (lf 1134986279256653840) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053122240658) (lf 1004411577682149384) (lf 133053122240658) (lf 133053122240658)) (node (lf 6241869909) (lf 8707691956389057855526) (lf 6241869909) (lf 6241869909)) (lf 139105067245789)) (node (node (lf 83418980840616371454885892) (lf 113254932742168) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 7674476113383164837896) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 1062970465587003440) (lf 16040911015) (lf 16040911015)) (lf 3375377)) (node (node (lf 121508719730829) (lf 9298275991627431346204) (lf 121508719730829) (lf 121508719730829)) (node (lf 614413) (lf 8117504215927661133832) (lf 614413) (lf 614413)) (node (lf 16040943823) (lf 9003074071839315427408) (lf 16040943823) (lf 16040943823)) (lf 3342661))) (node (node (node (lf 11208302727) (lf 981863889643962384) (lf 11208302727) (lf 11208302727)) (node (lf 58827831894059) (lf 1080980466318344244) (lf 58827831894059) (lf 58827831894059)) (node (lf 120960574963860) (lf 8117396136133673811988) (lf 120960574963860) (lf 120960574963860)) (lf 8121131113)) (node (node (lf 1187857) (lf 954848888546885656) (lf 1187857) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 1004393986301149204) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1135028616763703452) (lf 9003074048749571244070) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872510601273245884)) (node (node (lf 12282159251) (lf 1080981565829988376) (lf 12282159251) (lf 12282159251)) (node (lf 12685090977) (lf 6789149491433807593480) (lf 12685090977) (lf 12685090977)) (node (lf 136905372803303) (lf 9002947954557074407474) (lf 136905372803303) (lf 136905372803303)) (lf 3359007)) (node (node (lf 1269903) (lf 927833887450136616) (lf 1269903) (lf 1269903)) (node (lf 131405532684431) (lf 9002677717688710758412) (lf 131405532684431) (lf 131405532684431)) (lf 132507192107241) (lf 3490145))) (node (node (node (lf 79791760605869320014209030) (lf 6862945479326081286160) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1941693) (lf 9298276005921082507318) (lf 1941693) (lf 1941693)) (node (lf 5839167513) (lf 8707773011286746021908) (lf 5839167513) (lf 5839167513)) (lf 1121531563521933496)) (node (node (lf 114909770817677) (lf 95661001654296) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515577) (lf 122608163455024) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 8117504234619358806058) (lf 1892581) (lf 1892581)) (lf 1153058960071049438)) (node (node (lf 10537361547) (lf 7822203199355556839452) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575865442498) (lf 846751500763267080) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960491) (lf 8707800052675719594040) (lf 7449960491) (lf 7449960491)) (lf 3359023)) (node (node (lf 319523) (lf 95662343880750) (lf 319523) (lf 319523)) (node (lf 7583965201) (lf 7674674273965792755724) (lf 7583965201) (lf 7583965201)) (lf 16577896691) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1035927981531660455) (lf 9150512897748741242926) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410953375891) (lf 6789149498030877360148) (lf 120410953375891) (lf 120410953375891)) (lf 139104933028083)) (node (node (lf 1140957195) (lf 9150404794865009737744) (lf 1140957195) (lf 1140957195)) (node (lf 1466419) (lf 1135043453861691464) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 936839987327270950) (lf 121510733439179) (lf 121510733439179)) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 100060390408216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064422427) (lf 1062972121162809418) (lf 33539064422427) (lf 33539064422427)) (node (lf 16443613413) (lf 1062958370958917680) (lf 16443613413) (lf 16443613413)) (lf 3326211)) (node (node (lf 85837127663781805736230924) (lf 1134992876326420508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663051) (lf 7305757404690416893960) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 8560226109981379395658) (lf 16980517101) (lf 16980517101)) (lf 3440955))) (node (node (node (lf 1122437) (lf 1117010363385823267) (lf 1122437) (lf 1122437)) (node (lf 11342766217) (lf 102259413696564) (lf 11342766217) (lf 11342766217)) (node (lf 761941) (lf 1098959680723877908) (lf 761941) (lf 761941)) (lf 7986798647)) (node (node (lf 5301739535) (lf 9298113855443775946768) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 1004396184787566604) (lf 64325255864371) (lf 64325255864371)) (node (lf 761941) (lf 8560136018197622521894) (lf 761941) (lf 761941)) (lf 141304224719069)) (node (node (lf 954848892909928580) (lf 131948912115736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570810909) (lf 666607514862911496) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 1099008059235991600) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178773)) (node (node (lf 8117414157133615939724) (lf 819747494782468136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 663565) (lf 8707809033486695284744) (lf 663565) (lf 663565)) (node (lf 16040714415) (lf 9003074085033454960744) (lf 16040714415) (lf 16040714415)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 6198808649475800924176) (lf 11208417415) (lf 11208417415)) (node (lf 12550791339) (lf 1135026961187029044) (lf 12550791339) (lf 12550791339)) (node (lf 1761367) (lf 7305757411287486660628) (lf 1761367) (lf 1761367)) (lf 8121032761)) (node (node (lf 26940249612301) (lf 1116978477548142616) (lf 26940249612301) (lf 26940249612301)) (node (lf 93696104730988573316399126) (lf 1062972117538930708) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827031) (lf 1062942977795948586) (lf 1827031) (lf 1827031)) (lf 974959)) (node (node (lf 14429905047) (lf 1135026961187029016) (lf 14429905047) (lf 14429905047)) (node (lf 140750106329248) (lf 7748380183268449107976) (lf 140750106329248) (lf 140750106329248)) (node (lf 132506789388457) (lf 9003056040948131495986) (lf 132506789388457) (lf 132506789388457)) (lf 3522847)) (node (node (lf 1826959) (lf 1116985074618269736) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 8707610877302113878028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057856721) (lf 3228003))) (node (node (node (lf 756683911430455428) (lf 9297915697060171284496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189349415) (lf 1135009369000837178) (lf 26941189349415) (lf 26941189349415)) (node (lf 8120885321) (lf 9002947938064399990804) (lf 8120885321) (lf 8120885321)) (lf 8389615731)) (node (node (lf 936836693155233928) (lf 954858784151683096) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339772715033) (lf 129757338239024) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 990889780730806320) (lf 1925351) (lf 1925351)) (lf 8658034801)) (node (node (lf 14698111123) (lf 85766739230748) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 945830694041813000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 8117477222917199183932) (lf 15906726059) (lf 15906726059)) (lf 3244337)) (node (node (lf 1876137) (lf 1080959575597154350) (lf 1876137) (lf 1876137)) (node (lf 132505178595473) (lf 8560136003903971360780) (lf 132505178595473) (lf 132505178595473)) (lf 16577880275) (lf 3539313)))) (node (node (node (node (lf 1597579) (lf 1116999919636250640) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 9150548926545760272430) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 9002758786880050085908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139104933028053)) (node (node (lf 9887580933094851559428) (lf 7896044212248988041232) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 9298140914424935563348) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733373595) (lf 1062940778772693030) (lf 121510733373595) (lf 121510733373595)) (lf 68727329366077)) (node (node (lf 29139004497941) (lf 1116992771199516696) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648939) (lf 1099000919389798492) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274567) (lf 945870276460675120) (lf 7047274567) (lf 7047274567)) (lf 3227913)) (node (node (lf 121508719730843) (lf 8855392004271011168284) (lf 121508719730843) (lf 121508719730843)) (node (lf 1053962173398212802) (lf 8707709954294892953608) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211047) (lf 8707854105766852788298) (lf 7584211047) (lf 7584211047)) (lf 3244349))) (node (node (node (lf 1105927) (lf 783705503086870544) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 1135009369000722484) (lf 128104447402121) (lf 128104447402121)) (node (lf 7852499029) (lf 8560090972305744085012) (lf 7852499029) (lf 7852499029)) (lf 16712130775)) (node (node (lf 11745239183) (lf 9150666003643397701648) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286613) (lf 1004406080392364044) (lf 33538930286613) (lf 33538930286613)) (node (lf 761885) (lf 8560199068592405823526) (lf 761885) (lf 761885)) (lf 139104664527037)) (node (node (lf 116558702747780) (lf 981897974504865816) (lf 116558702747780) (lf 116558702747780)) (node (lf 12685107357) (lf 7305577260705321746440) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642281) (lf 8560136024794692288562) (lf 66528037642281) (lf 66528037642281)) (lf 3293461)) (node (node (lf 221199) (lf 1080956277062271016) (lf 221199) (lf 221199)) (node (lf 1695823) (lf 9003056017858387312648) (lf 1695823) (lf 1695823)) (lf 62129722695761) (lf 3277145))) (node (node (node (lf 1122313) (lf 6862891436130552741904) (lf 1122313) (lf 1122313)) (node (lf 15772115115) (lf 8855274924974350483510) (lf 15772115115) (lf 15772115115)) (node (lf 1108007568553951430) (lf 8117414150532183326740) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775456441)) (node (node (lf 82209907429036952849072140) (lf 819747494782369816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 1004411579695415334) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 7453313361573549899818) (lf 843877) (lf 843877)) (lf 2105583)) (node (node (lf 3825410069) (lf 6420223628153316507676) (lf 3825410069) (lf 3825410069)) (node (lf 1663171) (lf 9002758780282980319240) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063144) (lf 8707709980683172020280) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309863)) (node (node (lf 2214830097) (lf 9150539916047970631720) (lf 2214830097) (lf 2214830097)) (node (lf 5436465169) (lf 909804095509233676) (lf 5436465169) (lf 5436465169)) (lf 1085498367919587536) (lf 3211625))) (node (node (node (lf 92368641532036) (lf 9150368766067990708240) (lf 92368641532036) (lf 92368641532036)) (node (lf 131403384971431) (lf 9150566947541339553850) (lf 131403384971431) (lf 131403384971431)) (node (lf 991317) (lf 8707854076080038838292) (lf 991317) (lf 991317)) (lf 8255266875)) (node (node (lf 3422724115) (lf 1135002771930857496) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119913) (lf 1098976173398417458) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925315) (lf 909828284765110320) (lf 1925315) (lf 1925315)) (lf 17249050865)) (node (node (lf 8043618171440365453450) (lf 1134992876326256668) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4899528713) (lf 1098953083654111240) (lf 4899528713) (lf 4899528713)) (node (lf 16846250155) (lf 8560226102284798001212) (lf 16846250155) (lf 16846250155)) (lf 3277107)) (node (node (lf 88859811120685952419553314) (lf 9150404811357684154414) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131955422773392) (lf 8560199054298754662412) (lf 131955422773392) (lf 131955422773392)) (lf 16309182643) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 8855274920576303972398) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834460741651) (lf 8707800028486463782924) (lf 47834460741651) (lf 47834460741651)) (lf 68727597867061)) (node (node (lf 13624270987) (lf 963849490866274320) (lf 13624270987) (lf 13624270987)) (node (lf 26941189333009) (lf 981901273039798344) (lf 26941189333009) (lf 26941189333009)) (node (lf 991305) (lf 765703199339659302) (lf 991305) (lf 991305)) (lf 16980598971)) (node (node (lf 12013707411) (lf 116553870114840) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 1099000917242314812) (lf 12416639145) (lf 12416639145)) (node (lf 860261) (lf 936852081955274800) (lf 860261) (lf 860261)) (lf 3162371)) (node (node (lf 51129237020685) (lf 8855274910680699322396) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047094345) (lf 9002812823478508863496) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 9003002003250161090620) (lf 8389533805) (lf 8389533805)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 117660831105048) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 837769590141796404) (lf 57728185999399) (lf 57728185999399)) (node (lf 696403) (lf 9002776801278559600660) (lf 696403) (lf 696403)) (lf 1117027414004498644)) (node (node (lf 9731940485) (lf 963849490866438160) (lf 9731940485) (lf 9731940485)) (node (lf 133603213598867) (lf 9298276037806919712880) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 9002812839971183280166) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852675792889672121417788)) (node (node (lf 83418980732527781374738436) (lf 981886979388424216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126003273486450858) (lf 6789032397843495747592) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15638257863) (lf 1044950569250865200) (lf 15638257863) (lf 15638257863)) (lf 3244301)) (node (node (lf 103914386137229) (lf 9298140883638609985564) (lf 103914386137229) (lf 103914386137229)) (node (lf 663627) (lf 7674755336560062316552) (lf 663627) (lf 663627)) (node (lf 16175194343) (lf 8707854109065387671632) (lf 16175194343) (lf 16175194343)) (lf 3227973))) (node (node (node (lf 4765048839) (lf 927820693310210064) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 136347495497780) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704470319253) (lf 7453313349478921994260) (lf 134704470319253) (lf 134704470319253)) (lf 16577781943)) (node (node (lf 13892706439) (lf 85765396856856) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 1044957718492545036) (lf 1499191) (lf 1499191)) (node (lf 139103053766869) (lf 8560280133385698639910) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345000124)) (node (node (lf 5838659603) (lf 1080980466318344216) (lf 5838659603) (lf 5838659603)) (node (lf 516155) (lf 9002677715489687502856) (lf 516155) (lf 516155)) (node (lf 108807751456828358694338600) (lf 8560199075189475590194) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440925)) (node (node (lf 1319055) (lf 837761894499958824) (lf 1319055) (lf 1319055)) (node (lf 114912858300559) (lf 7674512144379207122956) (lf 114912858300559) (lf 114912858300559)) (lf 111225898279995991998988336) (lf 3408225))) (node (node (node (lf 79791760533807327459983364) (lf 9150287701274697891856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12684976269) (lf 7896161326730020814902) (lf 12684976269) (lf 12684976269)) (node (lf 712789) (lf 9002902902068126203924) (lf 712789) (lf 712789)) (lf 1153058410315284712)) (node (node (lf 114908697059465) (lf 1080956277062172696) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107986675685277846) (lf 1004406082405629994) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 942183) (lf 8560199070791429079082) (lf 942183) (lf 942183)) (lf 2023663)) (node (node (lf 6107144219) (lf 783712100559470620) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504451858438) (lf 8707628889501600137224) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925227) (lf 8707773031077955321912) (lf 1925227) (lf 1925227)) (lf 3260715)) (node (node (lf 10805813393) (lf 9298275998224501112872) (lf 10805813393) (lf 10805813393)) (node (lf 5436416017) (lf 8707664920497642422284) (lf 5436416017) (lf 5436416017)) (lf 7852679251) (lf 3244397)))) (node (node (node (node (lf 9518673074317735018500) (lf 3506557) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 127005875364007) (lf 1080959575597318190) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211795902611) (lf 9003074034455920082956) (lf 118211795902611) (lf 118211795902611)) (lf 112434528969722038816768052)) (node (node (lf 7453250302387237781643) (lf 7822239221555506102288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369121227842846736) (lf 1117010363385823304) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12691900401952093700120) (lf 828753594659766310) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 16846250171)) (node (node (lf 12013756563) (lf 136347495333912) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475176) (lf 1004417079669555274) (lf 136351858475176) (lf 136351858475176)) (node (lf 15906709733) (lf 1098981670956531760) (lf 15906709733) (lf 15906709733)) (lf 3260675)) (node (node (lf 85837127537679366701088780) (lf 963856087936204828) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7047028745) (lf 7674674271766769500168) (lf 7047028745) (lf 7047028745)) (node (lf 16980484331) (lf 8560199086184591867974) (lf 16980484331) (lf 16980484331)) (lf 3326265))) (node (node (node (lf 172037) (lf 100059182432291) (lf 172037) (lf 172037)) (node (lf 57727649128457) (lf 963870381587218484) (lf 57727649128457) (lf 57727649128457)) (node (lf 7852433491) (lf 990873288056373268) (lf 7852433491) (lf 7852433491)) (lf 8121147479)) (node (node (lf 1171471) (lf 9150512881256066826256) (lf 1171471) (lf 1171471)) (node (lf 133053390676114) (lf 1004413776705437704) (lf 133053390676114) (lf 133053390676114)) (node (lf 761947) (lf 7305757421183091310630) (lf 761947) (lf 761947)) (lf 139105067245757)) (node (node (lf 83418980840616371656237060) (lf 116553870278680) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33539064504349) (lf 8559919828922833928200) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 1098999263142838320) (lf 16577781959) (lf 16577781959)) (lf 3457297)) (node (node (lf 6936696433977169445004) (lf 783718697629237288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7315628107) (lf 8560226073697495678984) (lf 7315628107) (lf 7315628107)) (node (lf 16040943791) (lf 9003002015344788996178) (lf 16040943791) (lf 16040943791)) (lf 3162439))) (node (node (node (lf 13355786375) (lf 1080943082922508304) (lf 13355786375) (lf 13355786375)) (node (lf 10994520702000933650442) (lf 1135023662652096564) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 134154714497172) (lf 8560117993903508357140) (lf 134154714497172) (lf 134154714497172)) (lf 66528306077753)) (node (node (lf 26939175854093) (lf 963856087935844376) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855654) (lf 1004411578487455764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553297944732) (lf 909820588183650346) (lf 138553297944732) (lf 138553297944732)) (lf 1056887)) (node (node (lf 14429642899) (lf 1117010363385823256) (lf 14429642899) (lf 14429642899)) (node (lf 17248526521) (lf 6936723444023752441864) (lf 17248526521) (lf 17248526521)) (node (lf 132506789404841) (lf 9002956961756329164850) (lf 132506789404841) (lf 132506789404841)) (lf 3440927)) (node (node (lf 1826971) (lf 954855485617012776) (lf 1826971) (lf 1826971)) (node (lf 8781650092566125297862) (lf 747674507178983436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192107217) (lf 3514795))) (node (node (node (lf 79791760605869320014209028) (lf 756683907067609104) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1941645) (lf 954865381221662778) (lf 1941645) (lf 1941645)) (node (lf 712777) (lf 9002920916466635718676) (lf 712777) (lf 712777)) (lf 1153058410315186360)) (node (node (lf 114909770817673) (lf 819750793317302296) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772813353) (lf 122608834625584) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925349) (lf 9003074050948594499626) (lf 1925349) (lf 1925349)) (lf 8658067577)) (node (node (lf 12550643867) (lf 8855220867485170778140) (lf 12550643867) (lf 12550643867)) (node (lf 963883583311200390) (lf 891787497708060680) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 8707854095871248138296) (lf 16040960235) (lf 16040960235)) (lf 3457327)) (node (node (lf 352291) (lf 954858784151732270) (lf 352291) (lf 352291)) (node (lf 7583965257) (lf 8117396131735627300876) (lf 7583965257) (lf 7583965257)) (lf 16846332147) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 1035923583082487942) (lf 7896161322331974303790) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133605092909203) (lf 6936723450620822208532) (lf 133605092909203) (lf 133605092909203)) (lf 136905641320661)) (node (node (lf 15944059559941) (lf 9297978747454954586128) (lf 15944059559941) (lf 15944059559941)) (node (lf 32439284441139) (lf 9298276019115222040654) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139091) (lf 945847186716229670) (lf 138003542139091) (lf 138003542139091)) (lf 68727732084845)) (node (node (lf 1220629) (lf 954863182198259736) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 1062972121699680338) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1941733) (lf 936859778536783920) (lf 1941733) (lf 1941733)) (lf 3350935)) (node (node (lf 86322065875085) (lf 9150512887853136592924) (lf 86322065875085) (lf 86322065875085)) (node (lf 6107553867) (lf 7674692286165279014920) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 8707800062571324244042) (lf 16980484325) (lf 16980484325)) (lf 3473723))) (node (node (node (lf 10000375941) (lf 1117010368419266646) (lf 10000375941) (lf 10000375941)) (node (lf 15637749927) (lf 954865381221548084) (lf 15637749927) (lf 15637749927)) (node (lf 958549) (lf 7305712375291212873748) (lf 958549) (lf 958549)) (lf 7986667575)) (node (node (lf 5301985295) (lf 9150548910053085855760) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834773) (lf 122604942131212) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389369941) (lf 8707709970787567370278) (lf 8389369941) (lf 8389369941)) (lf 141304224719037)) (node (node (lf 116558702747794) (lf 136347495497752) (lf 116558702747794) (lf 116558702747794)) (node (lf 1423205656064065564) (lf 6567707497755597504520) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1908841) (lf 7674674294856513683506) (lf 1908841) (lf 1908841)) (lf 3195157)) (node (node (lf 270359) (lf 837761893560385576) (lf 270359) (lf 270359)) (node (lf 893021) (lf 8560280116893024223240) (lf 893021) (lf 893021)) (lf 8855513644349823500462) (lf 3457359))) (node (node (node (lf 13355901063) (lf 6420169578360718196752) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 1135039055815114804) (lf 11745452171) (lf 11745452171)) (node (lf 5839151175) (lf 7453331363877431509012) (lf 5839151175) (lf 5839151175)) (lf 113643749955258445950943288)) (node (node (lf 44533509398541) (lf 1134992876326060056) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957927) (lf 1004400584578973734) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 6789203553321033809962) (lf 1827023) (lf 1827023)) (lf 14093889000144529899582)) (node (node (lf 963870385950048390) (lf 1117024657037197336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17181409440) (lf 8117315064743311228936) (lf 17181409440) (lf 17181409440)) (node (lf 136904835899561) (lf 9003074055346641010738) (lf 136904835899561) (lf 136904835899561)) (lf 3162407)) (node (node (lf 999887088542466190) (lf 1134999473396187176) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1712209) (lf 7453250294686092181516) (lf 1712209) (lf 1712209)) (lf 141303419347153) (lf 3309923))) (node (node (node (lf 79174032212100) (lf 783705503489703952) (lf 79174032212100) (lf 79174032212100)) (node (lf 91277957943850287122169870) (lf 9150539925943575281722) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839069209) (lf 8117513229723985657876) (lf 5839069209) (lf 5839069209)) (lf 8389615723)) (node (node (lf 936836693155217544) (lf 981880382318559256) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524279136297) (lf 1004411580500721714) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 1044932977064558640) (lf 1990887) (lf 1990887)) (lf 1056889)) (node (node (lf 12550627467) (lf 963856087936040988) (lf 12550627467) (lf 12550627467)) (node (lf 5436416071) (lf 990866690986606600) (lf 5436416071) (lf 5436416071)) (node (lf 16040943819) (lf 8560199080687033729084) (lf 16040943819) (lf 16040943819)) (lf 3309873)) (node (node (lf 15302197380) (lf 1135002771930906670) (lf 15302197380) (lf 15302197380)) (node (lf 16107839694) (lf 8707709956493916209164) (lf 16107839694) (lf 16107839694)) (lf 16577880243) (lf 3178869)))) (node (node (node (node (lf 1597587) (lf 92361661374488) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 9298122879135705120814) (lf 31339370061863) (lf 31339370061863)) (node (lf 8929188018558074372242) (lf 6567806583544469602324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905641205973)) (node (node (lf 86321394720907) (lf 8855274904083629555728) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 9298276022413756923988) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407855819) (lf 1098969576328527910) (lf 138003407855819) (lf 138003407855819)) (lf 68727329235005)) (node (node (lf 46731190542357) (lf 102259413696536) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648923) (lf 1062977070374420584) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274535) (lf 990906273405468720) (lf 7047274535) (lf 7047274535)) (lf 3260681)) (node (node (lf 88521223348365) (lf 9150539909450900865052) (lf 88521223348365) (lf 88521223348365)) (node (lf 981897982089117834) (lf 9002857859474782650376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 8707908148962381332554) (lf 7584211023) (lf 7584211023)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 79168327057424) (lf 2617319431) (lf 2617319431)) (node (lf 12416524425) (lf 113254932742196) (lf 12416524425) (lf 12416524425)) (node (lf 6241820693) (lf 8707664924895688933396) (lf 6241820693) (lf 6241820693)) (lf 16712130743)) (node (node (lf 13892722831) (lf 9298239956233342550032) (lf 13892722831) (lf 13892722831)) (node (lf 64325524332597) (lf 1004411577950584844) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389369885) (lf 8707773021182350671910) (lf 8389369885) (lf 8389369885)) (lf 139104664395965)) (node (node (lf 1677910035) (lf 1117005965339246616) (lf 1677910035) (lf 1677910035)) (node (lf 16980091067) (lf 7674512142180183867400) (lf 16980091067) (lf 16980091067)) (node (lf 62129453998121) (lf 8707709977384637136946) (lf 62129453998121) (lf 62129453998121)) (lf 3326229)) (node (node (lf 188431) (lf 1134999473396023336) (lf 188431) (lf 188431)) (node (lf 12322920481182758551566) (lf 9003074032256896827400) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 62129722695729) (lf 3359067))) (node (node (node (lf 22541666230281) (lf 702640711539064848) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944579064422538) (lf 954863182198407222) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 999917328870719638) (lf 8560136008302017871892) (lf 999917328870719638) (lf 999917328870719638)) (lf 141303956283625)) (node (node (lf 82209907429036952849072136) (lf 837761893560287256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 1004418176765280294) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 7453331375972059414570) (lf 876645) (lf 876645)) (lf 2105567)) (node (node (lf 3825410057) (lf 756690502795198492) (lf 3825410057) (lf 3825410057)) (node (lf 1728707) (lf 765686706665242632) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 7674737348549831868472) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3326247)) (node (node (lf 270365) (lf 9298113868637915480104) (lf 270365) (lf 270365)) (node (lf 7583965263) (lf 936825693676109836) (lf 7583965263) (lf 7583965263)) (lf 1153054011731837136) (lf 3309929))) (node (node (node (lf 1138699) (lf 819734300642934800) (lf 1138699) (lf 1138699)) (node (lf 96218677297294) (lf 9298276008120105762874) (lf 96218677297294) (lf 96218677297294)) (node (lf 696345) (lf 9003001981259928535060) (lf 696345) (lf 696345)) (lf 8255135803)) (node (node (lf 5570207763) (lf 100059182432280) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 1004411580903374904) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990851) (lf 936849882931986480) (lf 1990851) (lf 1990851)) (lf 2105597)) (node (node (lf 1286173) (lf 819740898920677404) (lf 1286173) (lf 1286173)) (node (lf 7047028807) (lf 6936777487219280986120) (lf 7047028807) (lf 7047028807)) (node (lf 15772246187) (lf 8707800054874742849596) (lf 15772246187) (lf 15772246187)) (lf 3375413)) (node (node (lf 88859811084653856798556166) (lf 9297978763947629002798) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131955422773392) (lf 8707773006888699510796) (lf 131955422773392) (lf 131955422773392)) (lf 9224480056519836713138) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 100616656707719) (lf 9150422825756193669166) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470512451469814947858) (lf 9002947933666353479692) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 66528305913909)) (node (node (lf 11476885643) (lf 1080943082922737680) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 1080980466318344264) (lf 62125695688745) (lf 62125695688745)) (node (lf 598041) (lf 7453250308979743342630) (lf 598041) (lf 598041)) (lf 16846315739)) (node (node (lf 14161191059) (lf 117653515960344) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1004418178912763974) (lf 16711622839) (lf 16711622839)) (node (lf 7852630117) (lf 990895278289027120) (lf 7852630117) (lf 7852630117)) (lf 3187075)) (node (node (lf 51131384569877) (lf 9150422815860589019164) (lf 51131384569877) (lf 51131384569877)) (node (lf 5436416009) (lf 6936804508817045258248) (lf 5436416009) (lf 5436416009)) (node (lf 13429788193594314408036) (lf 8707908141265799938108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522871))) (node (node (node (lf 73733) (lf 136352529055768) (lf 73733) (lf 73733)) (node (lf 57727112241161) (lf 100060390408244) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852433491) (lf 828743699055116308) (lf 7852433491) (lf 7852433491)) (lf 1135041812513980628)) (node (node (lf 10537279629) (lf 1080943082922901520) (lf 10537279629) (lf 10537279629)) (node (lf 102266796662930) (lf 1004379691844468744) (lf 102266796662930) (lf 102266796662930)) (node (lf 9224371956382669815962) (lf 7453313359374526644262) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852675792886373586534460)) (node (node (lf 83418980840616371656237074) (lf 1080966172666970136) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1126003273486450842) (lf 6936606350433440595976) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15638257831) (lf 1062964968028782640) (lf 15638257831) (lf 15638257831)) (lf 3260685)) (node (node (lf 121506572181645) (lf 9150666010240467468316) (lf 121506572181645) (lf 121506572181645)) (node (lf 761931) (lf 8560199052099731406856) (lf 761931) (lf 761931)) (node (lf 16175194319) (lf 9003002014245277368400) (lf 16175194319) (lf 16175194319)) (lf 3260741))) (node (node (node (lf 9597689991) (lf 954842291477086224) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 138546787188788) (lf 1400875) (lf 1400875)) (node (lf 134705007206549) (lf 7674674278363839266836) (lf 134705007206549) (lf 134705007206549)) (lf 16577650871)) (node (node (lf 13892968591) (lf 85766739034136) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 1062972117002059788) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733455517) (lf 8707908129171172032550) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513899808129212)) (node (node (lf 3691175943) (lf 1117009263874179096) (lf 3691175943) (lf 3691175943)) (node (lf 516151) (lf 6272640657369000624136) (lf 516151) (lf 516151)) (node (lf 108807751488355205487591464) (lf 9002920932959310135346) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3490077)) (node (node (lf 1826977) (lf 7822257249148155150376) (lf 1826977) (lf 1826977)) (node (lf 131405666967751) (lf 8117234002149041668108) (lf 131405666967751) (lf 131405666967751)) (lf 111225898279995991730552880) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 9297861653864642740240) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906349227) (lf 9150666024534118629430) (lf 15906349227) (lf 15906349227)) (node (lf 5839167561) (lf 7674755343157132083220) (lf 5839167561) (lf 5839167561)) (lf 9445854497302812360888)) (node (node (lf 88520417976457) (lf 1116985074618007576) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107986675685179542) (lf 1004423674591936554) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 942187) (lf 8707773023381373927466) (lf 942187) (lf 942187)) (lf 2023647)) (node (node (lf 6107389979) (lf 6715398554930970476572) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 801715503818473480) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 8117504242315940200504) (lf 7315742795) (lf 7315742795)) (lf 3309867)) (node (node (lf 1319069) (lf 819750793317351470) (lf 1319069) (lf 1319069)) (node (lf 925777) (lf 9002812825677532119052) (lf 925777) (lf 925777)) (lf 7852679219) (lf 3260781)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 1116988373153153070) (lf 127005875298439) (lf 127005875298439)) (node (lf 133605361361107) (lf 747678905225494548) (lf 133605361361107) (lf 133605361361107)) (lf 112434676543674628493180980)) (node (node (lf 1155085) (lf 8043600150440423374864) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795094032) (lf 1117024657037197384) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12765696388745191374874) (lf 846767993437683750) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 16846119099)) (node (node (lf 14161240211) (lf 138546787024920) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1004423676739420234) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 936857579513495600) (lf 16443580645) (lf 16443580645)) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 1080949679992668188) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729796874249) (lf 8560117987306438590472) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091621) (lf 8560226107782356140102) (lf 139104396091621) (lf 139104396091621)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 117660831105096) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 1080963973643681844) (lf 57728185999369) (lf 57728185999369)) (node (lf 5704933397) (lf 1044916484390125588) (lf 5704933397) (lf 5704933397)) (lf 8121147447)) (node (node (lf 1140973575) (lf 7896161305839299887120) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286643) (lf 1004384090159480844) (lf 33538930286643) (lf 33538930286643)) (node (lf 8389369947) (lf 7453331373773036159014) (lf 8389369947) (lf 8389369947)) (lf 139105067180253)) (node (node (lf 117108525670547) (lf 117653516124184) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723570860085) (lf 8707493781512778776584) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 1062977062656868400) (lf 16577781927) (lf 16577781927)) (lf 3490065)) (node (node (lf 8117288054694580748428) (lf 783718698971414568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 761937) (lf 8707800026287440527368) (lf 761937) (lf 761937)) (node (lf 16040911055) (lf 9003056064037875679324) (lf 16040911055) (lf 16040911055)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 1116971880478343184) (lf 11208351879) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 1080981565829988404) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1098999269653364884) (lf 8707691946493453205524) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121131065)) (node (node (lf 26939175854089) (lf 981870486713761816) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 1004413777510744084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297895580) (lf 936842186350526506) (lf 138553297895580) (lf 138553297895580)) (lf 1056879)) (node (node (lf 12282159239) (lf 1135024762163740696) (lf 12282159239) (lf 12282159239)) (node (lf 12617973920) (lf 7453232278088559411208) (lf 12617973920) (lf 12617973920)) (node (lf 136904835915945) (lf 8707854092572713254962) (lf 136904835915945) (lf 136904835915945)) (lf 3473695)) (node (node (lf 1237135) (lf 963862685005971496) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297806) (lf 7674593209172499939340) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192074449) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 7822176171160722800656) (lf 92918464454791) (lf 92918464454791)) (node (lf 129754989936780) (lf 1080966172667084858) (lf 129754989936780) (lf 129754989936780)) (node (lf 991319) (lf 8560226080294565445652) (lf 991319) (lf 991319)) (lf 1153058410180968632)) (node (node (lf 720655664502898824) (lf 837765192095219736) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813337) (lf 122609103093808) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990885) (lf 828760191729549360) (lf 1990885) (lf 1990885)) (lf 8658067569)) (node (node (lf 14698127515) (lf 9150368772665060474908) (lf 14698127515) (lf 14698127515)) (node (lf 1035941177349128326) (lf 909801896485978120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 8560181066288524214332) (lf 16846266603) (lf 16846266603)) (lf 3506479)) (node (node (lf 417827) (lf 963865983540690990) (lf 417827) (lf 417827)) (node (lf 5436416017) (lf 8707691942095406694412) (lf 5436416017) (lf 5436416017)) (lf 16443662547) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999046) (lf 9150539919346505515054) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605361344659) (lf 8560036929110215540756) (lf 133605361344659) (lf 133605361344659)) (lf 139104664576213)) (node (node (lf 1140957189) (lf 837748700360425488) (lf 1140957189) (lf 1140957189)) (node (lf 32439284424723) (lf 8855401042256591503444) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439131) (lf 990883183661023270) (lf 121510733439131) (lf 121510733439131)) (lf 68727732019293)) (node (node (lf 15944596496403) (lf 963870381587218456) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124558541550665754) (lf 1062970465587003455) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2007269) (lf 1044946171204288560) (lf 2007269) (lf 2007269)) (lf 3178761)) (node (node (lf 103914386186389) (lf 7896161312436369653788) (lf 103914386186389) (lf 103914386186389)) (node (lf 129207314800843) (lf 8117414143935113560072) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 8560235117180634153034) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506491))) (node (node (node (lf 1155205) (lf 702640708586242064) (lf 1155205) (lf 1155205)) (node (lf 101716168335497) (lf 963872580610506804) (lf 101716168335497) (lf 101716168335497)) (node (lf 696341) (lf 7674647256766074994708) (lf 696341) (lf 696341)) (lf 16712130803)) (node (node (lf 9731956875) (lf 9150566924451595370512) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299827) (lf 1004400582834143244) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241820701) (lf 8707755006783841157158) (lf 6241820701) (lf 6241820701)) (lf 141304224653533)) (node (node (lf 116558232961156) (lf 138546787188760) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548475) (lf 6789068426640514777096) (lf 1548475) (lf 1548475)) (node (lf 66527500754985) (lf 9002839868166017318962) (lf 66527500754985) (lf 66527500754985)) (lf 3227925)) (node (node (lf 270351) (lf 92363808997416) (lf 270351) (lf 270351)) (node (lf 761869) (lf 8707854069482969071624) (lf 761869) (lf 761869)) (lf 1974385) (lf 3539279))) (node (node (node (lf 13356032135) (lf 702640710196887568) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 837769591081353270) (lf 15772016811) (lf 15772016811)) (node (lf 135804116164807) (lf 7674692292762348781588) (lf 135804116164807) (lf 135804116164807)) (lf 136905775554793)) (node (node (lf 82209907356971112272592904) (lf 783718697226534936) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107957911) (lf 1004403883113906214) (lf 101717107957911) (lf 101717107957911)) (node (lf 1056861) (lf 7453286339975785627690) (lf 1056861) (lf 1056861)) (lf 2105595)) (node (node (lf 31337759285257) (lf 1135039055815114776) (lf 31337759285257) (lf 31337759285257)) (node (lf 17181376672) (lf 8560036922513145774088) (lf 17181376672) (lf 17181376672)) (node (lf 136905372803241) (lf 7453331383668640809016) (lf 136905372803241) (lf 136905372803241)) (lf 3211559)) (node (node (lf 1318945) (lf 7896161319033439420456) (lf 1318945) (lf 1318945)) (node (lf 663631) (lf 7674611223571009454092) (lf 663631) (lf 663631)) (lf 141303419314385) (lf 3342691))) (node (node (node (lf 92368171745412) (lf 783705504831881232) (lf 92368171745412) (lf 92368171745412)) (node (lf 91277957943850287122137102) (lf 9298113878533520130106) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120885273) (lf 9002956945263654748180) (lf 8120885273) (lf 8120885273)) (lf 8389615707)) (node (node (lf 1204243) (lf 1080959575597105176) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 1004423675128807474) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 1062947375842476080) (lf 1892547) (lf 1892547)) (lf 1056881)) (node (node (lf 14698111115) (lf 981870486713958428) (lf 14698111115) (lf 14698111115)) (node (lf 598087) (lf 1044909887320358920) (lf 598087) (lf 598087)) (node (lf 16040943787) (lf 8707773033276978577468) (lf 16040943787) (lf 16040943787)) (lf 3326257)) (node (node (lf 1368103) (lf 7822239238048180518958) (lf 1368103) (lf 1368103)) (node (lf 14027440272) (lf 7674755338759085572108) (lf 14027440272) (lf 14027440272)) (lf 16846315731) (lf 3277173)))) (node (node (node (node (lf 873778601320824964) (lf 13086818328) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 26940786663433) (lf 8855419035764380090414) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206032956583854226) (lf 6936741465019331723284) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139104664461525)) (node (node (lf 9731940491) (lf 9150422809263519252496) (lf 9731940491) (lf 9731940491)) (node (lf 102816619585683) (lf 9150666042126304673878) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855771) (lf 6789203551122010554406) (lf 138003407855771) (lf 138003407855771)) (lf 68726792364093)) (node (node (lf 46732801155093) (lf 927843783054671896) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393267) (lf 1099008066416705644) (lf 138001394393267) (lf 138001394393267)) (node (lf 6912794663) (lf 1044949469739221040) (lf 6912794663) (lf 6912794663)) (lf 3293449)) (node (node (lf 103914654638229) (lf 9298113862040845713436) (lf 103914654638229) (lf 103914654638229)) (node (lf 1053955576127045770) (lf 7674737322161552801800) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 9003056054142271029322) (lf 7584210991) (lf 7584210991)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 819734300642705424) (lf 4764803079) (lf 4764803079)) (node (lf 15637881001) (lf 116553870278708) (lf 15637881001) (lf 15637881001)) (node (lf 7852433429) (lf 9002812830075578630164) (lf 7852433429) (lf 7852433429)) (lf 16577880279)) (node (node (lf 11745222795) (lf 9298275985030361579536) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 1004413776973873164) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820701) (lf 8117504232420335550502) (lf 6241820701) (lf 6241820701)) (lf 139104127525053)) (node (node (lf 1677910023) (lf 1135020364117164056) (lf 1677910023) (lf 1677910023)) (node (lf 1548445) (lf 8117233999950018412552) (lf 1548445) (lf 1548445)) (node (lf 66527500509225) (lf 9002857882564526833714) (lf 66527500509225) (lf 66527500509225)) (lf 3424537)) (node (node (lf 10551816850932691550222) (lf 819747495990444072) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12322920481182758518798) (lf 6789068428839538032652) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 62129722499121) (lf 3391835))) (node (node (node (lf 40133852274697) (lf 7822122127965194256400) (lf 40133852274697) (lf 40133852274697)) (node (lf 1548459) (lf 1080963973643829302) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951382) (lf 8707709960891962720276) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303956283577)) (node (node (lf 82209907429036952849055752) (lf 92363808899096) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135801968418983) (lf 1004423674323501094) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 7674755355251759988778) (lf 942181) (lf 942181)) (lf 2056439)) (node (node (lf 84626873552489231146975240) (lf 756690504137375772) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1459221260487163908) (lf 6936741458422261956616) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1117020816129425576) (lf 7674755362948341383224) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162411)) (node (node (lf 2214797329) (lf 9150548923247225389096) (lf 2214797329) (lf 2214797329)) (node (lf 5436465169) (lf 990868890009862156) (lf 5436465169) (lf 5436465169)) (lf 1153054011731804368) (lf 3342697))) (node (node (node (lf 2885787659) (lf 837748699420852240) (lf 2885787659) (lf 2885787659)) (node (lf 130853629149350) (lf 1080977167783411784) (lf 130853629149350) (lf 130853629149350)) (node (lf 8120868937) (lf 8707908119275567382548) (lf 8120868937) (lf 8120868937)) (lf 16980599027)) (node (node (lf 5570453523) (lf 102258474123288) (lf 5570453523) (lf 5570453523)) (node (lf 66524279021593) (lf 1004411581171810364) (lf 66524279021593) (lf 66524279021593)) (node (lf 1089999768121016514) (lf 990893079265738800) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 17249018097)) (node (node (lf 33537051025429) (lf 8855256896282189807644) (lf 33537051025429) (lf 33537051025429)) (node (lf 4899528713) (lf 7305712368694143107080) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 9002947960054632546364) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424565)) (node (node (lf 88859811120682653817520134) (lf 837765193034842158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16107839632) (lf 9002920912068589207564) (lf 16107839632) (lf 16107839632)) (lf 2007157) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p23572 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1efa3c8c8090f211f4640987d08e27204c38947bd90261ef23d9c8130f651e3e409878e8f03204c3c047e98fd21fda3ddc7e90f751e6e3fd879a8ee71fec3b947258ff61c92274c80109d11c1640087048f7320043dc46d5902a1b523ebc8190da91f5640b86d48fa3204436a44e98fa213a23a9c7d709d11d463ea84e8837f1d440df474f8e9e06fa3a6c753037d1d2e3a681be8e271d2c0df400d8e260032388c71100191c36386800c8e131c2400647058e0a00323a1c1dd09b21f14404874302c6063c40386790d461f0c409878f05720c5e1a2831686330d1418c413589a204d2039c23300e538d62988e349c97078c7254e3386b638ca71dc5fb1c75385e1ad8e169c1f0d147074e2386b6388a1e9c4d507a50e8e1ad83a2873b0d6c1ce439b86b60e6a1e6c4d507990f4626a83d088430d74210441b86ba106a1b8c35906e1118e269846288c3134c230445f89a6117a1b9c35906e50dbe1ac836e86d70d641b5436d86b20db21cfc35b073d0e861ad83a0883f0d7420f445b89a6116a22ec4d308b9129e26884a68947134425144a189a21282252c4d109493a961ac8ea488330d7420c4ec18a2e38f21a1c1e7068537c62698df09d7f143c3104ebd81f60a6c723812a9d7703cc02782148e7f1ffc39f4eb9805a0d7a39dc7c10e7604a275bc50f0ab63ad627a86208f0b1ffc3c24eb38b521762758c183165d3abe1088213001e13ac0fa4ead8c1a3aae1af87a90ff13aa607d8e8e9d4f394c3fc4ea580ae14c41b940bf818602fc00f4ea3817604ea750c163031d3a7e0ee87cf031e1d263cf87489d3b149c2af4e9b8b4a168c27f4e998f8e1ff63ff87fc9d2f2e64596818316813a56293855a9d2713fc2ad8e271c152ffe1d483b917fd3a4663e842f1b593a3e01681291d1b39441af4e8b809601cc00f81e5016e05ac0ea4e898df6164c3614e8793b6251c02e88b09d0b026442740738066012c03947698ad201fc274824f0fae1e743b44e839cfe3a0602582168833134426984189cff14bc29586ea853707bc14d4e7d8d0a0c9a705c6fb1c1510761ae841c9cf7146c01f854500d239e63ee871f8f821c7a73bc527042509de05882769ceb1a141944e738dda18143514e7183ce0d3a737c5050a8939b613f8e6b8b6216b427f4e6983da01fc1284e639cc639a41d48c089cd30e9c7314e67871a3996282835e9cc72ff41da8bf89cc300e40984e5f8dbe1b5c3364bd1845a087c5e84e5d96b22de41108bb89cb71bbc3514e598bda17c41924e578c4617bc22547a98f821ea272ac5170c41394e3e0873a9ca31eac39ec79d0e79393e1da83b7165d373e2988dce8fa7048c0c7476b8a1a149c71347638dfa1b1a396c3f103c61bdc2cf834901620c3c3e187c910261fbc3a5876b10221cb43f6827504ee036c06e85c50b8e091c28e803d00fe008c2b4850104a21d9c3b187c10ff61c443e98759001a13a40ff81430c6206fc36a81610ce20ca213ac59f06920a24058827486870d0c726c6fd06a9392e37b83f109b139260f483548d97029c05086cb009e007a723c7790e65391671386f90dd5390e1ac84d509a60dca720c65b0cc61baa71fc159087204a23bcc8010ef138f601c81f49c77044421042cf868e0b3a71cc7190f4538de1ac8051018e0dca71ac2d51b9d0a8e00f8dd105460b92719c083073938c62698dd3003e05a40ea4e2f90261daa716c4d9031a38ae3e28e2990121d0a713c6810cfe13fa712c1e9017603ca2dac5750b69388e041839e9c431c041838356980b38841d583a9180938866ca83b917ed387e2bc839b0d0e13fa70ecbaf07522e9270dc50f0cc2156a07ac1e901e938662cf82870b8d0f3e26a80c7079d385e04183a08f971f343e54e1583d203ca709c7010cfe184c708c3410d85383e33e8167062d38363468e0b8b461baa704c1f500721142703c5fb02220aaa702c0bb1c0707a40774e01857210fc07d812a9007147c02283648e33200c38c4dff8b521772337c035026119ae33786d90cd51f963fd87e49bfb1a6c3074dfb8c8e054c1724df9802a004403a4df78ba2172c3754df58bf21a3c1564df3886203f40954df18c8e054c22f47398fd21ce26f7c6570cba1baa6f6c5a70bb937ae0e281c305061b94173413b8b520a0a09ac683094501ee09d8013026901e603d800f00f1378e1ad8de29bd3149c11c82db1bcf014c10b45e19b6e04c22edc5db0db617826f1c57d01160e7a6dbc103020207523aacde30ea90f3e2d983ce8f5f13542d983d28d9706540ce80a103aa04043d746c98d921b5c36547af8156007c0ca819d1b6d1d7626a83ce8e2b1c543ae47ad8f821eba383c7070f5937963d68de390021f623afc8010ebd1e3638a878c8fb71514385c70b0fb51dee2a284e50c151c3e387877a8eaf200c3ab4bd997b209ac5f14de18eae200c3b04ddf90021d526eec7fb0ec5376e28e85449bb3037c6ebc7c91bab1fbc3964dd3829a054400f4dd1829e052c00f4dcf80ae085a6e6c1e706a9372e3c788131009372608282aa8c53095414046238c5213bc3114dc7820a37162f882aa9b87070c0e481b29ac30edc1d58d609acb0eac1dc8d649b8313d415082189b7f1b5c0b683268b7736fc2df85bb1a1136fe68585c11b0d36f61f383e11b770fa44534db9809e36de02981d49b6b1b7436b81790945) (q (ReplayFast.packedGroup 6 0x9c1af8e3900cd3f2e2e985589f9308bc01387ab0f461c84385806905ee39ba7e3c4f30b2d3aa621f8ea89f8b19344864fc389f218827e0c38b06bd3efe0078017026d3ef623b80689f7715f4045825c9f7316f42a14fb78ad213a27dac2311c793a9e75387ee9f5f140c15c8fae9f6722d4238884e9f6305640344faf8bce3e6a7d6c64b12693eae298805704313ea6325860c9f4f01d47d2c01501553e8e0ae80689f430f046f14f9f8926385a7cec04d06e13e6e32584390c193e662b885969f2f17c41544f95888e069c03d4f938ad239a27c8c5ef0d72189a7c7c6650c9624327c6c3810a3600fc1b24f8b86f2146c7374f898a4a0dc207fc5e901fe101a7c3c4451f0b041c09b4f838bce18327c0c0331eff145c0fa4f7d80960842799c59f1e65205e1f988169ef70d1433c87d09ef325cc52383311465105627a836f082a118a2fcc6ff0aae17622fac5f90be93dde33c86a48c53007c05f86289eeb185c30f8e6a9ee70a041418257040a13fa7b8c1c50eb93dbe2b985968b4302d42d04f6d8db21b942ec4787895e19dc37881dd1de20ccc3c34f6b871239ba7b4c0b70172007a7b3c1630cf20c5a7b2c33d1ce93d8e32282e89ec30cfc1aa4f5f83d23d6e1858f5a9ebb1e143c9480f92b2203c4944e019c021a9a7adc70106ad203e198880e9eb3374c2304f5385ee050431782d09e8f3d1c4a384791269366e7a984871b353d5e0a984629eab19dc7054f539ea22a34244892e9ea311bc23889349b371214236894c821f398c1d583b91b35042e087810b03a93d3e23788cc9e9b12e425d84ad13493d2e204845a91ab12e425d88d49e93121c23e8a889e8f121423d892c9e8b12e425d84b3133d3d0e1f483d711593d060b6832887bf22fc1ef8a949e5316cc06383d08293052479448a187ae0fa41f088a09e170fa41f388ba8ac717c431245618ac213ac2b1474f8132076c1f4874e9baf076c1f886f7096e3c2a6dac0b303b60f7c3a7cef10e97375c06d420b8186082c14147458dae36d23a0c74f01b5062e204845e819f058c1a281db019e062c06680d10e961cfc0af40cf8e8a1d0439f8713019e057a79fc5130c413cf601e81fe9e5716cc7954f3b831e3ce60dc815e9e6f046c0ec818e9e6b07741f38ef09e670a242e24f239e46063a798c5851c153cbe01880748f6b1ed43e44e0f852a383a77cc2891df118d60a486348faf054c23047879c021a8a31ac3450c6a0a5416787870fad284e05980b11425382e3788e0a9e5b02fc1414f2b818e0a0a794c635059d3c9e00b81308f6f1d343db4f2582e60752790c30506ae1b6436d8f209e471d1c3cb480f82c619e440781908e8712f43a14ee9840209fc13e86e51dd13c8610082831dd3073c1734db582f23ba46da4f1f881237c276dc3371db53c761298e7b818e39ea388c7110ecd3c6e38587a29e33072c0794f17820a04da78ac179064d3c4e27684f90c491c3e12c870e9e2305b41238328831b04740c647bf8f7e1f12776c6fb0b2637fa76dcedb04a60d540e081c51dd938c60e283548e1f0a7c00f470d8a22157a09fc7031c91028e0518e30827b04fc09e829b0e1e1c3218cc16306620c62787c1e91c9906ce0b781b28e9f37543a74f0d8db21b7c3634f0b9dde392a784c0c707ed3c1e78183fe9e0b18fc3754395872a16862d083bc8beb17d43754f0383ce3c0638183549dff1b6c1414efd8af6097277dc68d06513be62cf87c30f9238bc3f682750b8a091c2c0826e9def17ac3124ef583b63bc476fc3311dbd3bce70384a69de312f437884d89db7094c36b86db0652072c76d4eef8f921fb46ea87c31c5e0a2c058859f1c3209dc11380dc8e5b0a243964eed9db61b8419443198cf20c62775c4a71dd3381c1934ee78e06177a395ce2f0e55124633e839509213b9605280f49dc737441734ee18b2213fa522c0a5013e007a486c90d090e291276fc163097a07743e28e290132064276ec0bb1db7094c140480f8d4a1d263a4880e9db3059c33e83189daf012c10a4e0b9c16136276ac52704293b4e29883709d9f077476746cf8dca11822e4c319048e0a022e1c5c90d9e170a768c03303e93b3e7258e2b03213b3605d8e8a9d970ecc5ef4ec9832238ac26c4ec780662062762c03300ed3b0e26c8ead8f961fc2745c5a9050139ee2d982809ccf149c7404e3f886a2dea716c5111d39387e19b82ac9c171a94700c7f70f891d463d487509bb300e440cc51103e91fce023804903a91f561f88dd91c9506fe0df87d48e631cc43f948178b4e0f4240ac50b1d59204e05980dc902316a413f47998f321f3a404c1110bf60ab2403c6a30a0e1a92400c2331d151b2e01a86ca8ed307b43b4477b8a061dea3ffc3811cf51fee0ee8e2c8fdf009471f47cd804e399a3e0c6811c1509de1a482768f3f1c0c2ee435b86b6387a3cec02d1c0109460f68250849f07b412742d1868e0b420ffc1eb03fd07ee0f581fa83fb07ac0fe42d3868e0b4a166c34705990b2e1a382ca862b0d1418a4279869209e2126c1ed04990a760f7829c8e9b1e7c3a647998f3e1e623c3c79f0f0d1cc63cf8730837f1f340df47478f9a1d1a397c7cd0e5d00363ce800c8eef1e743bb47218f3a1c82388c7c10e211ca63e087288fdb1fbc3f647b58fde1ed23b6c7ef0ed91dfe3ff877e8fef202440347bf9012) (ReplayFast.packedGroup 6 0x3a9456b469f846e3a022f4cddf0e2d178e39087b08acf11bc244890689cf111480e442785aa0aa21d6c3ad0dba071c56843ad875a17a456286dd0dce2abc7c58ac70a02159c55e869f1592178c21386650c96139c2de8ab4884f1a7c5648ac50ace2af45668ac10dba134c37386650c9611542138a988d3f1b740e390488acf3e2c5638ac50dba071c2b390491591159e26a84d31d4a2ac434f8501159a2b042f184270ace1fd4371864b0c151b8e26886930d36132c0d48aba8d3f14742808423088e2b24809864b0bc6159c3ec87f51ff5159e28e81eb0a0213a434c85671566408455f469d83c61f52273c51b159a2b042698423202611542a088330fb21c1c3dc84e709d11a660f685011f6d0eb62f48ac50dc61b7426981cd09aa2c5456783ad0d261b0436385171d82097c134821b1eca2acc5638ab5208615a428085bd156e161c3f087e31bbe1c2c34c8ab90d3a2ac47528233157a2a9c28d83811f711a7628e8273058e07ea34cc50104d23ed411e8ab1154e14741c88fb8875b2b3c58a85e9158a1ba437181d30dba073426883ad20521a6413482610bb20a04194869d1546145c8218fb50d3e2c645708af316062ba457c8273062212bc501469f839a1b8c19481d30dd20a0434f8af115ee2c045738adf0b7a0c441398a048d3f074c374828109a21a7c5758ad9143e2b9234ccac50dd2074c36e84d115862b1c34c869f15922aec28b825f1f6a0a0455985d9156a2ac450fc2730b7a12bc50f4aa3963e2c6c34f8b048d3b2a8c34c869d158e09a45814aa395862c6434d826916010eb658a85e9158a1ba436e81c70bb20eb455184ad15a22b0a551c6dd038e134455185bd158e2b461348354875b134426a8ab515e62bc41d68e3315dd2b3e5688b1515a617a455784d109aa38cc1d68ace962b17a41368f8a8bd340fc80b83b90bd12c2606583fa8bd32b142828ac5207e2b4c8198b1520422ba45848fff011e134426a839b0aca00ac2f487a106be0edc2168b19163e2c7413745e983da17a2147c273051d3ffe26984d50a3a146c7ff4e69803204c22f4c75f09d239a42f485e5061e2be48218b1e961340bc1be8b08a08b0414098503f8772411481f504b87ea2c32824cb1d06a9411e28e803d044e07f27ffcb091d4a2b8258ec1a909a2111c58e4fc9871a3f22566c44320392b2e26984d50a3a146c5658ea515991ede3db83bc89cf139c2718ffe9617012c03b4ae389a613545718ea51615411636e81c704d60d52821c5f120830414156503f87562c4a81ec23d1da140ee26884d51c6540e6022851f06c540de2388a82a06b0134721501189a61354808503389a6134426a839d07360064818c4f90841408626884d50afb022c2be83a2963b1af42654b118be20ab2562cb1d202e2c441d5826d15892c7658e902107522c42817c4d309a213541b5836d09e600541d1502b8dba071c1aa50298dba071c1ab41af835e09a40d84ead9d5a1362812ce510249408626884d51c66405c56283b91639403e37b83f11c963ab675685c69f172b14282901320424094814902b1f16194c55c900f06be1e846ef85131d823ed411e8263156a2ac45538ab30a3a00f4816c27303f9403e0138aa7047a3b027c5d021205640948148ac50dba1b9c7c587dd0f521f3455390172036403c11e8ac30cda1ae42238622a057108c212901d158140a610d8ec0a04b408456286dd0dce2b2433284350c9640922f1c4d309a2178c2f28ac1204f041c2105025921a40947c587dd0f521f341358aa71576406c15e823d1571409610d90238a2a38f2810cac50dba1b9c557902115921994325890d05824092810caaf158a10dc8108649005a404c282835f0f461c2c7c5821b20362a9c1168ab4a0432abc01690130a0a10dc1af87ab0e7a408c810890ca0472abc01690130a0a10dc1af87ab0e7a2abc811902720434084812c26b1575408655790252041409e2448128a04b2abc26984d1056a2adc2f88e550d72112c0888420a047134c26880f701fa03ec5608ab70bf61082810c5130c46189435c85ef0be22b0c5608ab7030e03f415a812aa03b134c268901ca03f041473044198bde106280ec1070835406e28a8ed0a0330b1414d4fe38a863f8c033501789a2135480ac5710735404e26984d5071a0de45538abd202301341b64f8b8a0a134c26a8f8b157a3a94558851d0a8a0e341b6804d154d403e1d383b7157d26664cf84af13314036347817906513b4e02b8ed29c8f1bfc336429d9c8e0a72805c3890a0a402632982250a893ee61168fb8a00f12247d95005808a07f2801c5271fe537f62e9859709e615bc2b68e411bf94006292836e8e4f1ce43934fff880e001c1b24df38582060c6f94ffd8ae20e7a7fdc60b0b0a15027fcc57d07413fde6f882aa9feb146c1c0803f06c53fce16a82169fe31a143614fef8a3a3cf27f6c51b070215123abc7570e113fae16a82aa9fd316145434f578c8e3d5a147c1fd051e1dcc3ac4fe781d23e9a7f0c5251fc13f96005829c9fc70a240fe4f918a263e427f0c3c106d53f7e041849307393f7607d802d0252391c14d47158e2a1eaa7edc4e505353f6610e8fd89f4f00bc7d34fcb802600640554dfd8a1a3f2a218c4310bca37f27ecc27305193f5e0338e790a853f560ad81289fa7146c2a14fd19c720d7a7e7c38b1f9b))) (q (ReplayFast.packedGroup 6 0x11f44ce4fb9807e3e342f180669be737cc7c8471986c21f5a384c0670e321c2254bc471152d2fc601f8bf11fa505566db81549f6f04340ea4d659aca2fbc1d48be88d2b1a543e84b9f86ee2e7a7d7c17902e2107a7d6c7d91bbe3e427cdc15305cd3e4628f90049f1f36741d58c0a9f17043418e4f7387160ddc5d14e998c0a2b5c74c86549e77076c25e8ad703261f1c3e280d10e7e38a479d4193897a2b5c71581929c6f1bc43a14ca99d4a38dc13e4b8f86de030c13e4a9f9e8e015c2d98ab294cf25542388a9e90fb299c43e883d05e220fa43ec2f705fa21f2533c893121a0bbc4274a2f94ce243451782f71215299e53382fd05e22462533ca6705de25525a5cca9171e08845a54ca9845a087c654447f88e611fc4a04f6790120ba27b2c8df0236257a552caa50912255a7b0c2b912193d1e02b82148eab147482387550a850c7618e82ac892312447a34f55891221327a8ca8f091224ca7a4c8a7090a22ea63fc489121931be63f8c6e9e4b23c42448a0e9de312244804ec79546320263fc5c10b7e31fa637cc710b7a31ba743c6db0dca19b2740c29305853976008801500ed390e38a86e29c770c3416d81d49bc337840fe4df38eb61eb44014da18ee61e920d4c1a900f533260e780ee97e339e40334bbb83d20d5a58fc6db0dca199258ec22d1cb92c6e0269000962b332410f8bba960f0f1c1fa4b05817609f2581c3a917e12c061d58bf495ff07040e580ee95fb36841d58c0c95f3009c1c6803d208e17a40334af783ca06b257ac3c31c452bce026836e95e3381c22f4aed8846188a14dc0fb05352bae01e87a10f561e8c6ef87210e163f8a574ce6b1ee50a8e27e82a288630b042184ae78a023ee2572c4af1ea91d0e1978742959f10d4567449b83c6126a3d8c4b10f611b8e28286e295c714748054ae1805237ca248c4891e910e5605a839482cf059c2484adf88823e4256ec70306ad2abe0a78aae95b7089c7f74ad986623d9a56bc1dd1de1205e05e881695ab01fc569c569049d2b461c5843706bd2b3e2858fc0959b124c1d041399b6e04e23ebc6470fad2b2e29085230dd52b260f38f60859f18bc1674ac18a2209121dfc4d90f6a0efa55ec6f70b0a380479a4abb8032004c07581a101552ae60b784a2956f01541b64415802e053420a4ab58aea0e8a121c24300f12ace294836e956301440ea4aaf840e0b9a551c43b087e31e21bacaa306e92aae11e807895470e1c5514aa78a3a07f2551c38d06f6363a1bac375175a0de45cf4375870a0dd45d04a0584823b1a501c5f5055924c626a80bd03a9209641284fe90670ed41d48d728e970d0478745ab8b5613fa24dc28901620fc43a58e4a8113022424d83a08fc71be433247d589a23c922e4c161039617223d8c1650dcf07740c8429b8bce0a6a371c3791d711a7e78d8f6a8a830a2c06e44298be2188220cc517046207d2203c23d00ed0eb61298f6483a3141420c842303a21f543e687a70fd214d41d68115080e2b8c2268535075a134c268835d1c763ebc50144078bfe106421181d10faa1f343d1870b0f561cf41c68535075a101c01281d309a6134426a8159125e24ac4988e8f024a3d44237861b0a8224dc1ee8786883314d42148419075910a629a83ad03a21f541c681591259101e07e80fb080e20cc2fd8a028833108c21c84290831074680881d0880f134c26880f701fa108441941d195b6074427582331da1074636e86e70a6a40d456d81d11406101c37183ad143e2b8c3338519857e3f12273c0fd08523f520e8d03515b6012c0e886e70526139c1728233042d139e81a8adb0d3e281450f8ae305722b6c50f8ae30a062b6c2f387b10ef21fd47cd41d38a6a146428e851b0fc61f5481a81d30759101e81a84e683a7147428d87e30faa101c28c8adb04663b4450f84ef15c60afc16082b90dc6074c5014a1f84663e023f1c51b09b6146429a8a1f07221f8c10d822d0a6e0eb4012815906be1eac3908aa31c862bb2551c3ad022a009436e84d30dce1344007803b002e07d403284ef0a2e032c2108665089a3a1a3f1c51b0a3a1464553851d0a361f8c5018aa30dc60e4429a83ad0462056446f4aa3880e14d415883ac8fc70e4428d851d0dba1b9c29a87e30dc619b40ae865312691f8e1c8851b0a3a1b743738535140a05643f18ae30cca3eb23f1c1c70dba17c43f1832b06a91f8e28e851b0a321f8c0e9c6e903a62b6c57f82d505560aa400b831b05020862502c5350759280e26984d514091066571841910651ec616282d515ea03ec14d44e795b608dc0258ff2880f147428d84070f622b8a203ca1f1406146c28e84db09ca146426984d1080e20cc1ae8e3b09ce17bc5658421005a0e2407b801706be3a3c72187a102b22b6c5558af50ef22a8a554c47114912a9e3f18ada8e6b1c6439a4aa3a0321a7a203c389143e14d41d684db09ca03f40168e8f06be1e843dc8471080d287e28d851d0846287c5718419084a20ca50fc53508720eb2501c535075a147428d86e30ca61b9c29a86dd0cda134c26884d502b6209c50180fd01f620cc71d8a0595ea3a9456a4a038a361474371815b0dce14d436e866d0ca6134c4a6846508da136c747483389a6135456e8ea5160d1f8e26984d506d51f5626984d515563a9455447b18bfe1b7437385351f1d1b8e26984d515fa) (q (ReplayFast.packedGroup 6 0x256447d83e901621bd42d3893f0b321b94237847b129e252446a83bf09b20d843e18f4b0f660e544a940b5933a169c4a68837107620f44278851108a181437a80b507ae1b6c41e86e10b322b5c3a187870f86210442587b3066e05e41de8351064e0e4c1828ef287bf1224456899d0b4e243450983df07d2135c4b785a7132a1bc40f085990dca11c47e089a1097213641df87c306c21ecc7a583951345135e08d8333097a1bc40f086db0dca1d0c56b8f3b0f8a0bac714835106ae11c423e818f066e070c53c8a75031629ea1efc5a714261b6c4868081129a1b941ef84d705d60bbc1a8835714d60cdc0e182e5101211c46f88aa089af26ac38c847108fa135c5508a9d01322bc41828f1f099a2fb238cc90d1356169c54a81e10b32026425d8af1077e1c6484448ad891222b245bc8091ead22b64ce894d10ca21ec45f90910b4e22b405a86f103c21664372847d1162401c7a18ad7077e1f0c1b087b31e960e5445b4d57808a07fa067c11b019d2a662c28f76933b26744a68489213d26764a6909b216242ba4c0cd5b0752355a41ac02f015520a60ec811b211905862b68596810320a41f486db21661b6c56488350b4a168c0b086f5216a253437085990dca0c14136826903e609842ed8355010207040e18329091211ec491835d08be235427f840b122a241483d89491242418c465408183e2428c04049518dc21b6c13682690d8520d641a8161129a427a41ac48902c120a64a6909d02c1206e2c28e008ff7165427f40818b462bd42c986e10db609a40f881f31d121b1c0558e9b010220a20b0d0b5011e25340b0884f213623e42d383e9127a1ec43fd89588f631b6c56488d3121a1b8437883330e862b5c49487c30f8a0cdc3d98e2906a20d542d087b1060a07041c98eeb12a1058636d8ac902c11fee2c98ffa82c31b6c40d87fb02c20bac8594829a0f217bc25384c88ff71b6c1a083550386164c85086e508e211f43fd835d08be07cc2f78e9a8ff720d454c90791e1505863fd881b07d21b6c0b08305216505862d38a130b46078404786e11c462bc44ca882912de26ac4c083490de212e40a084d908fa1f0c4ce87b30e2607cc1ca81611d3641544d14af183c2243437086db0dca046c0c98a6b0282033c53e9089066e0d540e081c315e20c9a40dd0b10ff71b6c564808f129a1fec2d3890d10ca206c0f086e10db63d0c0c9847d117e22c42c9834120f21b0c785c61f1d351fee4a688bb0dee2194486811b011e1b6c372847d116242dc1a0835503863c2c25d8fb30ff6062c0b288b6a16f21940f0890d117e3c2c0c950b58db608fc859c26906a142c62438a0ea13b122484e50afa136121c45450ad9f9619ba855c111083d42a60178074a14f181430388b2a14b0d043b150a3803602aa507ca8f0512283a850c6e10db6384281fc5cb207d3ece8038fb308de212284ed09d109d427e2429098a13b1214421509b92aa23e4144884ea133210c499828911e1425e22684510812133250dc48908e2286a84ac32f1305424e1ab81c305cd3e960078fa4a12322fc25e8864a11f0de47e9508d852a3c8a7dbc6db15910c7637486e505d207547db831ca1171d2c2cb5073852a12f483950578a26165a7dbc6e902123eda4a6c94d0db608f45dd4087810e41f2533ca670912415a491c46f0ace253c49187431199422623889a103262a82843c52906e542166be85bd1af5420e37086db0d8641b43124ae58b0a2b92208c411094d41de83b85c10b7a2eba83bcbad0b7e2ee2208c4a50822133a583c51b15cd253636d894d20ee03d24a6c6db20ee2c1a241c38907162e62240c48308ee2a0a23fc92d125e11a449a446788ce11d424584811531119e23f894708ce253283ec57704b941c649883f4960f41f48388b06a103079405380eea0ff1f5c6cd507d8dca02e48374cc98a520daa05cc1c31991016605c814f00b141ee3038603129141e637086db0c2e1b0a838c6db20e241de1348e48a0eb3d646cd42a3955e0a8a7acc35d1eb141460e19050a0e7046c79150718dca07a407781cf0b4e1694832906f88c2366a82fc5f120bd41b637086db098a1b1a505c48508de282a835c26f064e097281fc50d207d29ee0b2816314f541a62ba839ea0cf17c472a40c9801e0044064506580a20dba4efc46d13bd418e31790469e33070478c5061889611442f78620a0bf3c84226504f8386413a82ec6e10db60ce43618f010be2070473e505b85ee279a82cc11d1371415e237894aa0ab103c25347498e9239ca829c2e505c6053c10a5051839e03ca827c1cf01e1033e19680cea09b102c22f501183820d52260c4c120211f4e0b1832d0fa541264048df0a08f3dec33c8331100a1a8a791cad90662058c791503f8a4215622d5c5af0b552c065808d76a06b102c819c45f08b605441b7435d86ba0d6422d4f2186ba17ec27f4deb860a3c841008deaa05f00bc03b50298c0e18144ee5021823e258280ec4871421406608f811d12c9180e30186051209404e33b816520231a8c805c749031d4016302860313713ffe2438a0e9d773b5c75d4ffb87ee176a0c9c11b03253fbe00c801701913f8e0ef811b0132064a7eac15305d1064e19981929c031bd430284bd15ae0ccc700499b9faa266c4bc4fd582360474525499b823e266a74fce9f09b13f1618386669f83) (ReplayFast.packedGroup 6 0xe820aac15503a9118e36f8462859f0ecc1674db38a1214142858db28ab713cc276855aa16713cc2768558a1631f5c53f8a8c8613155c37f83090cd940ee31e82e48eaf3a6c2ec41fd8eae07f258cc51d0a852c3e0f6807f0e092b0e81d8b0f21622c6413683ab158542c681d83a9161d40ee81d901715860ee458c473582521cd403450af81a22a82855c4551f19428e1f38ee09a9b20fc4208295107930e66a68c3f085a30e26a6c43f085e353284fc173022537866f0824e8efb138c3af824e858723944b1811b137502d617882950cf2181405a877d05851e0638185d8816b1e043c780b48e8302c43a0509d867239f284dc1c306ad424631d845aa113187430a84fea10716c4375507d9d36177a826c52506d505de0bb904ca0f70cfc780507189f2189a831c1e9069d41760e28adca0ab05e434783269fd33fa4545504d82e6007a734c0111cd11a1e343868b09fd18fe291863f09fd412601b81f4a053072422f500b84e23eaa005c00b0135101e0198406826703dc0995007804a00f47d84ffb8dfa0d427fcc02300cd3f2628e803d0f423f246ef8f3c9dc31bdc26c4ed78d36141c2c347eb9da213ac76b46d58c7a1baa168c62b0dca0b440fb82828d2f162c77045c58dee0fc43b78e2f0eda1f2c3f586d51c961a5c2e24fd381163fe27b3c0571ecd36e62a8854b09fd08666dc82189f8321a402f88d89f37240402e88809ecf14c41b74ba186ee2e82031c06300c220f27a3c64308c13d0e27984ed0abd3cee2fa82a89e3f0ddc5b64b7f86ee2dfa78ac95f00ba231a2f9c5f70be61baa785c63f0dd617dc2314ef38a4e085a775c6ed0cf20c646e586a29dd319e418c8dcb1ce53b7e2f685eb0dd53b2611c8e9c9d87145c3134ead8dfe37fa755c50d0ab13a6631c863709fd1fee2c687fa9d03098c7744e638c8e054a70ec63b0cc937f63808bba9b1f07e46074af18dc21bf42c98af08d831be436047e38c261f8a22cc45900aa0dc2036c63b08c101ae036800100d535ce1b58cc91abf14b43754d01959615624edd02913b532de76982830b6633224f2c01f017e012c14149db921a276c30489e4991b13d4832405186e201443ae4c75867e3922602c57907352ff637086d70bb12fde8248dfa82a7054c3eb8df114fe3d9a57cc6d70dbe199257ac5bb1a092bc62a985d895a31b8436b85dc8aa715442a58e26825b15342a98e26824f1bfc2ef4003825a000c0934acf8a4a1572550c03f0b7a1404116851b07023f5a53ac6f703ba3ab21acc35914e92a7e5f083ab1a2d2a760128ad08863141c2184a978c7e413220ac63f08292a560138ace951b191c7cd4a7f8a623d1a53dc57515e92006019880094f314346fe413d828204f2295c52b153d1b463688718878f0f1c55943878b960e1a53ac52909fd267660283b1133929ae53583b107722faa535cd6b07662fba509c3b7075e2faa4efc0e90bb5268e009801700ed268624b817a933b0ecc1d28bfc932b0f9c4e8495386ee0e241c18d8e929f10d421b842518ed1ed602587b4929b0e9c5fb46118a1600b421f8eab0c211a9633a86a49297173c07a493f8b9a03d249dc0bb01dd24962958212923f247c4a284651295247e23e8a9692231bdc76185c491ab03d457f80b920e1233e5b48d01044e3232466c5210a2215723d8c2730f61232607e842f1d1d22b670e83a507622ea23dac52b04291ec61138af88f33001c747477f87060e2c5b843878a4214342ae4385870a2dc41c68d1e870b0e141c38b768e871bdc756471993a611bc4e746d1890a277a1ebc3d714fd1a964e9848911bd19d6242848711cd16d62da8b99070a2e522dac38d070e35ea1e4c3c90b69168601f803d196d1206016843f102911fe2fd90aa88d70e241c58b7688cf119c23543d98f6a16821cac3d9072911ae23f8481151211ac5464673885a31d20c6c1d90319135e24488c688230ebc1d28d7284a7094c0b6833b0651103e33c816320161a921efcad70f320c620c5c18b09990efe0b98410877b13342284365881e133a1b0c51308510b3e1d58d5e821f12e426c40b5859e06e418b4087898a1b02040c79701aa1d1c373401d83c60d82004c6db1592002200dce63076e043a004c99d001202042c9834104de07cc37090a50b4e16942d18de3003a41f4043801b099241e427f401d8db60d041aa81c106a20c142c9905d016a39f400e82aa86c3026425d8ec8816b164c2d285a30dc20cf40f98e89016a13fa043c0810b261b840f98e8904de420c04385ef094d02d636d86e10d8e41e42f88f15099100264ce83df016a135c38c83e90de2078c2d385b70012232446180b30b4e23242cc86e508de11ec46688cb11aa13641df87c306c21ecc7a58395119d002637881e30db6086c37085990dca12f456b87c70f861dfc3d987b10c0a0ccc3a18787115a02cc1df83bd0726002417582f106a20d5c19b81c10386249448882e51012129a004c4bd06662b5c3e287f71ce619d433986d11c021bc42378e99090a146c2808fd30fb21c1c274800906c922b637086db123e24ec19b817906a20c9c1758e808f632b5c3e38785097a1bc40f186db0dc2166437289031dbe02cc1df88ff06c20cdc1a8835505d60c140e081c311fa0c9c1498e070292118c4834719933a169c4a683e911a623e449e8e850f61135e05a81e3133a)))) (q (q (ReplayFast.packedGroup 6 0x149c16e85111d2506e60b480810df6164c759818f89ea13bc2af416981021bec2c98eb3037a05a41418239016905a60408eed01763c22040c081109e063c4ac81bd01760a04123890d050607a476e8929065e05a446984bd15ae0c640b183d50f2e03c43a3808f0dcd05a60f48827067e31d4840834f0dba08dc18682db03aa05a4400418f8102213c48681bd01760a0c0f489590f861e3c0c788d303723b7419f8c75210224a41a786dd065e172411b8e3a837319c433c8242831f1f0c3c781bd0102213c05d8281048e256418c81f88103256437881e31db624a433c80810f861f143c78e290fee06e446984bd0662058c56c818f1ec21a8a0dccedb125219e40de81b7067e39c44aa82eb121a0a2c19788e71bd6246c14a81b881033b6c0de829f11a606dc4aa890d051602044738deb12350a7e0f189590de212f456b8e4b07aa03544aa879f0b02203a040c9591db624a419782950102234c0db895504a712e47254081897a2b5c0b1808115b106e63e387c30f0a1e3c18b83150372091c16581f704fd092e25f87d2849313bc2cb424384a624a20dec24312b206f41a184bb11a5090e7db88d30b5225542d9893d07ba3b6c4948e37121907e676d8928837b06f41a188d2837b16a44aa874b109e3b6c494890d02c60cb47428ece836f079c83d40df88a22b3422640d981b206dc06f4121868e05043a640d787ce2b92030c6010b061a82006c121128a06f44708147128e0a7c465800d108e076c411809907d212ec1248f01036a071c48281f900c2090c4a484cf0de22b5c3e483331a0e360400e8dd5045a06ec06b42438e022bc42c98e131d1218643ab4061828e251c482829f119612ec0de88e10242251400688471046196c2a8854b0b9e01e44968e4500c225242678333172d07e60a3894702422514006884707d209240da8905053e01ec4658099037a23840fc8661048624b40308bb1172a0b0459e41f9824225140de88e1028e251c380800d108e0a7c46585df0bb616a42d3859311e624e44a482851b6906f60a389470e020034423830b06a20fa41244121853e232c006884703b60fc437b8249037a07e4770808f1df223cc4828edb12420a7c465832d0dee0482124c29f11960d0419b8949120a38dc49041f9801a211c1f8829f1196076c0de8ee109361f144798e291db624840b186e7065a24120dec29f217906d63818350828f192424841438d0a1d8a00ec3e90039048614f88cb02c6003442383f1003902d61a08ffa801b0a7c46581e9001a251c3a589490da602d41a78add065625143018abc816b04843a58949001a251c14f88cb060a241448a8333016a248419b8745027e2512090c121001a251c3a589490dda1b4c4708147128a1c0c09f8bbb06560cdc17589050c060c3449086791ce6202c3fe853f028619520a3c8e1024223cc00689470a760a1c09088f30b3e1d2c4a486d3053e232c1f38a74828718ac31681531281048600689470e96252437686d3037a091c14f88cb017639ec58282811db62414301859912420ccc05a9047122a18b44a08f670fad00363b689051ebe238438081bd048e07a414f88cb10421b4c1998e49066e38841ab8921122a0bac0b18679052a0c5c3c9878f0f0a201440689451d9a23cc12481f904960b3416586cd0c6218cc0da81470286201c3a98f2302420032406c6ef15311e563818bba837b1e54195874b12921b4c0de81e9053e232c19b8e211242241477489468f2b1e54479874b129206f40f4829f119604fc4a28e21069e251c18289050c46180c4708333050e34323cac74b12921b4c0de81e9053e232c4828e210666251c3018eeb1db6248229fc53f125906f60de876d8e9625220dec1e9053e232c0de89450eda0cac198835512421c043a2476d837a25143b686d30dde20343808e49066e1e52406c1bd128a1db436986ef0e8a1e5654c89208e8b251c14f88cb0e8a1f0c79a4745866e3b6c479859f03d20d5448a862f0dde1a4c1a3829f0fa219dc4a184cf0e891db614f88cb101a1f2c79a46d3853e130c46542798a0a0e347e641bd8e062eec175813f0656245414f88cb066e24844828319016a0a543c98795128e1e143b68f5f11c206f4479893b07aa38da0dec1f905960b340de86d304f124ee2d480bb05061c0c2ef8e671c490a7e14f89470b8b1c04564429f83ce0cfc1a189490b8a211c72480a7069e0a7c1828905122a3c44490816d1b7e06b408281f1026d0a7e0f3833f1e0225142e28847127623cc1a78e490686238414380a70c92252448286230c060c34686832f124205b46df81ad053e00e409b493b83ce0cfc1a78e490db6029c78089450c920d0c4a480bb12763b6c14189050c46180c4908237065e23842b0853b1b1117160f3833f1e02251432483431292171476d8921201e238414589050c46180c1978d0ca01f37ac48a89051e230cbc05a45c595921b5c0f3833f069e3c044a286490686252447983490b3e0a248078305120a188c30189151a1a18bc19785c512423c4413a500f83ce0cfc780894511e60a242cf83431292238429d84b9201d42f625d88ca8e570a2c0fc80b10b3e09dc39580dca1771b8437486db1596386a85cc3070c7a19b2802c4f309f20ab48294daba00a26f2603cdab181a0ec46034dab87660ee46d550b787660ee46d450b58ae2) (q (ReplayFast.packedGroup 6 0x2b1e26884d51c660ed41db8ac69e7318e431b86e50d2e17e259ec49916793cde0f0811b097a3ce479b508794fe1f5a3b6c511210d141e2f385070d3615a430787f50ebe1de43b644298a1e1984214477b8f4e1e8c3f4870b0ef542f631d8668a0e7076483940db83c6036a85cc6f70b8d126e25d849aa16f102422e50af8a1e189a558c0551561426e062801e898319e42605089815202846e94e7d8d7a17bc7d78e7ca10f08fc71e50858002001c094507d8dca1b6c3334fb18a4e143c32e8def1dbe15ec27f45498be2145c58882a9002608040fa45478a92136c2a34d5f804a3ec2400c5291abd0d761ae88008ae70d742b9494186ba25023fdc35d0ff5383e1ae8e0e9e5b0d7479644bf86ba12fa318c35d0c6141ee1ae90888d0f0d74343463f86ba18fa3abc35d0ead05de1ae8176a0e30d7483e49e586ba2792051c35d014504b61ae812c8aa70d742a94e9986ba3a62771c35d1dc536e61ae8db88d2f0d7434b470f86ba1c3a2d5c35d0b553dd61ae8f748c530d743144f6986ba3da2574c35d15d139ae1ae8e6a948b0d745224e9b86ba3a6a736c35d1cd91b2e1ae86ca8ed70d743b54e4586ba3912713c35d1c4d37461ae8dd09ba70d746e9401f86ba007a27fc35d09fd159e2b3890ca0bf17dc24a8420a08f0d746f7857b211140d637085dea04b13bc8124fc984463f22269c4d31dbd021e3418086a02718dc8094e258e0238926ffc7031bfd1fae11987ea8fc718dc3f140bf86ba02fa491c6f51245103e198840e9d3f077474f502589ea417a09ec1ef02790a8e32082a2a02713d481a419383b2064a7f1c3e91fc53ee61c08fb8957b12e455e4ca99cf632a2808c1c305d1403e1858f5c8983058c26041b383ce06ca718c6db1c61402613e86db038a0d5a7f8ccf10622333a7f2c2e305c21b6484d415f83be01740af4ecf8646070476783249893109421b8c48960b0c2c03c4905920a2c12541c5cd0baa3b7a52ec02d14b929b631c853281fb00b407e8a5da04a0d7a0a4ca8514da2a2c541814914b92e7e1c58383173d1a361ae86890d1a36e27eac5a7024d3f1e25384a10d06133a68ccbdb077234627e1c50d0b2d3ede1ae86150c3a2ba2750c50b06bd386618580b497ff1b843624afd8c7a0b9a419cd6117d920c67389063015520be5ff8afc8ea320cc6bb83a71b051b8e28286e30a361d42413c5a70bb1209637e8bba903f0be417f890c89fb14f41f68e1889f70cc475044f189620774378901282d31bf40b4435d89e213ec1ae881f091220c227dc48706ba121441344f780ba1caa278c4f108e211b440f44f189fa13c427d84f7104a121c417449b8132126a7d1c63d0cd107360e686ea9f3b18f41714f778cd624327b0c7011c911cb639683f11ddd3d7638083509e6b08d410b4f09889a1af422543098c7a0c22782c6df0dae19a26abc51f1aad3be636f86c29ddb24f4775cac90e020c322a0c1df00ba150216ec2dd042d3ba60f38f5a9dbb0ea46c84ecf8dae0d52762c1c51d153a4e2d483f70f3d3a3637e8339202239f2304c24707bd1306091860909813a161988f769ce7026434e435d8c760d72733c2411d81395e2d383cc8f5f031c3d74e3b9622202408681349c4b0c1c1a84e13860e18f417281c31c41383e27584f50a961d5a705cdcf1e5526561f089949b7f236424389b6928b25142438a868d6f1adc35786ea9b6b24342428ef08317062c2674d8983d2388243bc28710ed36161e08ffc9a1b17cc20f464785ce14b43238f9c9817257c71b89c4980b02f41f980f0976312f40ee8e0a967b127422749b1809a3b122b6c56d0ade1baa46bc9b10912235a585c8d7051220e23e9c7d306a92bc62758fc695cb144c2f78626954f26e414588828ae739ac27f857305012a664cd88d10246242a53ac6a90d5e11424a3cf2b20d2251a4fdc4ed1f8525660888df09293071436d8280928f378c13f41f9829a07e24a1c66d0df2189a4a0c6130c3213fa49ec33f1ce124ee1f4888692730fc471b49298e0242e2490c2ef13f524566e78282920b3cac6f145bb8b764212438c9b1051221c245bc6fd1fe1208e35e8ec2904310dc21a8c82901f09cc2b48aa7000a093a405c23d1f01201685b8c0b216e0ec460148018dfe41f21dfc3bf099906a622381a88c6313e431847d3838a0a0a3dfc0bd016e0e7a3cbc5a900111e4e36c86e50bbd1db61888fe504a11ae635c8f988ea71ae482b4747891223623a2c5a7210d1b9e31d866c8da710d469146cd81760a0a353c03300e91a8605e85a707e61d720fcc63b08bd05960b281f88ce3077425884d880073a3400146338c8e3f52318c2571cd9052619782951c1e3d740a446038a3a4022300c03d04463e8a166c4410599172611980331615166601190ae8b0715e424c83a08a7f0f047b344bf8aa23a62247cfd31cf60e72042c085078a0e721eec4f509de156218bc49918090c5610b8e77009e0a0216dc3c106dd0b362f78493083d0a7e21f8d8484870ccc30286a68323058c1988190846f22dc6fd41f983ba12c477087bf091d071e2769070837b395c310416986820d52040c1bd02d22554040884f06863b6c4698929121a3a140b1832d09763b3a0dec74b010106e62698f0482d302041a08169038e3c020b4c1b902d2020437d85931d6606f44138341016a3c0418681c50506) (ReplayFast.packedGroup 6 0x39028b2c6ff1c1d044e2f78112a2c73a6489186a90dd545868238214a2bf0c7c501515d8d061baa8adc6e10d8d44a636f9128a2b317c474d51579cfe084a843d0870c6545560e4808d1ba144de6e8801f03aa0434174435d8dfe1e4c1ae85130ccd3b7e1c88b6c9b633b7c7a384fe9acf190c2994a13829a44da20bca131ace0ecc5f64135882e04d23dac5a90f6926964a086c28d4310f46d844ab8956269202aca8d05ce3b8c02a80830d420dca8a9c8e10216113218ec4ef06393f5e1138fd6a2a3397483a514f875232e28a6c5170cc92c0e1dc8b02939f237c23889cea297366c83f8f670c654526134813ea28f34245b58227191d451682f844ca287250458f44d789ae26425edc3b3074a2f6a8a0c48914c108ee11d89dea27f3d9c837513da27a0acc15f8c36a27b31cc1588d4aa27717d46dc5033a066073c3ae50c98c8a0b926f4c1cf1bd20a0a471d0c911c5214e429805f12bd416e32282e89447079c56e4921a0b6288c17e89209447288c47c51398afe13fa89bc40d08b90d961b284cc9c372b2c70d513583d2235280cd0191186048c47549199232255c4aa8f11124d44ce2878e830c4144c621b8c7ca25f3a0c2f9844ca19b17bc866512d8dca1b6c334512b92b237ea881c5251e8d36de6db9102a25315fc31f512787160e0c5d7512587160e0c5c651239d3219925fcc3a517f1028e04e80a294470bc44764a0792de288c1ef8a06a2432a346cd511f8df61762541c5131506189a88ece831e7d446e23e8838a2331b6483742df85be431a81ac6d72069445e7418e549f8b1c047e242df85be0b6412242199cfe086288ac0eb01c60752889c6450dd54446027821693cb00544f2510f91be11f44e6510d877e007a885c6eb050619142978216a21316a437f8e990dd5441e73f82169b6310fc6d8442b887a10aa748c42b087e3a42882c56f22071a2427f5101889212424f2c00f13c943fe87f8a92837306e432184fea1ff122449b50fd88e2003287dc2bf121943e648e8f1112253d4e486890f1ea628c287bc10b083931ae1d58c6a97872f241d48bc291631224458436f90020dba322c6450c8213fa2d8c5b10b5a41ec58f50f58af21baa778cef11219429e32c865f0dd52a6685388829337266c54c800ca0cb41941414d6f86ee0e246b74bf1804e14145f850f3869e0d440e28efe95ef2bfc57b50f19bc6267283ed07d0bf143be275821685bb14bc16e50ed8bea0b7c2b684fe9f8f3f1c26450eb8df21b0a4f2c01713c9113e2278490833306840cc81d4958710dc0ac8a9d14ba1eac0038ac28823104487550c1952a192c86087a28ef70e343bd42a5854a13fa875cd79074e35c2874ce991c19439e37e87d2a1cb1ac4741477b8c9610d43bd8a94a1c73a0c27f50e19152122442150df8026431a86ec1e901e13f5e01e851d1fad436e723866b0a263a6286cc105003d435e86b90d9107a048c41b50d9823a047c42b50d7908e220c08d885ea1a32c44154814b21a14356343849ea0b7243482d88ea894705dc25150d38db21b942ee50d195fa0b9c2918558a19f374c22e50cd8c7640ca865d07b1e694326236847111bd431e2fa82aa893f15e41d141cd893e0732862c68d0dd5430e3818aca82eb05d40b8801ea1831c2c2a350bf8a1a3e62841c3f31bd90f661ec8ad6a0971434567431b86362022752c3c11d49411e029804f03a9044608885fb1fd53ae601f822f07023ae26edc5031bb53ae60ab802500d139462858eb895d708b428e8aea85370ae414d479d887e1e747288ea09def11840368ef68ce7117c0a68136885719cc215843b18ed19ce3398c7ca0571a1419c86c49f8b18f47e25017873e0e742bc84a28ed71dac7e14ae5888a2b92558c30b036907460e88ab09f6307447d8480183a22002541c1d11505400e0e890469e77074479d456d83a215b2686c1d11a191ade0e886b682ab07440aa4f0b83a2420a76fc1d11e15280e0e88a029a03074468045f383a217ca741c1d11dbd35ce0e88d728433074410c46d583a21b5209cc1d102712b2e0e88aca94f3074453c45f583a217d2085c1d102151fce0e887f28f8307443e04e7f83a239fa722c1d11d051b2e0e886ca9c8307447204e0d83a239126f7c1d11bdd37de0e88df69b6f074470645e183a21782470c1d11b6d1bae0e886ea83ab07440ea446588ca11f423889d688cb238423288e29e6b3a643344f2783a206542f04ea983a22ac41b7404b809608ec76a4e4388da121c4834e3989ea13bc2ae492f88ca11f449748638a16218a6abc50b1d1d2b0e3908d5e8d33179434c46dd89ea18920e8c1d1205513462de828e83a3074456186dd09a22b241a084cc9627140c563c221158d2c367218d5695df08e48014ac7871a2bac3e64ac5801e07d255fce391abd2ab60078f26888f00e42238f1690c70ae475448038a2208d471e471f8a4e3cd2374c15b1d1d13560188130895f149c2ae445585aa0c32001c02d00050e6e22a880283a7219c257886283a3074c1d381d083a7405c56341d183a213541d7904a83a32c3437486dd0bbe0e9c26a84d1217e0e6c5778b0d158a074c2db83b70a0a2afc1fb80cb01d22ab41c68027045a150c3ee871f00ce00f401f81d0961b0e9c26a84d1217e0e6c1da8b13075e174c58650bfa17e13cc27c8696a17f2b1c1da83a71625))) (q (ReplayFast.packedGroup 6 0xed41db8be297bf34ac1dc8bde9a33037c22684f9072e10825f8cbf11a3136c62198437185915d62ba85791c82156a6d7c25f21e52c2e58588e49b2317c43134d81925a28fc08d898a97f31bf48ae449d8aea43d2225c49d08952f6e05e90dc956b40dc4964aa7a0d22f6a24fc49f156a1b5220dc4930835292e5538a4a93e72fe46c941c7838e415a4f1c6d5220d26ee1c183891a3d26b603c80331346278a43ac875137621a414489ac90eb21d4142828b13e521d6443828710e91fae380863d0fd534562bd8577214d341e17c800c902f0bd447e465f8cbe205a367c6cf1b6132e625d899299532b0c7e14aa39d8e2a8c21e8dae980b1be43624c01928e28725fcc3ab18052fc61d483ab17c51f8e3f187fa894b05dc252808d22192f6e1ad86ea979f41a41cf839d0d16429a5cbce0b1e512c6e5e783ab1971107620e894e95ff41a4568c5830dd52b0e27984ed0ab915f62be8fba943b3f4c82a8fba829b118422d814d0599278e7b490dc8afb41542be4997a28a3902465c6f922c522ee4cb8471119521c643888bb050e0a2c43d48bb94420a1445d487190e2278a4efc5ab07a125667358282927f1914771424989f20922491ca7f0a6232a2237c46f0c0a287240bc6590ada41ea3f5c30721251f060e181ac8f6b0e2c561437986f22fc23cec38921811e5637f90c48a0f0adc28344c1865e130207ec42f01f91e4e016879c8ed715bc3b54757888239f2318c4ed0c611d5627c9024861300e418446f38dfa40aa376c489124507f60f581fc80c31bcc03042438dda090a2fcc2270ea90a965ed8d1507562f720b8c1710549113e2198435226109962268451098e108209fc04b00f1044e6bf843f18ad01662f881128097012c6c4879480ab3b540078818809704fc025805900aa1e541328ecd210e366a1f9c3b51a39052e6e882e480971e540258059029603d2025c0590f2a052c02a804b00b21e54827879305d21ed477342a1841636441d58c0084170ebc5fc404b809603d41f9879500b2452a025c04b07e62c6c83f87948097012c15085d11591012e15085910b16413c02c87950416012c82d420b8542174402a85cb0b22162c2c9879504163a8c05d820d221613fc2f685f70d0e133488042a180aa1e54827805921a60ba43da879e80b31e5402c9179089e015437f863d0bf20a848a687568bf318f42fc801322d917e631e8b110cc9113e227879500b218f437f80550b9e43143f5444fa2f201542ed8819140a3b92184d04109de07d202cc0590b4e45e41f9879e82a7054c5f183b117b9054e1d983b91a4101660a9879500b245aa0a9c7950612027c0528dd100b245e47b685f880b301643ca8309013e02946e88055089e054c88a444f8e06392419b880900b21d2c21481e90612029c05290450f82027c8bc8ad101e61e7c7b49069077e113a3e0c795013e02946e8805501ce03840ea8153831e3e2c09f4059861245e44ef879505aa0b6404f80a50bb6038c075913700b22ff475180550e0639246b9833702a50c7600a821486131e5418e830922410c768bc80550e06392419b87c1063a173c3f5ca030026206218ed1790f2a0b5402a870303d239243e082d70bb2169418e8aff1d5241fa18ec0e5063a3b423e0c0f5140a176a347c6ff0b9644ea2fcc30905cd15365cb8d07045a3602151c4cf099a125c22640558f2a0c1402a423b9be2366a0a5c3f3229501563ca80550b1616440a580a5013e0a8c34b864504123b8a0a5c79500aa08ec119814a86133d9c83f414b8b22162c11d864500e20b9c1718ee304c607240e181cf0296413c0468c050baa173480a86eb0d1e280a11dc5910b1603d405c893f0c8a175486482e7041243b202ac7950612029404f805501d208ec8698ee280ab0c243ca854d0aae01522a6c0a5013e37442ed82451eda445410382e5021a291202ac7950612029404f8dd10a9a46041f9881721a6015455782e51da6256452243098f2a0c242fc879520fa366c3f58a8c8bf31e5405c913f0aae40ec3e085f90b46383a89fc0f507e602e48c182451eda44fa8c1c0f507e646063ca916ba2d641fa784c33d10123c228bfc5f308bd1f062ab85930f811efe2ab8f391c8d1e563df8794854b0a94194514fa29e330a8bdc6ff0cd1383e7b686ff1c1e199c83d85f11d85437e86f81f4a2e31bfc333516f8b16436a8a8c8cf0d49452601e851d051d2d2e1dc8b90919f2d2c467508380ee01348a8494b92e645bc4c84415854e105415447bf929608fc3df494b827e09a43df894b210609ac8b8508386161efa4a5c23d0f7f1d2c3df46558dda181432a47bfa2921efa2fec6870bf91efe18687bf0aa21bfc8bc8e0f210606dc8bd894b1c821a1c1ad917d899a006a8bdca050f7f0c3437f91791c1e3db42ec86650b46392419f907b099e202c70187bf003545e6135813ea2ef187c74d42a584b60a9419351759ba6117a8b9ce9b227145c638181e91b3603d41f980ef03e207cc7b484150ead3a262a986611d11450e37d8e0f0bb2168c8a1516f9306264c788897c952726445498e3714e12ca65d48b2907522cba5d4c3b907562ea28a2d14508a134360858d0ca2db45340fa4bf987662fe2096c12d0dd541f61008ea28f831bec7b68e0f20fa1f044a0516b9ece1494546836aa2d303b407281d4837306e437551678aa6) (q (ReplayFast.packedGroup 6 0x3fca219c4331459273649689cd00ba228a536c6d9140517de6e784610db21b3a23fd00d08fe17da516c435084a36b22fbc325064617dc7d7429f853e316a2e1c53b0b85288e6d1842d1b4d285623f900d10111d061a4874094272f041d58c548ff7185c35488010ff5280e36f86e5037124ee1f3893a93b70eac1dc8d9c9347012c413c8270bb5129e34384a69257276c6d5890c904f209c1fb43a18742356248bc02d004e2ce2483c105140503168268371002a031485a875c8d233a6c2ee464586421a4231fc6ff0f2a280a31bcd71075235f217eca8112560bf451e463196b209cc5b2408b811630022abc2730bf10b8e5a58b2485c30b8c1708645039e15c48aa44ab89560edc1dc8d6c89572fbc1da8bec88eb04bc0ca81d1003d11be0f181dd106d0bc617884ab08dd115e8b786ff0b9614342a5858b097e432c23a866881bf037c0c5c26b0369037e38180df1582012c12285570922366c56e81c3152e3a6c2ee8a23036a0d0412f913307ee062c7308a13081a0f04894845e831741840c58456896b231c87f8e3712390da61b4801e81bf037c7b68e47096a366c40f852f8e063aca25ac0df1eda391c29789a3096914be06f8f6d1c8e4542269c6170c3e13fa054c0a901423b8a236d10309fe18fc8bf43a1876a356a18ac9bd12ba0f7c4da40df81be0e8437f83150b9e134c78286690daa18ec17688e3122e11b2269c3a1062a173c32b855122ca1bfc6f784751c1a29f434390cb093a24f48be4315874215448b286ff21a617746f686690b46134c8658cc9173e24ba06fc3a122ca037c31885cf062a14ba318c55122ca1bfc75690d30bba39dc82991590cd114be37f8f050cd21b5425f8a6d04250c562e7804b0dfe195c7d88e830f2a0c546dc852f0af339ec1fb44d3a2ca1bfc2ee8ded219a3a6a06fc3a10dfe037c471863b0cd22a346df855122ca15e41ea85cf09a61e546dc82a90c6218dc05a893d094918de4df89af138a0a546778c9f135a09cc66a4579a2ca1bfc89285dd221e168c86540df8742154471e8819001e00440098a150aa2459437f81b504be2ad42e785790cd218ec31b837101be241c49745798aa21bfc23a8def219615e41d48a2c956b2b740e191650dfe434c3cf91251bda19a42d18ab321963bdc49743a187420bee17d81b4874338b4288855f0a4a148c40c80111e8612443528d9b142a3d2c1d483a114590bc6178846e94fb00dc40c4a6d84ae0c52516ccfb194e087c5c548338fae20ca50acb911956087c681492f925e2ad2028c0512099281e23d890c82f7005c0bd46918af61a424e7c04b0ac10b9e7b382e69387012c1fb46378dbe18dc8b949ada00611d2296c3d1018a3b5222bd0b709990dae56584fe85cf2a341b58ab70a5a0b9a17fc3e910d90bde17b88de85e70bcc17f8a6085ef26fc17b89d283171134228845703150c5629383149347417409d48e3939e121c47142f592260bd449a49a1802a005c4d081d082f700540bd9046929b1914171491f87762c2248dc02700c9239e013802d166d20ce6f3846085e320cc47382f111b520ce17e89c28a5f3b5400b900488eb197432b8e0d1d0642ba176c83308ea0bb417c891288bb37c46e7845b08ba14bc6f3490787160ddc5c4481fa162084453f821302a23d1a17dcd9b0d4a36d425a881f05da0bec48d907f1bf637c45468f67063639ea23ac8df05de26fa236c47508da241a23ac47505e628b248bc2f905da244c23689169067289c48082f3136d1fce08482ac8fc70aac70381f8896b366c3528db5216212ae40f82fb1c150a86196833314f9082e25b84b50955066e105819b054115b62b68fc28f831f8c29488ca83370edc4a6410d83921f02073c1a303360752017c02f00f204341348f60805f01e408680e7205e01340178e5d0fe60d5c40bc6d920e91fce086902f009a2f0a3b9cd051a4633c466785071a411b362758eb488df2434237890d13660bdc46c469d927a02aa26ac6d906a110ae0c3869c881730ac1608d22821b1354086426591c204da09fc42b1d2104367c08a050ee6102c13289ad00f203b4072810d027e2be458f87010cca391431b863b0d9a43dc4a78465123e0a1c006847114291dce2058d8900f1102e1328490851b1dcc14642659f022814132840b0cd51b465238a3307be25ca252c487089729b4460440b84ca1c0403c8d89135a03944d8813f1cba268c1fa8a050816129430e8615089616ac1e944a5963e34641e9440b8c76424470e8e7d081618742d544979ac220cc1d38be888df0bfc40b42659b3639741328079136200cc7ac86d91775099618689ad027e01e407680e5021a26c41ea87d70066406c768880b0e9613bc22684510216417c2108497092609948b487f3094a3744123825904aa0c343eb85670da2299c143882f08de281a5e1d07f061929b646c88dd1c6e23a2527cbc314830ee46354885907a11c44424659921611c452744d5934613544d6807901da00c403b87f3032e0d5436c87012105123e4808471148107360e68d0c81bf113422880df092640c2086d01b135a01e407680331da201dc276848f0fe50426086810903a9123e5f8808917bd112e30e86150cb22f3c24e85ab20f6429c5368f7d0f5e123c2c1844a9cfb01b47a581cf07a6383e24e83a09c170bb448d49c3903e0bbc4e14bdf97be) (ReplayFast.packedGroup 6 0xa8c1ea91151ba6159a1ded00d014e0ef2268c0eb01c6108c06591530906291401d84d08c8b09a434a45f58bea19143754cc5965205645274709807e1c22654c273008a37820fec273008a07f2617c51d03fd1ade7af8490870f1584561850d070e32a474c86b68b43168448d46c38db61b843614af58b762bd24a1c9430cd50dc64008370981700f448d4629985e18a4599401f80ae007a36ec4eb0db92ee60618b888e4f1c9c0924b99977208845ac4b5f98162de2268ccc509a23f3413c85091b0d13465a68b9916be2e6c28e84d099d7141c5c04c8f96d6323c01e8cc499ab2ef41608b42998b2dac13c8d08997f34bc5dc821f198d32de1c18f89173d329e3678f8908d5322e25c8c8a9237246c0138fd0960726c44a94b0196062c02650c7c1136d265e330899691ab012c46a4c8b897625ea1bfcb7706fe344234ac04b226916e62dc869498cf34cc67b8793186131866458c9b193a141c6424c2d802220623ebc9a106e510863eb84209823089c6984c0b96ba2dac5bd850716cd2d566bc8da71b4a35242838cea8d8b1b14116822116a9301628e8f6a881b0064206917497ff08047954be9985a33cc15c8d2c978f0adc1608c108943405c2504bb5832e04c23a2ce8b222209fa0a7c6e50c660ba40a78744971f089c64a4b5b9646089c5e64b4b88e22942589c437185517f668e8ceb0bfa32fa584cda106bd0b4e0a082d29437141450d4a53897212b452948d39732087c65946cb9e9e234a299c6eb0a661a1a2fec2730d5d04be09786ca86cb13341b285fc958f16348744ac188fa230254bc4ad09722a6a53ac21f14e9286e0138a1a901f088440743d787c20f5a4d2c04b211513f636b89a482e71bdc27e413582e604d2549c5af158122de19c88b68e5b1bdc39642df8db20b7a546c5f121a12a061998f3694eb16f48a4435d86ba176a533c1c11e4d286e28e8ac68dd310dc37449a58dc2457a4ccc6f91349082e10589989417446c437494986a225241a74a0386a20d3c36d8f7093e7372c56c41c98392073c546487d924228bc144887c88df0784237464189ea190482940bf817e274e735828093573fc468247fb897639ca0b5d1751ba61fea09cc0390271042608482a6811b05ac0464977895a12ec4bb4629844e303a108cdcf0f5e0842101c2030c51261e7f584f51fe522f64408a43051227aa253c3e707d222f20bbc177094d095612a856e8ff71b64501476b8d5e3ecc1448a668de708f40174113822600bc11e811384da44d408946ed86da3eaa367c38b1e3d15b6485883d051223aa089c1130ada0ffc11f8b4a8cff32ac85a436d9cf619fa061ccb70186031c1b646899d9e0ca434482aa8d8b2ed410f8cc48cff31847b384eb171d15b608983ff070511d60ce847489ef09f4718827e822713dc089856d09ee19fc08946af9436282c47c45678ace1bb4150467fa1663f0a2b6c6630cb615b227bc6fd02261fec27b86a91c3513de08983410ff61abc3b586fd1e1e2c2436286f30fa619fc2b0830705520ffc36784f70eda0d623b5c50d1d2a1dac3308c048d5f1fec37e81130a1a1abc4b147fb82260c2c4c383410dfa0d540e187fb06821bf42c68a8109a612424c3c6fd0d5e14346804963959615723fdc5250a4641ba358c6a90d6234023e0cc0b13a9044e1358112896b3bc425a8489152515ce24488c48adf02fc13e43bf9926347c1138b7086b32ffc62b8d7f057234e2150c2a113560cbc4c342498516258a0e3c221045a2d6a0cdcbc7185905c64ea89d3136e38044af4113822609b489a4161891223fa089c359038e0d641248af10d9e0ffc2c0819b1c4a1c041858ac906aa0714811826d0a2a05c40fa816121be15cc539802109ee084c61b8d7f02261f020cdc19b06b21b3c1ff826d0a2a098c7cc83bf061a41fc352859518cd0efe2488423060a08c45f48b1b13e60a9428e8db517fe2e546bf89171625066e1ff835909222bc413685150b2e3e640b0856f0336110c6cd83bf15921b64819845e877f0efc73047c19942315a367c3e71b7516566308a7e86b31bf41aa81c30b1a16541ac87c10ff6186c3678d9a8f8316342ca84910f8201b44974359868616342ca86fd224612441aa81c3152e29d41ac4a97a246329c2218a031b350d666cd8a970d9e0d640dc4c6796360a9411089f2978b2f141d58c6699430ae4750850b194234ec5758b7c82e3098c28a91051d9e05c4155496392da0a144b14cab802207d25e3cb3f01a22f1a653c4510892327e0838e60971339ec7e987ae87af0f9c1eb42a385461142337c0350cde41140818322838f09245788b89038d040633790ad0202040c88a4c8d9da637c47d54c6b983e317459c87b11829318673d8f671cda323413e4c3797b20ecc6824c01846238d25ffcbff186e0b046a54bff856a0adc6394bef887a3182205c40b1a092fb65f68ecb1a392fb61db83af17b91c5638a8ada835b072c0e281ac97d30d84703844c979f02fc140438387120e0c1c58bac9713197c79f4a739ef229cc84a899294e70ccc1968a729697412c5cf421194fe0844492804f07a52c9625e88be8183030484d4b098db62ffa560c3671acd13de4f589011486220451389b703bf077c27b4a039406117a55bcd4707562f9a55ac5230d6d2a360468dd29503165471386c4945b37441744017802e))))) (q (q (q (ReplayFast.packedGroup 6 0x34c21adc5110dba4122189c2691e0642b20b6ca2d05d2029405c41398382072c0b6813885e3144c35486b081e702ec079410382062ed216cc15918150b260ba8e74851b0a34810895c851b046c82c4239800a00ec1278271042906fe36c82d9218d068638083071f4503161f488a280a31b742e985d10b9614342c581a10dbe031429286970d0e17cc33f8050818b03142c581a104d6174c2c585d10b96143478081c3038a11b41e88d9b036a06dc36f858b0b26174c286854b0d1a36e4347866106b629cc1b28410818b174c02581bf136203120dfc079173d06862e8850d1bee2b2c25f855e80a31494028903308d9031629285d30ba2172c28686dd0abe068406f826b0b163c0472081c30d0e11b406241a18a1a098c2ca4067837e339c0338b61034208f40fdc26b20c506fe0338b6107620ee466f80e917a90686033802f16c1019e06581a1190e00f41c5828d004e06fc672851d044e141403387170e42377c3ef8adb0a8a0b14324830d05e2336a0dfc28d03f633740d08c87009629f46ec8bd5184208e466d8113037d08e61118238851b0a3411f81fb20c50a360d0805b19ca09140d08c870716012c0658ccd004e14147eb85bd0226339a0d2c43f1ca106861468c21034209ac67383b10772337c0d28bd4834306841189062851b068411a8ce5071a08c466d821b0196055c03587210f561f34211842f087a10fc6708ce319d217bc41190628343068466e81fb84d209ac5ea81bf8772339a0d0c1a103f606fa11cc157057623620fdc32b0096044c13741a183f600dc0538f7f19d201ec610843f034107ee211826d19ce142405381a118423b0480f8ce919ae1a6c2f382b70c1e1fe43d48a94834309b46738037037e068466b8017209106fe1959062834303ec15a8509083233a434d85e71d4e183a0a2c235095d04ce335851881a7400411c8e7b1da903363308560812f158474e80de808b0e2c3004043807e0dec7fc4041808209ac1348d0c8083068469b804117ce098467c8cd90086354c53e8235194a09cc7ae89491fca2482021c1a11a6e01045f38cf904da35542de81b5069e3d741a881c30db20b9451740419a7e2bec0998b85140a354c02080cb0086086c1198cf9194a035406980cd0a3a0ee404b80931aaa098c1d58cd904e60e240c08d431f2201146f98b0903fa1d6c3ac81450ad61eb46ee8363049a0c4c3db4181809a1a9a021d01b008501060998b85140a354c0d08d37008208ac67c404182662e145028d53008206fc1198cf9194a1474146818119b106fe099802f170901060998b85140a354c1c48cf900820606131804387723552020c001000a04cc5c28a051aa6023c69f81a11a6e2bec66c826f203608cc6528fd904e6147402180410ee21dd43bb875f1bbe1ca43ef824f049a07ec04d8e6f0cf615ac18982c9030219440df4133811e34fc0d08d37077235541318cf919b20344114807f0bf207c43be8ca5046a354c1c68133007e350c7698dfb0dd904ce03f80231ff21c5c38d87210e4a1eac04d817d030630fc3e68b0f084604ca3bec229007a3f64139828d0efa1dc22fcc515034234dc71e8c3f156e0aec2b889a510d1015611a80548343068467c8cf3170a17e46a9822d04da2f9c01180d1071a14144ec8231194a33bc7eb49d98226012c43645f9834209b45f381130ba60ecc6a541a18de62e141c58d5503420ee41d883b517ce352c0808d50834335540d08d3f04d234020d0cd0d006e0b0c0d08d52858708fc40c41a19a1a30fc3798b851aaa0684025809d014e33e411685bd058506866aa85091a1a1bcc5c281a10462329467c85bd0bf209841398cd8834300dc195904909da33e411685bd076a0ea46a88d4701063e7c70b80ab1872131c0d08f0113b134366aa8d0187722f9a001c159086e0e2c0014cf387922aaa677c5b702252c5611e809c86e306e41b841c7838e2c5265fd0471de52ec633c8331176132a6016802b179502a631e80a91b862bf2086d0890219323e361911e92631b6477c46818d0209721b5c6b30d563a0c1b546dd847e24c22a9c55317f91b1e36486c70dba145c7134c6b8072178200bc4ef09d6005c7f546a98df6143c35485890b9643941b549c387162ca21fac9c307e903ce01780f28203069c0804ba187162cba0aac8e1176a05525cac56904a12d3602583d6958f44b456349df8a4a277a58ec51f008a0a32584c51f19512a4e1da8edc94cf1b6c8ad4a458682439a16dc52505b5198e33185d70ac124c611a824101bd234e3668eaa8ee7377c81646b78b26044a337c36708c1118e1c4838b174108663d783d3039607140e78463043119165498686877b2c7465f42a391a608b41108b4c834b0694080429180ce39e47f6409d9ebe1a54148876d07920a44053807b084600d4822809d20a23c64134804b0462098433781e91e1e24c41eb8773077a0a8a04ec291006a038c075810114ce075404e8dd31b3516d61c58b9a8a53433c6cd428da05a09cc1468758852308fc14844d18922425c6cd43c98096044a1bfc52907910df61bf837d1dbd0a4634a826d05210a8e6bd8cb114362e52148c6450d2a08c435b81e91eb600dc10d80a704c20a8c1488f0f03d20d5436b8f1906520ef61c18a728523108c0658c8f0b6a16ec6358291005a36cc58442a39e1e134404f80a7077a) (q (ReplayFast.packedGroup 6 0x8fc50282c30026003c53e84fd130e06fc2d08b2f16f22d945ac8631049a0e6e7b991270cc60f1c375424d80fe06941d987a1175e2ea43af870705b609345d1830f073620245d945a18586003c009823f130e29f4502867301321682339cbd917422f4c54a803d043e2afa2d0c15908720b645d08bd30a16302a16cc15908720e2c28585a102b210e41c5850b0766302c16c83ab05b632f2337c86b00962722328ce7b1c4519161e08e228c8708fc386451f807e147c10f902c830f190c0c381831811190e5fa81851b05139e69e818317c90c462f38ebc85b32ebc16c8cc2853b060c01480fb0bce0c4414e812a88631c0c28c43db90da0f6c4e5429b9e2a2172148c381007e0a420fcc051022506ae2938e6c80ef279403b41018446303a035c02f1665019e162829a80770ea401d404783f23fda01dc03b17f616044ed403b8762364c1da8d990076019c0808c69005a142421b864506be1e843d587a70ebe1cf43f4806b1b2e011c01b826104d202ac6728d751a2e01f42b48431049e09446cf8273065a32ec27384191ac501ae2848c69005a10dc1af87a10ebe00dc1308269015633946ba807d0ad2094418783110c85019e01d83b11b260ed46cc810118d214240be81ab1aea01ac6cf82c100cd01ae0238d97088201aa023c04701fb0e2c0ac80fc80d710dc0358ba702b20032035c80b1ac6056c00640678006011e0238ba680770ec46c983b51b32040463484370762364c0748ba7076a36640808c69019614241c58a9d02b21e843d58c0b12361d7c3908cbb000a00ec01f806b1b1a086c298821504e2098456980668c8b0e2c7f38ba68c8720246a2460f80a2436a079c0f31d751806282908e808b009c022440d87622a4a19cc013081906fe37281be82870ce40a145f98c8619ba2efc591022517460f1872c85bf1b9416f45c18a1e2a320e6c1c10399028e0f280a28493086c12445798a1e26b22b5c2bf1aad150e21b85090f32246a28dc61b0d8106ee0dd801c8a33177c02885dc8a271bec4d144e98b4e0fd226ac9b713d60a14440441f8986423220ec5a70837012c45042678096099c2bc42ab9b8213fc10482aa880b014477343cd84d6012c0899062873b037439890b8871f01446f6436790860fc4499428f88461072085c10b0b5e1d741e68367051d0dc63538244851f07147ad8d9a821716bc3ae81c5079a14942758ee72092042a0fec8a7141a0a144e8410b821609ac4ce410b933a044c1a740f781ee320c28984e901ee320c6198371190216f40fe828f045a0e741d883a9076a31cc6368c7d0216286c60d823113a10dc607b8c830a2628145a281fd06e203dc641850907620ea41da8c7318da31f4085835f0f561c8453e8235047e0e3a085c423129e02167cf849309f2021420f8abb021507f61c5838903f90e3e60d860118a10dc601384e884f3009c2de8aa1123e0dc20a2c511028907b6074804683030f0457940f7851e044c0c08b450a2a30cc1478c5101ee09b45e580d109aa098c1358c2500fe1df460d8f5d1d2903de0c08b4518663144114802719020e3413682631796309406881ed00fe1ec41c78c1b07560edc6368c7d0a7e319401f8fb90e1209e422980f7080a108c20d8c7689d306045a24403845e194c0ae87fe873b32041478c510cd6194c0ae8954871f016c1478c7301ea0e3c2e088a6851f0a3c6418513051e320c1ce83a918d90e761478c830a32176c1308c250ad207b40418c810a0206045a28c33045a16dc013838d076a31f42948c65211e0dc428d87d90fba0eec27487070f520e747c6835f0926100c63b452987820fd228cc0370106012c1478c83076231cc05585d715910a3e619828f03022d141168528851f0a3c1368bca851f06045a285b71866034428c8c1b007a014464082630a3a0a3c612451983022d1461980d10b22012c28c886d04c616541bd8c648a530144640451984d608c40da43718a0a08b47fa8de5211d0c5e1e0831706e107f65a28a05190106065028c81071230cc017821b047a08cc60d8519190609ac8318c33005e08f410d8233183614646418263184a09cc1368bcb00fe2814640851d006606046548c6503fa2c7407b80990ade24f44b44519940a320428e85010b7a150c3ec875f1bbe203c61282610a270ee45e544d584da098c11a8c331796309460d80d100fe1df2259c4b9197112be32281b8891f143481f8559156a2bc2024cb1f024d011e8548fa7008e01240cc40539f4a013c029819888eb2cac1d58ba488ab09ac131894885cb073c172911088233b5406f4323847a39c2189c4f7034f08c47384139806a09a40978139201e069c0838e61014211d440b8dcc8613103436f86e50afe29b20d3c03504d204bc09c900f215a028423a852882930c147388e69203e0c1426a814a827304bc134900f0626098401a807b1e2e3e140d3893d1b9a0d0c09c82eb0eda08f418286d90dae188c55c83ff0ce60e0c2198149091d04e609c832285d30af47bb412f84d204bc85681959dd639c2097c12f215a09841348035014237346e886d90dae0ba47a08308825f09a4130904909d610447128ec1062609b401a8455215a069c0ca819d025e37341a1904722c23e1436b84a31cf636f41fd84af0966288a257ca9716a9104649e83511292407c36c905286c733d46978cd10a0e) (ReplayFast.packedGroup 6 0x281459c403f8716016c48b8c2904c609b428a8c1f1782284c06883b3076e315c62d812b0276317428287b1182a14fc629803f024a3ee209dc5710ba642fc247838702261d4c2a78ac6825730a4116812b0ba63172095cc290452044c62040f38d7e3fea05bc25b04b224fa02cc1c5016e00dc04e8f69039e072c02c80f281c30c2c07040f39efe3d7c070c1691ca902de134809d014e3d843a584d0813b00dc7b4810501c2038c05b81c5025604ec04e81f504d213ac07981439ec2392418686d902d904ee01b812b017609847b48107017a038c05b81c50396012c20c8ec10a2e3e540539017094201ec18483d7061605a47a685fc82570714134834e824b3f34234829081b70a2405880da81cf13a41ff40d5851a0034460812311b1034e616839e81931f9c3f487e10a06179434c85370c15026e326822f1fd9022e0ab856a80cf164c64740658f2e1e02021cf7f00262c42010c12f014e407a005ca05047e29f40328b2f0116008400583b7176d0086502823f14fa0194597808b04be2de402180670586004c008800f177a10fc7278ba907662edc2c18baf00420ae45c189870c62251c04d83c501920e7c0258574813708fc53e8a050136034c701885481a708fc4ad82c3002606fc12485cf0c7e430c321409b83460cec07382d70211008612f8a0516f2019c1618011004218c44a3833f12c9022e502806516f208fc53e8b2f0086019c3b68b9b01162ef466a843f0042024c4ae809b01a6215c06a828505162ebc4b289790b9e175c3e940d3809602ec4bc828712c9026e04d8e0310ad026e142828b12ca04ec4bc409395ee06b40db88751dfe2b22010c04300ce0b0c010800f140a1c7c57782c506222e0a045c23f14fa01945028b9b16f22cbc02180670586008400985110cc2022c0498b8301f60ad409587370f36026c0db81248137198411f8a7d04de0b0c008876d0a223a54069809a824b012c42b80d5175e0cd4349818681270b6458881430851022e211842f0c4a17bc5d940658086019c16180210eda01940458093024a0e2c00280d118cd04962738661047e1db428882c3002229f4137809b01a6010c0338f03061a18cc0ac86ca813706f45338763148a3a343404093811608fc0218067058600840098a7d0a22024c04d8d3305b22f7a049c2c30026022c11f804300ce00840078a7d0126026e06880048127142c07e83b31a4e34845f88bdf0926381c2fd82db0841022e032823f140a010c03382c30042004c53e8ba117a6093401e843702b2357c3da87170e3a136c2858ddf0e7230340ff8125058a03ec6e28be480cb010c03382c3001e08fc53e8a050e3e2bbc162806517422f940ac84370f2603ec52e8c0d09be3f7415a84e717e90196161802100ce010c045800582b20e2c21b800480171af41cd40058016019400280070e4e026a005c71d0e361ce4392800b0249022e11f82c3001e0084033804307662bbc2938a7d01a2024c1c58159086e022c52e812509ba138439987050ebe00fc11c8cd31a2634847d08bf0811703ec67b4043847e0b0c0088a7d0eda14445028b431792010c161800f047e1db40458c191daa09c453e8bc9140a2d0c03380210022308c03f8c311cf6034404d872314821d7c1cf8565049d022e0c4876d011603dc11f8a7d09ce09ba0c4ca050eda2d0c11f8a7d17920b0c0088511008730c406883b7008631ea045c76d047e142c2ff8a05168600f453e8bc918622084068821f1f9d019e11f8a7d0eda28140338b431792022c0688c3081a7144411f866106d5022e3b68067047e29f45e4808b18be062463d8a0516860b0c008851101a6308c618804394820ecc6f1858318e20eec1e18fa11c82318c0218e9d1831010e1bd821f2072178c02140d3847e29f4045824704dd022e11f8a7d0eda019c5e48a0516860b0c008800f04be30c46118a4107660edc6388c7b05b6318c0458c1905ba3b5473d834d15fd022e068821f0a3e17a402140678586003c11f8a7d140a034c04583c7165e13f424382b90bce069424087a10c921de4033830c89fb218c7b9912705b62ea21e3c2b901f61fbc39c87a71529022e11f8a7d09fa022c1e3436b9d6e42ec2ad836a811708fc16186610042034c5028a7d0b42144413785b51d3a022a2dacd0b03062f8a2d0ceb11735022e14985a10306022c58045a182b203ec5fa8ba117a60ad421b803d043e1cd227ec23f14fa13f42738c0c89fb097c288823f140a0b0c0108011001e29f42738bbd0716168429382dd1daa39ec603882f154e0e7c2eb857489cf0d041cdc6610a2208fc1cd445d88ba248a0c3c5d70b9e44ca069c23f14fa1444069818700822f942738661030a353c35e839b831e18820c3c23f140a0b0c0108013001e29f42888987037e061c12f84fd073616d460685a1177916d6588833d085116860ac8ccb1a6633b421b803d01a2087c605806509b61dcc38b4187830e0b641e3cd8b0306303216cc1bf0be210a435986ab0dd63a6c70d40d3847e0b0c009800f14fa2814069832b0306139c5978ba1152a261c3d58bd30e4200f46af824d843e2f8a069c23f0586004c0078a7d140a034c21c84e717362fd42da850b130e056465a8c0b01a2342a069c23f0586003c53e8a0504be093421c8b8317ca33dc0ac838b0a16034448d82d9007e034c6a0424d84be))) (q (ReplayFast.packedGroup 6 0x28c54583f509722dd426780c916f2036405e908081b30ffc2ea8ac8819306dc7f440a381462c8c34a88a301320d0c4c540a38192028c1ff80e701b20ed42c98b7881b303241ea808f114603646ea87c90df6078c26c86f50b262a242ec91670169028e06480e3125e03ac54284ad16ea13240cc8151014503ae49780c907ea1a0c0758b79076a0ea45ba8b6f014a027c24983c1219d03ae49681e1125e012c54380c907aa16041318e7b1412167c4888491074e1be431d8b6f14f61baa064cb71018a0f9c0258a86812710d421b80f68057086c0fe828b10ed001610d802f0009008678889a6800b03f4010802b01fa024c11588cf04420014010821b0a2a044c0fa858b00220ecc5a885d50b9a0eac1db8b4f0d8a361485a85830a66444c74c830c81270014010808f01fa086c5ab821d119e032415183b91732408c089826316823a5c4088b6304e6024c16082b5038e03ac5c0409381262592075c51503ea004c35b8dc51c4a0d82064c0fd004209ac015c3b90779001601080fd045a087c064822d043e03440758c1700560a8c0c18004819309ac06440eb8436408c064c3b9198d008607e821b00420324075822102862c8421f80371efe071a075c0c90042108c07e821b165a00dc7bf9049038e03ac21f8b408193008421180fd04362f44116821f006e3dfc82481c701d610fc60b402181fa086c09d816d054603240a18b2d168209b476083bd038e09840108ceb16c5050e07e816d043608ac11088cf16422cc40978021013e050a0b6c0fd02da08841348b2082db09a459640c9827603f410d816d04422c84136803704c241241de8f7f168e13b42de83a9076a071c2b48ed7169e1b1434d80c901062b345a9416d827603f410d8b57165a09b401b83bd1efe00ec1da81c704c2412404186c50d360b045b184ed128e09cc70b89f5098a27b209dc0fd04362f44116821f04da00dc1348cb3198e07d47bf826109da13bc0e38c890a0e328c1d88cc100760ed47118e1702da1b1207ec21b034a03f409d8be104da09a41308037209234bc8a38f7f09da13bc1b1803b076a0ec47118e171a520efc0b6c3c5201a1fcc55d82ac827703f40ba821b0346233c047813b228e0ee469785150d6e044c13181f50b1600441d98a9f076e0efc85a8d290baa1734235900d0932444c0ca8a72827703f413583b91a5d03f60ba821b044e03f431490231936062410d80fd0c523b040ba9023044e06941348261004231848a340fd82ea06943e687a50fca0e3411380fd02da04ec5e6826d04d2098464d9147190a1a6c16085690c2214ec76b413b81fa05b40ba821b034a1f343d5873d044e0ee41d583b71936324464b851504d615c40fa914700222b84566819c81fb05d410d8505044e145c8248b5b027632540d69147030603f20d6c26b0772326a09dc1750436145c8248b5b1efe004c11383b7192e2b7c166813a834b069421b8628834b086c760843502d9068e1178223193106765c78d2482eb2ddc10d8b49044a233c0ba8b7b1efe00dc5ad8011033a2de435b811307660eac1db8b7116de2dd42ea85cd0b06429c88e419d96ee086c0ba8b7b1efe00dc0c4417596ee17fc0ba8629034600dc5ad819d16ee17fc0ba8629034600dc5ad801300222d2411288cf087e09ac0898263228e2d74160829d16ce06fc1d983ab076e2dc45b78b750baa173456841a384362d245bb843f03d607d4276851516f2068c591826116ba15a41d883a9076a2dc45b78b751f3e19145b98b6d0bca1b8a0d1c21b03ea14540cec3b916f105d610d8b77204638fc5bc817503130ee45ad4175a0460984134802116bd05b65bd8c1119390526118801703e904ee5f88b29077a08b401d413780720522054cec10072145c2f88dc7020a111c05f80a9002a2abc103893f0c7a39542c68f0c8153111c0828dc70be2410476080390a2e05d41648efb20ce0aac054901e816f1c3c10380b6824b10346ca83a71b4903ae01a85150272027409b807b033a2382039c37707162e4a029c5a71e5214b201fc0eb00a62ce40398c29007e317c09d8c5d0b7a3054110850902da307c0928b19030f1f643af8ddf101d05b601f8c5f077205b2092c13b024905b61308bc080a70e2c01f8c5f0a1203ac614813b18ba0ee42de8bc1076a0ea41308c5b18aa307c0c38557182a014c118816c830f00fc62f83b917820ea462a8083006e20c20b6d04909d613b43288214827700fc62f83a9077231545e08083006e0b0c418412b887603da075c03f18be03ac07b812b18ba30a42de813b167208b43ce413b81d600bc58a906282573d845028b390a2203ac07b803f18be142402580cb025604ec60a803d1852087c1d883b91f9a315c1da83a91782108c2168c5b18aa021462c40eb9ec203ac62e89cf047e418a09dca051672012c1bd85590a4a314a095c2351d2903ae065803f18be04ec59c891702562f04052809f04c230a460f8aa114ea0ea41d88c53182a315462b801f1d4a0f0471980e301d6374c3ea413b9016418a095c03f0772317a092c38918b900fe01f86b7016900fe01f8b39024a316c1db83a7075e2f0462a8c57010603a47838834824b09b40928c5d0a2a00fc59c8c291782284c1d985711f32315c2db804b0b9a17541318073183e305411082730256314c026831682573eb43004125807e) (q (ReplayFast.packedGroup 6 0x312a097c26d18960ed4627411f87662efc1d880bd84da313a044c1fb017a37e403c826d177e0ecc1db83ab188e312c62285d50b9a160c3758f390111047679090c8810b00f428480851f9904061d48c4481fb089c60240ef8a1202141af40bd87fe36f4623408588460ee41d483b507622efc6228c4b188e0214624401b8416450a00bc01b0436005c7e28e131c4a0cdc02140178036001400b821b017a054475740bd802e02f42d7801b000a086c6e7870101720d5472481c507fe0f4205ec0b90436006c002801704262e5c38080bd1c920ffa05ec21b0036005c0028151042502e605c801b0e02005c2d385d904d6389205cc01b0e02005c2d385d9000a086c1318e7b1d5d015e0808b37043e304a027c657093a092200dc0bd002e1c0407781c503ce03f41ff80e70aa2152c2e9810d009e0c1c32d834b22ce39043ca86871e76133402b83c10035015e1e98b89143a09ba027c0fd017a0ffc2e9854b0aa2039c00b821b005e1c0402b80b901be39dc10a863d002a013a02bc21b005e015a07ec0ef038a005c10d8701071e38e428889df0ab903be05e8017043600bc3808e2101de2e5c1c7821b005614440cc40ef8e020d5c32d8355002e2b241a08a7901de45942d38551021a390434384cd0586006c00882a281df0ffc05ec017043600bc05e81e914fa03ba069c5e705721202036c35706a2071407e4017859a1c0410d801722ca01b400285d91d66084c2d18fc51c26145c4a0907b1b2101b600b821b005e01b40e3806d002e0b3405cd1650e020d5c0e285a91d1615e412b84bf0cd101b600b804b059a3a4c3808ac9002e154402582cd22ca086c05c82c314fa004406985cf1c82435410d802f149e270c662806d050a210a069c21b0bba168c069899c8173154410d8e3c80db23c44b4811b13d500d608f811d118d005e0ff83070e022b2410d8035000a005c7da8aad21dd005e10d82cd03fe00d40028701005e01b400b812f06820c1c7578edb1ece2b2423180b907fa088c499898f14de297c147d0731521088e10d802f20ee0a2c637829b0236210a097c70104de0b5c8784017843609a4824812f05ae145c00b8dbd06b204ec05cca4305162202036c3071ec209a4111403583fe086c3808ac9005e38e432d866105861db453e8511028a2334375800f0026400416c82d5017201b48a2828f006a0a1c543899b05210b6613f825f0fa50b5610d802f00560fe40cc41ff843600bc3808bbb06ae0d4416a81c504be07fc71c8511028a39b40cc802a83ff086c0178005027607fc01542d786aa07a41fe42cd859a1c04089826b06a10b361fa821b0b22162c20285a90b960014492830705990b565dd83fc859b18f48b8903506ba44242f88640845f1aac35986ea82471b742ed411d823a048c480411f823a047c4b9420f9a3e08bc5b841e59d7e143c37d86a90d2100c603d81e5006104361348ab104da1bfc53e89a2809f013c10782a307a503061188a7e80af1bfc06f80c100ae1b7c4f140c18aa21b7437f80df0cd23ec42ca408d87820e647ac40898dba02341fa80890f2e3b9a046c1f10dba169c77385a71b36124428a858b14da0ce4131826b04da0434098808d0782116c23084431b85023606083d3011a0da2044c6dd0bb640d44dd85930b0209b45f682a50ae202241358263065230dc7818a72821b162c13585930922366c1fa85d5225e445c27f84d1021a17e2164c04b0e06209a132c6dd009609941b842a38dd61a1c707429d87162dfa148c38b0521074e0e984bd096222e2148c3771675006635e86ad0d760a4428d861904d217c435a829d0daa16ac19e801900350a46148829d867a3e5a148c291053a187c233429d8be2189419e90431e110a466f8833d1011006635e86b50be20ab471d8018830b0614615428d8a1e258a09ace7f0429006600c83a3093e13b409a427d800a119213dc27b1a420ebc695427b87620fca0a5d0d902950996026824484b3154c36a425587e2170a051c9cd014503c607880bd1699027604e8138849f10ec5f7404980a20122126c2d522ad092628790e28473143c292855884570e2473242298a163a8440a87a309ca1f6a10cc5a7086106e60dc84af09321a1c24a85311eae0862112c03b1f1d088e7028eae844300ec6d4421d9506448a106c899111a107c45940bb817623ca105c58f0b12232a101c7970a3107fe743828081fb097c13e40bb890e282201ac035001a02ec50b848b141102ee3808c75006a1c040f48e2106aa27dc01a896b006a27b4006811b03b21d2c19b8a19083e280201ac1e9017612447af8701005e03f41aa403184ca00c401a80ee83fb121c00641eb841a3d8a0e7c11b007d071e40c800f082106fe13d8fb0835b082c25884b7097a2a6a03bc03300ed069625e81dd15ae38ac0c841a385620102095c43d025504d600c8f130c4a04d41d1419d865a00fa0ccc383159e2e7a080c19902022cca0ccc229043a2cc20cac2b5056e03da0c4c6df1b6d05d620d83d682db05642a141438022050a0a8c25f1cf5050e00c825482773d9c0a28374825b080c79640fd84d203ba075cbb907e9036618587be8193164c7b685930df604b42ec40c58b22162c37f80512245028e06480a316e2036402580c481c7169c28c40d981462dc4543826d01ea0fac45140c996f2028c1d88b708147) (ReplayFast.packedGroup 6 0x348410d823502da14243da8e6d03b61ba40bf88eb01f21d02011c15317da01441c34003800230ac21c802d000600cc5028d1f1376192c11580d30f4633c438581330292324c0028dda8007142c0008c2b087217fc5b8877f000e056454a88631a3e1e843d58cf10ebe1c840118c93008a302c67e82c3006e2f7400181d50815000e0008c2b02b2000c46481830122346c6828809063609ac1878ccf172a3482011cb71152a1eac3c68001185605644318cf1046a20640078aef0e3e33f4162864f057e0c02000c0231a4600045b886d3152a001c3d58d1f0e421db467e80451006324a011c02304f63e540a94001940a347c3798cfd004e3b0410d823319262b8c3ec8ddf0062000461782c5058e371c67840318de633f40138ec10466324c5028d1f15c61f743d480231a420ee41158bdd084604e404e8030804f1bcc5028d1f037e348a011c023140a1dfc011876d19fa2dc40ae826b1a0a009c69182bd1201008e0138d231a3e192c1358d0500460ba467e40238a2a09b45ee90230436009c6918fb5207a324c5b8851d004602e2013c26b04c6009c01e8d1f008e202c35b800715ca109468d40479376341467e80a919e226ac1578a33121a397c192403d84da098c760826b1a0a145401c8e670eda08d43bf8cfd0152324c1708cf1058e0abc51340278c92009c68f805105e2234a013c6490ca633f440586b715da001e5b885350f9a1e843af8007185600e401e8cf1020a009c67e8fc91926011c6918ec10a2e17c46e39043016e0b7c05f820702960c3c1558ccf00fa159412840478f9a3f2464987a30e161e9c3dd838d0a0a026c3268d0f02ba3b4c229848c804f041401c8535004e052464980050a3a028c1628dc50172348a01ec007185600e45b887cd0f461c2c0238cfd00d2022c6918419007a324c0a380fc81170adc0f640698f9a1e9c3f4838d0a0a28fc01e8d230bce3ea201eccfd00721f343d1870b0f561c843d087b9071a009c7608419088a086c6498d1b007a03f47de80fe808f001c6158b710f9a1e843dc838d0a0a14d4013820f1f92324c0238a3f02b6348c2228d1b080603fc68784531da5011e15781ec800f04540fd811516e21f343d587210e7a0e342828535004e044467e820f02ae3f2475c80691926343c00390851da6022c52e82bb1a4634142f88269003204bc0938ec31a3a110402341118f9a1eac390838d0a6a04446878c011926001480341118f9a1e8438381112156346a088c5351c0e04441628c93000a2c320fdcc2b16e205646158cf101f614d41c285051d1e0ad40f6cd0504d207561358152837f172467e864d0bfe14d44dd866b037d04ce67e85ff0a6a04ca0adc64d045102e62ff86d30456192c34f40a38e2a1f3202bc5110a4a02e2012c025192608d468f8cf1056203ec1c28056804b33c415880fb04360b1c0ad8b71004a055c01e80a30e2e1dfc034415b8482347c67882c70562086c0ea815b0ca60c0c3c4878b1bbe394c8428c2e83ab045458941bf926a2434177912114c106b61c486031e3608aa0cfc50d017100d601a8d808333121c4874197a0c63d74879887c830b0f74154417b8a1e06fc30a89d282a3065c0cf81d4825f06145ee412798560afc1588d2320ce33c208fc4f309da02e2080cacb0171018e0318fc081d704d400240c5895a12e44f040bd87c20bfa05cc55f0dba1562051cddf0ef23f6c79e40778b521b7403b8511012e006e2d486ff00361b742a58551014602f486580b90c7a1b543ca917b0af63a2c408854905c902f600d854b0dba16a472083070e8a15ec00d854b0aa216a472086871bd2014475686ff08da03aa051c5a90dfe006c02580bd1c82152c36e80c50e8a15ec6dc85f30cb61e548b385510d0e17d4123866100a23ab41ea802f0b8a132c0d6807b027e0034080801716ea2fa403180a28203271c4ee831512c220a44e040ef82f6085a062c307017b006c2a880510dfe16a405c863d04b21b548bd85ed0c4d02e600d85510a961b742d487450af23c1412b910880371bfc2d48eb3017a1bfc759845700361bfc759865f0189006e37f8eb309e618e4785860f017216a409381b70096006c49483f7061613347958499042102e637f804b09e613ac759860f036e16a409383d5003624a41fb8edb160a0c2c1338f011e56070c29885f701de0df405c88e281df29cc65084b30a9902f62c5801b024e1bfc2c8821c8113242c2c2890e810b078c1ce40578a0a1ba200fc11f188e007c62780850ba6015c5df812f0756311407990be810b31346138085003e313c0448b3700ae2efc097822d075631142b8875301ee14542cb86930ef5021602b8bbf003e313c0448b37023e311c2db80df184e034411683ab06f2311429f8c4280af02f400fc01f02a2239c59b8057189a0e3407787a30e1604bc08f8c4707722efc2848c2715d62c1c1d48c131886098462283c11fbe117200fc3b9177e007c0418100803f04041dc8bbf006e015c0a8821b11ce2cdc626838d01de1e943f287a30e16047c6238509184e09142de8b0715ce151c62184e30c920f04752801f0b0e38cc6e986930f3a104c84f906701ed015e0a8851107722efc02b8145046a043404b405782a22cdc1d48c4507160ee45df8c27006e020c6098057010a032c34e415187722efc08f8c4703da04be0978bbf076e)))) (q (q (ReplayFast.packedGroup 6 0x262a00ec945001a0cac054801d068229da00ec9450dee0cac0b1801c81530fc437b8649097a2b5c3e387c30f8a1f3c39f878f1c521fdc07b80a902c619e449c84fb07be069456c88071cb628ac08c81171f0604843fa80af161d02a651a8a5902360bbc0a0815f003e0c2c4e340978b8a11bc42f8097116601ec86b8883015200fc87e88af066e083407bc30717ed025e07b86850b8a1c0403d90d71106386476d886f0176005c6838097060e22348ab8d8e81ef171444c885f00f6435c441832d068200fa069c99f02362932054c85f0666220a028c01700a101ae183830b111a2704145805180ba01aa018c031036e044a018c1130bbe162c2c980510dba0c2c38180f70152034c01c811300a201ec098810706161c0c07b85a70062112207bc3f502ea080c00040d381ee044c02880d30002044c02886dd083a3b9a069c6dd01a503de028830b022617542c985cd223a1342073c2051e55030649580d501ed014608985930bbe07e4028826304d607d400981b71e020704060800501ce1a240b540e784d606dc0fc8135018200140a78f010386177c1e481f5002638f403c85d501ce162c2c980510b02444c183905b223a05c46fa84511e9a035408040c1826a0fd41318e7b1d5e0304183907e82d71294650414f879204d42ea83f501ce162c2c985df03f213340dc88e2826b07e40074051879236f40288175079236f41ea85a71dcd02f605e804b1329034619981ce812f01ec86b801e801f003c77386db0b52062406881b7012d003e007852b1dcd003e00285db0b22164c81a85b7001e1bfc7ea90711ae60dbc8098fbf0211003e2ed802f01be16442c59035061a1c0c773814f1002169c5598cc91e42003c00a816a81a304d406885a91dcd034601780df01a22f0c2ed85911faa32ac7fe413584da176a068ce57031200bc2ed804b12a60f6c4d7886d04c60a9458d847504e603445eb40978b4e40d40258a7f026a025c7d28aad12a60f6c4db8f65178906262ed8591206a00143818ac5026905fe3808f34828f145c82441259b7a0492097c1d107960dca084c10901c60352084c06301c600bc7a2804b021a133c0cd8a0a80cf0d040334101899e31e41c68b3e81c706dc03140a78dfe268a031c8e5090e274202dce270dfa3842024c0a502fe029c33086ff009217741a5830700c60cdc153805b0211029e36e818f00961c0c1a5838f00c60cdc3f98fef0559018e36e8063061a1c0c071914a80c71b74017804b0b6e198432d86ff0aa201246f685dd02ea3a6c0008341067e0cdc00b812f1942112c0538bab00be214c03188731c6e19ba029c6dd14fe014a052c2c30022003c36e8a7d035a14443b68a0500aa196c37f854b00a209bc052825d1b7206240a385cf0b4e2acc5cf83550382070c83584610eaa24ba02ac1ad00aa144436e818f1d3601443cf40558c86148c08f82c300221b7453e80550a22174c2eb826f02020974190835520220c320d6c5a9003605fc2eb85111d921f4a0cfce890dba063c37d85930586144453e80111d360404764826f0d0a0b6477e41898cb61e520bfc0511bfd05be1f783ed109905460a88aac82db14940cf415b9a060ed467f414b8666052a095c12b18f5054e80c80ba818b18dc1d883a51aed029e0a9834302a612a4062816f03ce06bc053833f036505660f3816f0366029c0d84157803237f20a9c4bb12be121c460414b8de206ec3a740a7814e04e20a4c381160d03c61ea80f081b70fc406d40538dba014a0a3c6d7031104ce0e581cc80b7012c02d412f89ea0d92093cb0307050446361861722ed043e25c8f30820b1bc408740ff80c63e6c4db40fd8bfe1bbc29a85b90c56199207cc019177503861ff800081a7048c2c58ee70f2e0c2c30740c994fa176a05cc3ed112102de09087ce8153366c2d384cd0e0606e2052c5770af63902051ca9111560a24508409f9ce201ea04ec7011c4a384c36a831f120d026e1e182a2812f16a42d285a7063a41a2045c3370682252a03ec03d07fd01a63758e5f0af219a202dc5a90b4e3fba023c4890019011668a8940807b006483140318e061b74064911d0bb10066175804b03d21d2c08980270062023c13480a7014a098402c8f611c2a31ac1ea803d008a3dfc07083051cb243fc4a581a5003228ca022c0a709a100f601881e904d2012c0898059014e31ac7b0874b09a200c413480270096044c02c8e1507aa07a405380a505863d84130809f0e96145c7bf80e113f617bc72c848302d6159a018c0270d2900b659483910449009e017806f080d009633c874909f5008e46c88e911b6230446e84c3052a27cc406401995ae1f1471487c70e7e00640c98a81011e016c46a4019809624d440d8932800f122453840038be200643134001800228140034001800e0004615802d1626000c6918d1f0a0a145c81e8cfd035a287c649400780022c4c01180071a3d008e3bf80031a46143c01380230dba054c5f686b90549008e0018d23004633c42f88819002637145888025066e3892012c0250a1e025a012c661047e07942b040238efe009c0118cfd03f2054a011c2930efe009c0008c2b004a008a013cb71000230ac01b82690586341467e82bb004e33c407d826d0dd214246904027806e0b0c67e80011856000c69182691a0a0aec047850f02b217c4130826d14fa) (q (ReplayFast.packedGroup 6 0x33e17b82f305e900ee067803b01b9033e06e80cf17e60eac06c8d7481bb35ec07380dd1b0d039e1d88d7a81bb09b41d98bf2807700ec06ccd090a5235bc00340cf84da361a064c0e50a2502e602580790dba029c072804b00f21b747b68df9006617241329074816f05d41fa800a814f0394053400b801e0394091800a811700dc161400b8192281405b80b901ca022c1dc800a8187281405cc6dd038d02de36e806500ed02ce05480770dba3e040e3408b8166281404540b381662caa045cc030712022a059c38b0115029600380e08147166c3b4408b800e0002034c3ef017100f62e4813a805700ac01e4007800e00f4003802b83d2009c13480f0800f00ac00381b700d2028c26a80b3014a0cdc1a0808a814b237c0db895f00623c0405281c117fa02dc4ea808b01a2407c19340b78e0600c405285d90b4616945fe90a11332044428b830d0e32158c84340b3802e01a487082851e49028e034802b000e01e40db81b5016a0cdc26a80df011629fc7578017046e366a045c0bd0f8101a6015800700d206d456e825f1d8901a6018852f00cb006c0c780550c86144412f81aa805701a4003802b10da0a244d780650d4a3b6c2e28307136e02d44ca87c080cb001c015806910da0a244d78edb138a26fc03285c512be237c4db82ed0282033a032c0070d4a00ae003801700560c34015806905160192015c069051600ac49e885d016a22ac76d88971b7a38dc4404081816a0d04726803104de0714140803708322542034c00713a2005c7a84065860e438202cc4771149001e00380d9000e1b740328031036a1c0c10183d5066e00c4051400780d20ff46de808b016601646f58edb000e24cc0408913123a43e414a8937068602d41a088c700620cb457a81851a71001e02c8deb011645046de808b0166016476d800703c205041778489151e22a40678991068643fc33c832f021d02ce778808b811624041858f5d1eb6075c77480691b7a016470c8337147a220451989731bd6291c0598163144e02dc56b408b86163d747748e19066e022c4998843123a231c49c8936811701646f5830b1eba0cdc70c8ee900d236f41fe808b12fa263c4c4898313260bbc2ce86f7052a19e431a8d35082a2632045c0591bd60c2c7ae83371c3201a46de83fd0116298c71b8a568117046c1858f5d1eb607140e1870105de11f400f800302a23cbc7db90bd018611540368269100603da034c0591cf6091c7958f1d011601a41b380dd04be403a045c93b1de2171470c86d080d3016473d82471e5607dc78e8bff00d2222c44b814105de122414a88a90596171470c878310ba22ac3c8831880d301645ff8f1d1e56022c1f8806901bb08c4051c0b5127a12d2034c05917fe3c740458e7b01ce16cc06385c50616386405187c70f0a01a4531897d1272295a034c70102820bbc1688068814712cc725408b94be29bc2448a8f0b8a3864147898e80b3426402c80a31c32022a02cd09900b20c2c045c48901b90166378909903c222f449e808b0236122425e80dd1eba0cdc02c88291c6e3c8c20782930b7e384c52f40dd941e4382045c85d131e0a244b4405994de225c14489fe804f016401382690079009e017802703e6022c037804b01ba2fac1678a6b01e63e62045c3cd004e01bc82785c9140a20144ce8393120a03d4323838900de2f6c01e81570e9624f487f808b05fa0f6449040f580de413c07c81572231016603780f504da01bc02c8e14824b133470b8750824315fc3a8868b0999044e2648bf9099d01be0f4806f007a09a446a41018a7a1a9207bcd6b171a35a46ae859917d503b634384a281d32d2c487407f80fe1c4456a400f801e048c072c031031501c651c8979034a2952037c06f140a00bc58a866b00e203940768825127a1784268406f8b9200f4072802f00e2097c037874b01ee39542f781010a2e17ac11e906713f6253436680e901da044c22d845f03020722089c155037904063a580f70c461104366802f00de01c411e85171caa17ac49e84cd02ee366c294814c81ef3d7c01740dd8956125c2b880dd0a2a269206ec0dd07fe105a06ec18b0955027e211809f089e108c7fd8e71099d034e0098f5c8033253c22680028027006418580dd01a61c041aa81c30126144416180a5119a004c561800308da265a06ec76d1eb9034e0548f5c818301ec06040cda01209fa042c59f01620fc404240a98cc2139c02a823f0199025e134883080d70fec09240518ba6173c37d86dd04b2006c8b38a05003b39dc06f40038b8a007445d85c5001a11bc04b801d00f6000c08d8aa8800725140068003061611c402889d68007003400f800308e211946838a488007007c0068003017637ac0544003803e0034035876f000602a62388a6505de2922035c0b105120fc4397815d01b9000e0d082890b3e1c0413b81f715fa3e740e1835300061554494401d801a171400e84871315007604b8945003a126c05d401d80d6007404b85c500f6003470c8edb015203544dc819d138d02a60178945002e01740288b6b030610aa035c01d0b8a01ec04b800d08de2514807806b01763b6c05480d300a22772054c0a901a20cc451a406b801a01ec80783f10dee01ac56b80d11dde26e2035c07b001a034c52689dd00ba341c395806b003d007604b85c508de0cdc03d801d03fa) (ReplayFast.packedGroup 6 0x8246468ed308b237ec895811d0bf615c40378e1f1405009601780250705016607281fa80ab05b483f4051823e039401880b51f8501160198244804f0394015402581ca01ba00ec0e50a5d006e76d84f7084e252200bc0131cf6002c003856106da01e44a94013803600c400982c9002d005619781808027004c00581b30406002c0098015050e0a140f240138036004c005805480370054009801b05120a140da80628037002c3528015050e004c00581b5035a06ca00cc135091204c200ac0190036004c0058015003a001200ac0190026002c00a801d80aa06d200ac01901ca006c0098bfd0e0606dc78081b50f02009c0e0824d0b4600540d0906a8033006400d828b11ee002c24481b28033002c00c81b28037002c46b40138026006c005890d003a0a14011c4890305007600d81bb001624344758477003a27ba00dc017036e006c00b8013050a002c357801d866e398c186881f0186001200dc017003600740338156803b002c00b801b03f2019c07a401b8036002c00e833701fe008c238814e804703fc0ec811b02ee1a4c0ea908d1cc6038a00ec01b06560074011811b03b211dc19b817109860092011c11108e6016200ec489066e057c7888e63020d006e00b833700ce02e400580e701e63c4407580f108ee398c06440178026005c00581b300320a1c0d64019891204d200bc00b03660a2c142848911ed004e352800b8016004c00b80450395004e00e800b0b8a0144054865b00260d2c00d85210b66008c00c80391cd2040c2f09175025e02ca011c01b0b660144290801d00260d2c054800b1db6171464f8023013a031c001844f13424002063c4090fae1142011c5c5193e006c2d985ad003a0144009834b0a4217141838edb01de050c1d183410656002c00b8063005e00c4011409d803616cc059401b803a0144009834b0cb602a418387011db617140058e411bd2027406a8f2b018e1ebc293801b197e03bc00c8b3d0265035600e830700a20274059c02f0196002c03c409d9b9e1494795906480a300741838701005e07a46e782d9003a00bc0f483071b9e3cac005801700c6171401885b101aa01ec03c8c6e8047008c1348cc4808b121c003401d808a00743808357038a3a1c4948914808b007401781e8803b002c00e870106ae071414186e1051a44b200ec00b0289006e04e81511de5002e00d800b002e042400e80e50b9e15448b28e410d0e02cc02881b7008a1334704401d8b9e02cc50286ff1e0a0072084c6ff01ca176458f8ec101ca459437f85d90b46250483d80170b6e042200ec6d50039002e00b80bd0015082e01f822d0075081e63f81d081630d24058874c83c307840ce420580220b0a101c489039507fe015806f039a001c110838d115907f623181fb800e00aa0fcc48b000d05061f283e3028107b600386ed00f20dd20f4c463000d00864bf89a912f200844c240cb973e001a015c02b01950166015805883cb00ac7a441e1805622c200cc02b0031000e015800282df00ac0b74069805601a20edc02b10a5074e01581d2827300ac09c41d580562c920e8c02b0ad9073e015876a839b00ac6de41cb80562c2a0e4c02b094d071e015893a837f00ac23741bd8056292a0ddc02b10e906e60158884836700ac43841b180562a620d7c02b21ad06b60158f54835700ac6a641a180563e920cfc02b1f9502ae01580aa833b00ac423419b805621320c7c02b1105062e015887e831300ac4444185805622020c1c02b10790606015889c82ef00ac44f41718056226a0b5c02b10d5057e015884082bb00ac4224157805621420aac02b1085053e01588b4829b00ac42f414b805622ca0a0c02b110d04ee0158838826f00ac4474135805620ea098c02b10f5048e0158856822300ac4244107805620fa07fc02b109d03e6015887281ef00ac44a40f5805622fa079c02b10b503c6015883681d700ac42c40e780562192071c02b112503860158878819300ac43040b98056219a03cc02b07f501d6015884a80d700ac03540738b4e1e02026c4c702b100ce0158aab0172032c019802b00ea013403c8241000e254c0158aab01720ffa01fc03f0906032201fc0d301c62dac36e803f173a08e4039403f807e034c071823f170e193c48682b316fa1b741ee81371b9100fe06980e3047e2e1c01f80e1173a193c87d40e181c61b74069823901c101ce039800681c729f459380e301ca0ee45cd40e38a22157429280e180e603260038b6a808b16dc02280e300f60422033c0b5008b019c06480e5015214bc0db83411e0207045fe911f04de42942d385a50b46044428b804509fe158c2f7857d1f8d019e0338341033e02d2064c35b0191009e0728bfd01d5007e00f82eb009606dc0da80b5066e32840708027148e0be449b4027804e039c17c88431dea231a073c02711023bd44b940e194660be448e401f836e0384183804b000e009c03c80b5036a384c5b480ff203e0cdc14d801f0236210c49b8ef51239038626b80e101ce02dc480800701ca169c3c0814b126e02d41a0805481cf0384025802700f2001c24486a5121a017408d8b33007204c4083823a81c3009c870405980b2210a025c04b0dba1c0c0728826806b01ec01a803e81bb03947b640d98686171431140cb9b7a0382037c06f07fd029606c83e90196029206cc02b114d))) (q (q (ReplayFast.packedGroup 6 0x19a433686150c3a05ec4ac407f800e004203ec53503ee011203cc10100c5003e007814080ef003c0fe4073801e0292038c00f0111000e007800280c7003c031406f801e05ba034c00f00d101ae007837e80cb003c0e8405b801e06f202cc00f0cb1014e0078058809b003c0cd404b801e249a020c00f11ed00fe007890a807b003c468403b801e288201bc00f01c100ae0078a5a8043003c4b6401d801e25fa00dc00f12ad005e0078a68802b0044007806f002a0d0c0cf8021002609a401b82610156006c136801d002d008600a801b04c200dc5e78f7512a1005e01a81f3002e02fc83c812c802f002400b861700b5007600a803704c20d0c0cf80ab003609b427584f5021602fc009801d001e108c003803307ae00f4025401d8482149406540179c4e44e200ac011002e006c211803704d209b400a802107aa03140418097058608c411e803b007e0ec400e402184d2005c807800f002a005c01b826904da00841828097010601f40624021802a004400b801b0846098401b826904da023c0158041058608c411e803b007e00742c28053001e4034026802100e2064c48c4053801e004413682690036108c00a8017008208c411e803f006e0b0c01d801d00a6286c65883a904f232bc1e08cac80830194007802b002a006c01b826904da01cc51785851afa00c6007806e8057003c00a8011002e006c01b826904da0104015806b046a01cc0188a2e80e726041d084c7015500ae00a8011002e006c211803704d209b41618231047a00ec015803e8083005c03282310081019600a8011002e098401b826904da019404b893d0012020c0908124808300540088017006e09a4136806b047a0102035c00f0162065c4c04041802a09a401f80110036108c01b826d058600ec015c01d0b7a010200eca1b196900560078011002e006c2118261006e09a41368139005602841898323201e025c6e681a705860c1436b8f41009a014c00a81c9004e00740ff404993fa0a2407b4041801e2a9200ece1709f227ec154801c804f003c024401d86b206541e08041178e0b0460e801d1876061c61e4015801e108c01b82c300a61b5c7a086d9027200540358e1709f227ec15481cf004e02341ac406b801e00dc16181fe802b003c0e383e907ce0052029c00f07ae01e4719804b915a088450d914e8057003c01b80ab0022005c134826d201e00cc0ff807d00ae032a013c00f040d005e0078261002e004200ecc35166a30ec0a48c3c8037006c06c800f0022006c28b8261006e09a413680ab033e007401a80270c4a17ac2f68763045e002473d856f040208cc11a81ec804f051c00d401d801e133c02580b900d5006e007802b04d2006c8078077027209b4134826100a6006c039807f013e003c09c8037011e0b0c267813f004e2a8c23f8a15010216f4038801d05410206350812a80ef09b413480530d921b0c498811280e701cc01a8065001e251405d828903c101ce007800d128a019405d8289029a052c068818e80cb13dc11889488037003c029826104d204e4009800b005e29f482484ef09ee3b6c00d80810182082c0328945037a0a2c150819503620102032c1390125014e2488ee90015012e80786230dfa1b1a024c9f503120a2452a402d801e002c2b0401f801e0512008c02b001f022c00f8011001e012c0728bf10026001c032802c803f004400f800f01ca359200fc01f0a6a029c02582fa803f0044007804b01ca08940618bf08023032400880b70116012c03b80130092014c73b8a7f07aa1b3c00f40498116037c008c0b700e6003c02580e50092175c04d86430586019456580110026160c5ef409b8092175c2a5865b0aa2081404d400f801e022e025802e801f003c04580c980e602da00ec607032a0102007c10d01be003c0258e2c801f003c1ea80dd01be012c072801d08d6007c0678dcf1a06366c1d4845b106633ec0ad84f31f3d0076025801d0025031e487818900ba26f2055c0830155030e03b8012817339ec00940af815e00945c840af815e00dc1d48b8b0163020c04b40af8b020b8a048c06f07ea1b74039407f87aa073410c817480cf12f472587c50fee38a43e1878f0f9e0fc437883451d0a2b640b181910cf20f7c04886a30bce04f40588713015e01fa01ac035004a43ac0698af880731a0c05940358c3200d470c81f4806b00e401a80671b6207c4005403581721af430d8343006a11e403340b980ce11f406186190c2602e474d8e6b00ce0d0c4628183121623ac6eb8e1911b1030e309861901721b9435e80670c360d0c06989430616030c56086130c3202e435e80d3125239ac372861b12860c2c492800481870cb405c86bd01a624a430986191cd61b9430d89430616249403380c30fc6032400280c681931d5c814909c818f11f446e40c381721af406989290c26186473586e50c36250c185892504f902e635e86ab214e1be41a840678c36019c00140858512021202dc02500b501ce072807281670094852409d804a4282004c0090025026e04d8aa680b302a42e0405587ce043a028c28b04a9013e32e804e806301bc2dd4027849e0a7a012c025006209ac7ae40258a2a009c0038055004a03940188051008a02d40378f6f0dda254a02ac0e5005603942b0800700de049a012c51520fe016402a80e500620b9c01280451d02) (ReplayFast.packedGroup 6 0x104461847b07e202ec02c88f50ce21f0c3c7803d11de22dc342825b0152202c269880100ed00f61968ed8801f0064007803b9ffe23e2007c011007a094c3e387fd001e14e4003400f801e010c244800d127a0bac18286550c5e23b2007c00f12de1224461400f83c60fa408287c50fee00ec00788f91fc60032007c585097a003a01dc03b007b1224020402987e200e200dc48911f5000e89683410e0205fc85e84f90afe006c81384cd089210cc001402380de0bbc034401580622eb2007c2430019002615f81a2800300c400a8157001e03c40ee803d009a428c3e187b307ce00940118075006a0d040b481c5000200ac7e98029026a00241ca875d02b900a60118025002a055c1a0802b1fa600c400780f103ba00f402690a30f861ef403a8edb079e057c0b3815c802b01341f3800f01e20774012803d004601d4349858501ae13345d8832b162e057c76d8015005100f60118075001e12c40784029804601d433b800f037e013437b80f10ce205943e184010fa200a407f80830e021d0c48880fd0f0e0032014c62f0c5a041c6f88110804701341f3804d0052055c0118135001e03c456b87c90fda00f409d817302a900f600780f10052055c0068333009a00e40af8337201e03fc3028abc807338dc006402980b2067401a847b01fd008e01181570052057c00780f103ba013425d90a300b21f140ce800d1c52092a014c1790759008e02683e7001e03c456b87c51c521f0c3c784bd037e09c476d815f034a2ec41ef84fb15b22b543b380231c6e00a407d873a80470134377800f01e2130400640158b3e04d2007c155090a171407f400d8022003400780350045003e006800f002a3b6c19b8013201e008a00ac00d031200fc09181dd031619e41988054801f17146da400d807200341a0803c801b00e400a890f001a403c63f400d8072243c006803f001e26f4063848903be02144868a310a6a1c041838048802b003401f802502d2079c015824704ea00543b7400d807200344fa8035121a12244754039801a00e4021c013002100e6006803f0dee003c01c890d0b8a403c1958337008620ac475896513d212f40b18067022e3a7a021c039121a0c2c2e2803f0dee003c02182890b3e1dbc3f8827700fa171a021c03f002b1f2c00a8e4a8073003424480650021003600684a9002a0cfc1a1815914a500562548c8b007225da006c00d00860054380863d1c420c1c0e28080802b01744868747121a005401f8e4b0f921fb4244807100a1010e02e807300b6004200ac073002a00d4023890c802b017400a800d004a3b6c1a086fd0056393412b81c30086021c7e980311339010e269804303d501766f5800d80e60034515805d146200d41a080b51c9a0c340e28061013a08c452240618c3e185c574405d801a23f402e8c7f11f9017601f8e4b001a01740308ee912e1018601f8e4b001a017441687c51c52078c76d900f144a0cac27d811700cd01763e48dd503c600fc00789b3051623f4244805d0a82243440980ad14523b6c2e285b3144a0a043048970801b0034030806d006a0c3405a406d807e26f41458eed12f6031c3fd4061801a3bb401f806100da2572030c00d1db600fc1388073001e01844da806d85160042030ce4b0f8a1fdc71487c30f1e078c37b867903223a1427d83df15b20cc44038e5b012a03ec56a82990ece1d9472987e902521224306400d807e392c3e287f71c521f1c3c287c303c601cc044800d00c224343808f5b00060c2c0e28fb700da18ac00f866680db3b6c0f1803f1c961f0c3e387850f8a38a43fb8089001a01844868e190b8a403c195807300060c2c7ad81c50e023edc85e806d05a607bc0458a5112ea28dc14b8066811700fc72587c70f0a02240f187c30f8a38a43fb800d00c22434039800306163d6c0e287011f6e42f4238806c80cf392c3e28e2903c6019c08c84fa80db390c48040618c5e0184118893c80c300fc00786491db60584138857300c23d4c11880b480c31e3c37b81910cf22b647428f7b06620f7c0308e5b0bce028a006c03f1c961f0c006806d121900361a3800c811307dc044806d8e020c2c036408983ee0d1c01f8e4b0f862434006c62f09123cac76d8073007e1bdc01288ff001a240c2ce8f7b0fa2243c33e8341148a41b4484407380e6022423e88c481131714503402380462432039c47b121a00d4044803f093601cc25b81dd007e003c77087c51c5205f42118189031606bc27d407380e60c3c25b847b011200fc2cf81dd001e3b843e487ed1baa1f0c71786f7051209d406d82771dde3ccc85c8f930a3a14043b0870b08f21512044c4b702fa108c01f802500f6022c267808902a627d42c28c7a811711ec01a890c811301cc0be842300f6077401f800f096e3b843e28e29099e0264044890f1db606340b18a3a811300942c2843718f501ce23e8182807f00fc24380728107403c00540598d061314059404b80620002024c90f01d21224373890c807b066403f400f87d6003c0c24035868200d2015c01504dd00766d780cc80370e5c1fa401780b2006c015801d1c6e005a00dc2ef007a006c71b804a804f009c14481d30372020c1778049026e1e1c0754083835603c40ab8f2302bd009e041802705de23bc47d8e371185009e01389f109e22592041c04913ce27e43c389668103)) (q (ReplayFast.packedGroup 4 0xcc1c580ae80033d6c80781c50002097c0078015003e3a1a000d00f066e0cac7ad81d7006a3ba4006803304be07cc0f880010a9e08d43f58023000617fc32b8009022a3984556807b03523e1c19c80ed194e006c00b4009801a403c19b8001046a3ba4019825f03e61fac001805300120a74158829080130034774900f0066097c0f98001046a1fac13480030a9e0094048899d0032013a001c023066e1c0401290bd1e6a44b47828f3b0afe00245568003196d002600482911fc244f2000c033000224a4805846280030114000401b84e2009a007c01d001d0066138806a802b0a04007401380620e0a002c0110062032a000c005003600bc00c8001017a008400980071db6005402f81db01f200e40b54015800e002c03c802d017a0052010c0bd0095006e2e286a4803300d4352400180c600041f8881d003200d4474801b11822b5c01c88dd1db60cdc2e8800e8037171400cc67511bd003e0078043201e0062007c3370036003c01088fb0032010400085c50052230a010c0350031003e0218019001e386480e4019803200ea007c02103ce010c7ad800e8043006c0108679008606fc007900f06560152010c043006e003c185893d00420fa477a401b91de121c4ff4019801e006c37e86f5003200941a08ffb005600341a182470912) (ReplayFast.packedGroup 1 0x100660012000c0010022001c019805700250006000800b0021000603f830b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23572 : (runProg 6 (evenMask 217) (s23572,get4 s23572 0) p23572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h44 h48 h76 h82 h86 h88 h90 h96 h100 h102 h108
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s23572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z948,Z5447,Z948,Z948⟩,⟨Z2083,Z7018,Z2083,Z2083⟩,Z2976⟩,⟨⟨(R u65 Z225 65),(R (R Z4816 u90 90) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5766 u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u44 Z2257 44),Z7171,(R u44 Z2257 44),(R u44 Z2257 44)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1417 u32 32),Z6520,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u49 Z2542 49),(R Z7509 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z685,Z5125,Z685,Z685⟩,⟨Z1828,Z6815,Z1828,Z1828⟩,⟨Z2753,Z7727,Z2753,Z2753⟩,Z3572⟩⟩,⟨⟨⟨Z35,(R Z4093 u76 76),Z35,Z35⟩,⟨Z977,Z5506,Z977,Z977⟩,⟨Z2135,Z7074,Z2135,Z2135⟩,(R Z3013 u90 90)⟩,⟨⟨(R u86 Z281 86),(R Z4860 u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1274,Z5862,Z1274,Z1274⟩,⟨Z2343,Z7321,Z2343,Z2343⟩,Z3198⟩,⟨⟨Z476,(R Z4995 u76 76),Z476,Z476⟩,⟨Z1491,Z6715,Z1491,Z1491⟩,⟨(R u113 Z2621 113),(R Z7550 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3359⟩,⟨⟨Z712,Z5181,Z712,Z712⟩,⟨(R Z1922 u102 102),Z6853,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z7817,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4739 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z1012 82),(R (R Z5545 u90 90) u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2168,Z7107,Z2168,Z2168⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z341 79),(R Z4904 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1307,Z6080,Z1307,Z1307⟩,⟨Z2367,Z7380,Z2367,Z2367⟩,Z3224⟩,⟨⟨(R u15 Z518 15),(R Z5036 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z6745,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2668,Z7603,Z2668,Z2668⟩,Z3451⟩,⟨⟨(R u79 Z742 79),Z5240,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2004,Z6890,Z2004,Z2004⟩,Z2878,Z3756⟩⟩,⟨⟨⟨Z160,Z4762,Z160,Z160⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5615 u100 100),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R Z2240 u108 108),Z7127,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3112⟩,⟨⟨Z380,(R Z4930 u76 76),Z380,Z380⟩,⟨(R Z1388 u95 95),Z6288,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2513 49),Z7462,(R u49 Z2513 49),(R u49 Z2513 49)⟩,(R u127 Z3254 127)⟩,⟨⟨Z618,Z5066,Z618,Z618⟩,⟨Z1765,Z6785,Z1765,Z1765⟩,⟨(R Z2698 u100 100),Z7663,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3519⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5306,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u48 (R u38 Z2041 38) 48),(R Z6956 u88 88),(R u48 (R u38 Z2041 38) 48),(R u48 (R u38 Z2041 38) 48)⟩,(R Z2911 u88 88),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z952,(R Z5466 u100 100),Z952,Z952⟩,⟨Z2110,Z7032,Z2110,Z2110⟩,Z2984⟩,⟨⟨(R u65 Z238 65),(R Z4825 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1192,(R Z5772 u100 100),Z1192,Z1192⟩,⟨(R u48 (R u44 Z2261 44) 48),Z7304,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4974 u76 76) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1429,Z6596,Z1429,Z1429⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z7519 u88 88),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3319⟩,⟨⟨Z691,(R Z5149 u100 100),Z691,Z691⟩,⟨(R u44 (R u34 Z1832 34) 44),Z6820,(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,⟨Z2781,Z7731,Z2781,Z2781⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4184,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z987,(R Z5513 u90 90),Z987,Z987⟩,⟨(R u44 Z2140 44),(R Z7084 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R Z3017 u90 90)⟩,⟨⟨(R u86 Z290 86),(R Z4866 u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5968,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2348,Z7340,Z2348,Z2348⟩,Z3208⟩,⟨⟨Z483,(R Z5000 u76 76),Z483,Z483⟩,⟨(R Z1497 u95 95),Z6723,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2632 113),(R Z7561 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3378⟩,⟨⟨Z716,Z5191,Z716,Z716⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6861,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u127 Z2841 127),Z7830,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4745 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1037,(R Z5566 u90 90),Z1037,Z1037⟩,⟨(R (R Z2183 u98 98) u108 108),Z7112,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3071⟩,⟨⟨Z349,(R Z4913 u76 76),Z349,Z349⟩,⟨Z1350,Z6100,Z1350,Z1350⟩,⟨(R (R Z2396 u102 102) u112 112),Z7396,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3228⟩,⟨⟨(R u15 Z531 15),(R Z5041 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6765 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2673,Z7614,Z2673,Z2673⟩,Z3458⟩,⟨⟨(R u79 Z747 79),Z5255,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,Z6899,Z2015,Z2015⟩,Z2885,Z3761⟩⟩,⟨⟨⟨Z165,(R Z4770 u90 90),Z165,Z165⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5651,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u44 Z2245 44),Z7149,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R Z3120 u108 108)⟩,⟨⟨Z392,(R Z4936 u76 76),Z392,Z392⟩,⟨(R Z1393 u95 95),Z6344,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z7467,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z645 79),(R Z5092 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1809,(R Z6794 u88 88),Z1809,Z1809⟩,⟨(R u49 Z2707 49),Z7670,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3525⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5419 u90 90),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u48 (R u38 Z2045 38) 48),Z6974,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,(R u49 Z2932 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u81 81),(R Z5472 u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2116,Z7055,Z2116,Z2116⟩,Z2991⟩,⟨⟨Z249,Z4835,Z249,Z249⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5787 u100 100),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2319 u47 47),(R Z7312 u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3175⟩,⟨⟨(R u65 Z452 65),(R Z4979 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,Z6620,Z1452,Z1452⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7536 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3325⟩,⟨⟨Z695,(R Z5155 u100 100),Z695,Z695⟩,⟨(R u44 Z1838 44),Z6827,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u86 Z2792 86),Z7799,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4584 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z998 82),(R Z5520 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2146,(R Z7093 u88 88),Z2146,Z2146⟩,(R u63 Z3031 63)⟩,⟨⟨(R u15 Z308 15),Z4887,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,Z6040,Z1291,Z1291⟩,⟨(R u48 Z2352 48),Z7346,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3214⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5016 u76 76) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1510,Z6732,Z1510,Z1510⟩,⟨(R u113 Z2636 113),(R Z7565 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3399⟩,⟨⟨Z720,Z5220,Z720,Z720⟩,⟨(R u38 (R u34 Z1936 34) 38),Z6868,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u127 Z2850 127),Z7851,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4750 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R Z5576 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2188 u98 98) u108 108),Z7117,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3089⟩,⟨⟨Z365,(R Z4918 u76 76),Z365,Z365⟩,⟨Z1366,Z6156,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7408 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z556 79),(R Z5049 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z6772,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨Z2684,Z7629,Z2684,Z2684⟩,Z3465⟩,⟨⟨(R u79 Z753 79),(R Z5274 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2028,Z6929,Z2028,Z2028⟩,Z2896,Z3765⟩⟩,⟨⟨⟨Z179,Z4782,Z179,Z179⟩,⟨Z1129,(R Z5670 u100 100),Z1129,Z1129⟩,⟨(R u48 (R u44 Z2249 44) 48),Z7156,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,Z3124⟩,⟨⟨(R Z403 u88 88),(R (R Z4956 u76 76) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1398,(R Z6388 u88 88),Z1398,Z1398⟩,⟨(R u113 Z2528 113),(R Z7494 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z656 79),(R Z5102 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1815 u100 100),(R Z6799 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),Z7705,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3545⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5426 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u48 Z2050 48),Z6984,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u113 Z2947 113),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u81 81),Z5493,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2130,Z7066,Z2130,Z2130⟩,Z3002⟩,⟨⟨(R u38 Z262 38),Z4842,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1248,Z5841,Z1248,Z1248⟩,⟨Z2329,(R Z7317 u88 88),Z2329,Z2329⟩,Z3194⟩,⟨⟨Z470,(R Z4988 u76 76),Z470,Z470⟩,⟨Z1471,Z6696,Z1471,Z1471⟩,⟨Z2594,(R Z7544 u88 88),Z2594,Z2594⟩,Z3352⟩,⟨⟨Z706,Z5173,Z706,Z706⟩,⟨Z1913,Z6836,Z1913,Z1913⟩,⟨Z2806,Z7812,Z2806,Z2806⟩,Z3596⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4734 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1005,(R Z5529 u90 90),Z1005,Z1005⟩,⟨(R u44 Z2152 44),Z7101,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z331 79),Z4897,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1298,Z6056,Z1298,Z1298⟩,⟨(R u48 (R u38 Z2362 38) 48),Z7370,(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,Z3220⟩,⟨⟨(R Z510 u90 90),(R Z5029 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u96 Z1530 96),Z6737,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2664,Z7581,Z2664,Z2664⟩,Z3417⟩,⟨⟨(R u15 Z731 15),(R Z5228 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6881,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,Z2860,Z3697⟩⟩,⟨⟨⟨Z139,Z4755,Z139,Z139⟩,⟨(R u86 Z1057 86),Z5591,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2230,Z7122,Z2230,Z2230⟩,Z3101⟩,⟨⟨Z376,(R (R Z4923 u76 76) u90 90),Z376,Z376⟩,⟨Z1371,Z6252,Z1371,Z1371⟩,⟨(R u48 (R Z2478 u47 47) 48),Z7422,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u44 Z580 44),(R Z5056 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6777,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),Z7639,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3501⟩,⟨⟨(R u15 Z759 15),Z5295,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z2033 38),(R Z6948 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R Z2907 u88 88),Z3793⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4810,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1155,Z5696,Z1155,Z1155⟩,⟨(R u48 (R u44 Z2253 44) 48),Z7167,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z408 1),(R Z4964 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,Z6444,Z1408,Z1408⟩,⟨(R u113 Z2534 113),(R Z7500 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z660 79),(R Z5112 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u34 Z1821 34),(R Z6804 u88 88),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2743 113),Z7714,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3553⟩,⟨⟨Z922,Z5438,Z922,Z922⟩,⟨(R (R Z2079 u100 100) u102 102),Z7012,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u113 Z2956 113),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z949,Z5449,Z949,Z949⟩,⟨Z2086,Z7019,Z2086,Z2086⟩,Z2977⟩,⟨⟨(R u65 Z227 65),(R Z4819 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5768 u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u44 Z2258 44),Z7172,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z4971 u76 76) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1418,Z6528,Z1418,Z1418⟩,⟨(R u49 Z2543 49),(R Z7510 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z688,(R Z5128 u100 100),Z688,Z688⟩,⟨(R u44 (R u34 Z1829 34) 44),Z6816,(R u44 (R u34 Z1829 34) 44),(R u44 (R u34 Z1829 34) 44)⟩,⟨Z2764,Z7728,Z2764,Z2764⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4096 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,Z5508,Z978,Z978⟩,⟨Z2136,Z7080,Z2136,Z2136⟩,(R Z3014 u90 90)⟩,⟨⟨Z284,(R Z4861 u100 100),Z284,Z284⟩,⟨Z1277,Z5867,Z1277,Z1277⟩,⟨Z2344,Z7329,Z2344,Z2344⟩,Z3200⟩,⟨⟨Z478,(R Z4996 u76 76),Z478,Z478⟩,⟨(R Z1494 u95 95),(R Z6717 u88 88),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2622 113),(R Z7551 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3372⟩,⟨⟨Z713,Z5185,Z713,Z713⟩,⟨Z1923,Z6854,Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z7819,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4741 u76 76) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1016,(R (R Z5548 u90 90) u100 100),Z1016,Z1016⟩,⟨Z2169,Z7109,Z2169,Z2169⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z343 79),(R Z4906 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1310 u18 18),Z6088,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u38 Z2368 38),Z7381,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3225⟩,⟨⟨(R u15 Z524 15),(R Z5037 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u96 Z1542 96),Z6746,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2670,Z7604,Z2670,Z2670⟩,Z3452⟩,⟨⟨(R u79 Z743 79),Z5245,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2006,Z6893,Z2006,Z2006⟩,Z2882,Z3758⟩⟩,⟨⟨⟨Z161,Z4763,Z161,Z161⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5616 u100 100),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2241,Z7143,Z2241,Z2241⟩,Z3115⟩,⟨⟨Z383,(R Z4931 u76 76),Z383,Z383⟩,⟨(R Z1389 u95 95),Z6292,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2514 49),Z7464,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z621 15),Z5070,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1788 u33 33),Z6790,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2699 u100 100),Z7664,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3521⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5310,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u38 Z2042 38),(R Z6957 u88 88),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z2912,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z960,(R Z5467 u100 100),Z960,Z960⟩,⟨Z2112,Z7034,Z2112,Z2112⟩,Z2986⟩,⟨⟨(R u65 Z239 65),(R Z4828 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,(R Z5773 u100 100),Z1201,Z1201⟩,⟨(R u44 Z2262 44),(R Z7307 u88 88),(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4976 u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1438 96),Z6600,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z7520 u88 88),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3320⟩,⟨⟨Z692,(R Z5150 u100 100),Z692,Z692⟩,⟨(R u44 (R u34 Z1833 34) 44),Z6821,(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,⟨(R u86 Z2783 86),Z7732,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3586⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4313 u90 90),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z988,(R Z5514 u90 90),Z988,Z988⟩,⟨(R u34 Z2141 34),(R Z7088 u88 88),(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3018⟩,⟨⟨(R Z295 u102 102),(R Z4867 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5996,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u48 Z2349 48),Z7341,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3209⟩,⟨⟨Z484,(R (R Z5013 u76 76) u100 100),Z484,Z484⟩,⟨Z1500,Z6724,Z1500,Z1500⟩,⟨(R u113 Z2633 113),(R Z7562 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3392⟩,⟨⟨Z717,Z5192,Z717,Z717⟩,⟨(R u38 (R u34 Z1931 34) 38),Z6865,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u127 Z2846 127),Z7832,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4746 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,(R Z5569 u90 90),Z1038,Z1038⟩,⟨(R (R Z2184 u98 98) u108 108),Z7114,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,(R u44 Z3085 44)⟩,⟨⟨Z353,(R Z4914 u76 76),Z353,Z353⟩,⟨Z1362,Z6108,Z1362,Z1362⟩,⟨(R Z2397 u112 112),Z7397,(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3229⟩,⟨⟨(R u79 Z550 79),(R Z5044 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1644 96),Z6767,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2678,Z7617,Z2678,Z2678⟩,Z3460⟩,⟨⟨(R u79 Z748 79),(R Z5269 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2022,Z6900,Z2022,Z2022⟩,Z2886,Z3762⟩⟩,⟨⟨⟨Z166,Z4772,Z166,Z166⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5652,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u44 Z2246 44),Z7150,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3121 u108 108)⟩,⟨⟨Z394,(R (R Z4952 u76 76) u90 90),Z394,Z394⟩,⟨Z1394,(R Z6360 u88 88),Z1394,Z1394⟩,⟨(R u113 Z2525 113),Z7470,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z646 79),Z5095,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1812 u100 100),(R Z6795 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2713 49),Z7671,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5421 u90 90) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2046 38),Z6975,(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u113 Z2940 113),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z965 u81 81),Z5486,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2122,Z7056,Z2122,Z2122⟩,Z2992⟩,⟨⟨(R u38 Z251 38),Z4836,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1235,(R Z5788 u100 100),Z1235,Z1235⟩,⟨Z2326,(R Z7313 u88 88),Z2326,Z2326⟩,Z3177⟩,⟨⟨Z455,(R (R Z4981 u76 76) u100 100),Z455,Z455⟩,⟨Z1455,Z6624,Z1455,Z1455⟩,⟨(R u113 Z2572 113),(R Z7537 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3327⟩,⟨⟨Z697,(R Z5156 u100 100),Z697,Z697⟩,⟨Z1871,Z6830,Z1871,Z1871⟩,⟨(R u86 Z2794 86),Z7800,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3593⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4685,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z999 82),(R (R Z5522 u90 90) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u44 (R u34 Z2147 34) 44),(R Z7094 u88 88),(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,(R u63 Z3036 63)⟩,⟨⟨(R u15 Z309 15),Z4888,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,Z6044,Z1292,Z1292⟩,⟨(R u48 (R u38 Z2359 38) 48),Z7350,(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,Z3215⟩,⟨⟨(R Z507 u76 76),(R (R Z5018 u76 76) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1519,(R Z6734 u88 88),Z1519,Z1519⟩,⟨Z2645,(R Z7566 u88 88),Z2645,Z2645⟩,Z3412⟩,⟨⟨Z721,(R Z5222 u90 90),Z721,Z721⟩,⟨(R u38 (R u34 Z1937 34) 38),Z6872,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u127 Z2852 127),Z7852,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4751,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1051 86),(R Z5580 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2189,Z7119,Z2189,Z2189⟩,(R u44 Z3091 44)⟩,⟨⟨Z367,(R Z4919 u76 76),Z367,Z367⟩,⟨Z1367,Z6164,Z1367,Z1367⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7409 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z557 79),(R Z5050 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6773,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2686,Z7631,Z2686,Z2686⟩,Z3467⟩,⟨⟨(R u79 Z755 79),(R Z5275 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,Z6930,Z2029,Z2029⟩,Z2897,Z3769⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4783,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1130,(R Z5671 u100 100),Z1130,Z1130⟩,⟨(R u44 Z2250 44),Z7157,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u63 Z3125 63)⟩,⟨⟨(R Z404 u88 88),(R Z4959 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1402,(R Z6396 u88 88),Z1402,Z1402⟩,⟨(R u113 Z2530 113),(R Z7497 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5105 u90 90) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,(R Z6800 u88 88),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z7708,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3547⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z5428 u90 90),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2066,Z6989,Z2066,Z2066⟩,(R u113 Z2952 113),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4044,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z5497,Z970,Z970⟩,⟨Z2131,Z7067,Z2131,Z2131⟩,Z3003⟩,⟨⟨(R Z268 u22 22),Z4843,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1259,Z5846,Z1259,Z1259⟩,⟨Z2330,(R Z7318 u88 88),Z2330,Z2330⟩,Z3195⟩,⟨⟨Z471,(R Z4989 u76 76),Z471,Z471⟩,⟨Z1478,Z6700,Z1478,Z1478⟩,⟨(R u49 Z2597 49),(R Z7546 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3353⟩,⟨⟨Z707,Z5175,Z707,Z707⟩,⟨(R Z1918 u102 102),Z6837,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2811 63),Z7813,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3601⟩⟩,⟨⟨⟨Z88,(R Z4736 u76 76),Z88,Z88⟩,⟨Z1006,(R Z5531 u90 90),Z1006,Z1006⟩,⟨(R u34 Z2153 34),Z7104,(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z334 79),Z4901,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1300,Z6060,Z1300,Z1300⟩,⟨(R u48 (R u38 Z2363 38) 48),Z7374,(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,Z3221⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5031 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u86 Z1534 86),Z6739,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2665,Z7585,Z2665,Z2665⟩,Z3418⟩,⟨⟨(R u15 Z732 15),(R Z5232 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1977,Z6882,Z1977,Z1977⟩,Z2871,Z3729⟩⟩,⟨⟨⟨Z141,Z4756,Z141,Z141⟩,⟨(R u86 Z1058 86),Z5595,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2236 u108 108),Z7124,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3106⟩,⟨⟨Z377,(R Z4924 u76 76),Z377,Z377⟩,⟨Z1375,Z6260,Z1375,Z1375⟩,⟨(R u49 Z2509 49),Z7426,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u44 Z581 44),Z5058,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6778,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2695,Z7641,Z2695,Z2695⟩,Z3505⟩,⟨⟨(R u15 Z760 15),Z5296,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z2034 38),(R Z6951 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R Z2908 u88 88),Z3794⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4811,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1168,Z5700,Z1168,Z1168⟩,⟨(R u48 (R u44 Z2254 44) 48),Z7168,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,(R u63 Z3139 63)⟩,⟨⟨(R u1 Z414 1),(R Z4965 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1409,Z6445,Z1409,Z1409⟩,⟨(R u113 Z2535 113),(R Z7504 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z669,(R Z5114 u90 90),Z669,Z669⟩,⟨(R u34 Z1822 34),(R Z6805 u88 88),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2744 113),Z7715,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3559⟩,⟨⟨Z939,Z5441,Z939,Z939⟩,⟨(R (R Z2080 u102 102) u112 112),Z7013,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u113 Z2958 113),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,Z5451,Z950,Z950⟩,⟨Z2087,Z7020,Z2087,Z2087⟩,Z2978⟩,⟨⟨(R u65 Z233 65),(R Z4820 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1188,(R Z5769 u100 100),Z1188,Z1188⟩,⟨(R u48 (R u44 Z2259 44) 48),(R Z7293 u88 88),(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4972 u76 76) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1425 96),Z6532,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z7515 u88 88),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3317⟩,⟨⟨Z689,Z5135,Z689,Z689⟩,⟨(R u34 Z1830 34),Z6817,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u38 Z2767 38),Z7729,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4100 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R Z5509 u90 90),Z979,Z979⟩,⟨(R u44 (R u34 Z2138 34) 44),Z7081,(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,(R Z3015 u90 90)⟩,⟨⟨(R u86 Z285 86),(R Z4862 u100 100),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1280,Z5872,Z1280,Z1280⟩,⟨Z2345,Z7331,Z2345,Z2345⟩,Z3201⟩,⟨⟨Z481,(R Z4997 u76 76),Z481,Z481⟩,⟨(R Z1495 u95 95),Z6719,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2623 113),(R Z7554 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3375⟩,⟨⟨Z714,Z5186,Z714,Z714⟩,⟨(R u38 (R u34 Z1925 34) 38),Z6856,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u127 Z2837 127),Z7828,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4743 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1021 u88 88),(R (R Z5549 u90 90) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2172,Z7110,Z2172,Z2172⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4907 u76 76) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z6092,Z1341,Z1341⟩,⟨Z2380,Z7392,Z2380,Z2380⟩,Z3226⟩,⟨⟨(R u15 Z525 15),(R Z5039 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6747,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2671,Z7609,Z2671,Z2671⟩,Z3454⟩,⟨⟨(R u79 Z744 79),(R Z5248 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2007,Z6894,Z2007,Z2007⟩,Z2883,Z3759⟩⟩,⟨⟨⟨Z163,Z4766,Z163,Z163⟩,⟨(R u86 Z1110 86),Z5632,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z7144,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,(R Z3118 u108 108)⟩,⟨⟨Z386,(R Z4934 u76 76),Z386,Z386⟩,⟨(R Z1390 u95 95),Z6308,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2515 49),Z7465,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z622 15),(R Z5088 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1789 u33 33),Z6791,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2700,Z7665,Z2700,Z2700⟩,Z3522⟩,⟨⟨(R u79 Z786 79),Z5312,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2043 38),Z6969,(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u49 Z2920 49),Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3878,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z961,(R Z5470 u100 100),Z961,Z961⟩,⟨Z2113,Z7036,Z2113,Z2113⟩,Z2989⟩,⟨⟨Z244,Z4831,Z244,Z244⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5777 u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u44 Z2266 44),(R Z7308 u88 88),(R u44 Z2266 44),(R u44 Z2266 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4977 u76 76) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6604,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2568 113),(R Z7521 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3323⟩,⟨⟨Z693,(R Z5151 u100 100),Z693,Z693⟩,⟨(R u34 Z1834 34),Z6822,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u86 Z2788 86),Z7773,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3587⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4369 u90 90),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z989,(R Z5515 u90 90),Z989,Z989⟩,⟨(R u34 Z2144 34),(R Z7091 u88 88),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R u63 Z3024 63)⟩,⟨⟨Z300,Z4881,Z300,Z300⟩,⟨(R (R Z1286 u81 81) u90 90),Z6000,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u48 (R u38 Z2350 38) 48),Z7344,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,Z3210⟩,⟨⟨Z485,(R (R Z5014 u76 76) u100 100),Z485,Z485⟩,⟨Z1506,Z6728,Z1506,Z1506⟩,⟨(R u113 Z2634 113),(R Z7563 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3395⟩,⟨⟨Z718,(R Z5208 u90 90),Z718,Z718⟩,⟨(R u38 Z1932 38),Z6866,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2847 127),Z7839,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4748 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1044 u22 22),(R Z5571 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2186 u98 98) u108 108),Z7115,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3086⟩,⟨⟨Z356,(R Z4915 u76 76),Z356,Z356⟩,⟨Z1363,Z6136,Z1363,Z1363⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7403 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z551 79),(R Z5045 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1645 96),Z6768,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2680,Z7622,Z2680,Z2680⟩,Z3463⟩,⟨⟨(R u79 Z750 79),(R Z5270 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2024,(R Z6918 u88 88),Z2024,Z2024⟩,Z2888,Z3763⟩⟩,⟨⟨⟨Z167,(R Z4774 u100 100),Z167,Z167⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5665 u100 100),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u48 (R u44 Z2247 44) 48),Z7151,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,(R Z3122 u108 108)⟩,⟨⟨Z397,(R Z4953 u76 76),Z397,Z397⟩,⟨Z1396,(R Z6368 u88 88),Z1396,Z1396⟩,⟨(R u113 Z2526 113),Z7488,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z647 79),Z5099,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1813 u100 100),(R Z6797 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),Z7683,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5424 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u48 Z2047 48),Z6978,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u113 Z2943 113),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u81 81),Z5488,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2125,Z7057,Z2125,Z2125⟩,Z2994⟩,⟨⟨Z258,Z4837,Z258,Z258⟩,⟨Z1236,Z5837,Z1236,Z1236⟩,⟨Z2327,(R Z7314 u88 88),Z2327,Z2327⟩,Z3182⟩,⟨⟨Z459,(R Z4984 u76 76),Z459,Z459⟩,⟨Z1469,Z6668,Z1469,Z1469⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7539 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3328⟩,⟨⟨Z702,Z5170,Z702,Z702⟩,⟨(R u38 Z1873 38),Z6832,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u86 Z2797 86),Z7801,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1000 82),(R Z5525 u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u44 (R u34 Z2150 34) 44),Z7098,(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u15 Z320 15),Z4892,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1294,(R Z6048 u88 88),Z1294,Z1294⟩,⟨(R u48 Z2360 48),Z7351,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3216⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5019 u76 76) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1526 u22 22) u32 32),Z6735,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2647,Z7571,Z2647,Z2647⟩,Z3413⟩,⟨⟨(R u15 Z727 15),(R Z5223 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6878,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,Z2855,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4753,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1052 86),(R Z5585 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2191 44),Z7120,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3093⟩,⟨⟨Z369,(R Z4920 u76 76),Z369,Z369⟩,⟨Z1369,Z6244,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7411,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R Z562 u76 76),(R Z5054 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z6775,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨Z2688,Z7632,Z2688,Z2688⟩,Z3498⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5276 u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2030,Z6938,Z2030,Z2030⟩,Z2899,Z3773⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4799 u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1153,Z5691,Z1153,Z1153⟩,⟨(R u44 Z2251 44),Z7159,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u63 Z3126 63)⟩,⟨⟨(R Z405 u88 88),(R Z4961 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1403,Z6416,Z1403,Z1403⟩,⟨(R u113 Z2531 113),(R Z7498 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 Z658 79),(R Z5109 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u34 Z1819 34),(R Z6802 u88 88),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2738 113),Z7709,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3550⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5430 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6990,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,(R u113 Z2953 113),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4053 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,Z5498,Z975,Z975⟩,⟨Z2133,Z7069,Z2133,Z2133⟩,Z3005⟩,⟨⟨Z275,Z4846,Z275,Z275⟩,⟨Z1260,Z5852,Z1260,Z1260⟩,⟨Z2338,(R Z7319 u88 88),Z2338,Z2338⟩,Z3196⟩,⟨⟨Z472,(R (R Z4992 u76 76) u100 100),Z472,Z472⟩,⟨Z1479,Z6704,Z1479,Z1479⟩,⟨(R u49 Z2598 49),(R Z7548 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3355⟩,⟨⟨Z708,Z5176,Z708,Z708⟩,⟨(R Z1919 u102 102),Z6838,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),Z7815,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4737 u76 76) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1010 82),(R (R Z5543 u90 90) u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u34 Z2154 34),Z7105,(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z335 79),Z4902,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1301,Z6068,Z1301,Z1301⟩,⟨(R u48 Z2364 48),Z7375,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3222⟩,⟨⟨(R u15 Z513 15),(R Z5034 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u86 Z1535 86),Z6741,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2666,Z7586,Z2666,Z2666⟩,Z3420⟩,⟨⟨(R u15 Z735 15),(R Z5234 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2001 u47 47),Z6883,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2872,Z3733⟩⟩,⟨⟨⟨Z158,(R Z4758 u100 100),Z158,Z158⟩,⟨(R Z1075 u81 81),(R Z5610 u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2237 u108 108),Z7125,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3108⟩,⟨⟨Z378,(R Z4925 u76 76),Z378,Z378⟩,⟨Z1376,Z6272,Z1376,Z1376⟩,⟨(R u49 Z2510 49),Z7436,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u44 Z585 44),(R Z5059 u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6779 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2696 u100 100),Z7653,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3506⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5297,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u48 Z2038 48),(R Z6952 u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2909 u88 88),Z3799⟩⟩,⟨⟨⟨Z194,(R Z4813 u90 90),Z194,Z194⟩,⟨(R (R Z1176 u88 88) u95 95),Z5707,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z7169,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z4966 u76 76) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,Z6460,Z1410,Z1410⟩,⟨(R u113 Z2537 113),(R Z7505 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z671,(R Z5117 u100 100),Z671,Z671⟩,⟨(R u44 Z1826 44),Z6807,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2745 113),Z7716,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3563⟩,⟨⟨Z940,Z5442,Z940,Z940⟩,⟨(R (R Z2081 u100 100) u112 112),Z7014,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z2961,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z951,Z5452,Z951,Z951⟩,⟨(R Z2107 u33 33),Z7021,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2981⟩,⟨⟨(R u65 Z237 65),(R Z4823 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1189,(R Z5771 u100 100),Z1189,Z1189⟩,⟨(R u48 (R u44 Z2260 44) 48),Z7299,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4973 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1427 96),Z6580,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2546 49),(R Z7518 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3318⟩,⟨⟨Z690,Z5136,Z690,Z690⟩,⟨(R u34 Z1831 34),Z6818,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R Z2775 u22 22),Z7730,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3579⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4116 u76 76),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z980,(R (R Z5511 u90 90) u100 100),Z980,Z980⟩,⟨(R u44 Z2139 44),(R Z7083 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R Z3016 u90 90)⟩,⟨⟨(R u86 Z287 86),(R Z4865 u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5956,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2347,Z7335,Z2347,Z2347⟩,Z3203⟩,⟨⟨Z482,(R Z4999 u76 76),Z482,Z482⟩,⟨(R Z1496 u95 95),Z6720,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2624 113),(R Z7555 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3376⟩,⟨⟨Z715,Z5190,Z715,Z715⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6860,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u127 Z2840 127),Z7829,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4744 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R (R Z5550 u90 90) u100 100),Z1023,Z1023⟩,⟨Z2181,Z7111,Z2181,Z2181⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z4911 u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z6096,Z1343,Z1343⟩,⟨Z2381,Z7395,Z2381,Z2381⟩,Z3227⟩,⟨⟨(R u15 Z529 15),(R Z5040 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6764,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2672,Z7611,Z2672,Z2672⟩,Z3456⟩,⟨⟨(R u79 Z746 79),Z5251,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2009,Z6897,Z2009,Z2009⟩,Z2884,Z3760⟩⟩,⟨⟨⟨Z164,Z4767,Z164,Z164⟩,⟨(R u86 Z1111 86),Z5650,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 Z2244 44),Z7145,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3119⟩,⟨⟨Z390,(R Z4935 u76 76),Z390,Z390⟩,⟨(R Z1392 u95 95),Z6336,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2518 49),Z7466,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z634 15),Z5089,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,(R Z6793 u88 88),Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z7669,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3524⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5418 u90 90),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u48 (R u38 Z2044 38) 48),Z6970,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,(R u49 Z2921 49),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z963,(R Z5471 u100 100),Z963,Z963⟩,⟨Z2115,(R Z7054 u88 88),Z2115,Z2115⟩,Z2990⟩,⟨⟨Z247,Z4833,Z247,Z247⟩,⟨(R Z1205 u22 22),(R Z5786 u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2318 u47 47),(R Z7309 u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4978 u76 76) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z6616,Z1447,Z1447⟩,⟨(R u113 Z2569 113),(R Z7532 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3324⟩,⟨⟨Z694,(R Z5154 u100 100),Z694,Z694⟩,⟨Z1837,Z6826,Z1837,Z1837⟩,⟨Z2790,Z7779,Z2790,Z2790⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4568 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,(R Z5518 u90 90),Z990,Z990⟩,⟨(R u34 Z2145 34),(R Z7092 u88 88),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u15 Z305 15),Z4883,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1289,Z6032,Z1289,Z1289⟩,⟨(R u48 Z2351 48),Z7345,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3211⟩,⟨⟨Z492,(R (R Z5015 u76 76) u100 100),Z492,Z492⟩,⟨Z1507,Z6729,Z1507,Z1507⟩,⟨(R u113 Z2635 113),(R Z7564 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3397⟩,⟨⟨Z719,(R Z5212 u100 100),Z719,Z719⟩,⟨(R u38 (R u34 Z1935 34) 38),Z6867,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u127 Z2849 127),Z7850,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4749 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),(R Z5574 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2187 u98 98),Z7116,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u44 Z3087 44)⟩,⟨⟨Z359,(R Z4916 u76 76),Z359,Z359⟩,⟨Z1364,Z6140,Z1364,Z1364⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7404 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z555 79),(R Z5046 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6771,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2682,Z7628,Z2682,Z2682⟩,Z3464⟩,⟨⟨(R u79 Z751 79),(R Z5271 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2027,Z6925,Z2027,Z2027⟩,Z2891,Z3764⟩⟩,⟨⟨⟨Z173,Z4777,Z173,Z173⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5669 u100 100),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z7155,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,(R Z3123 u108 108)⟩,⟨⟨(R Z400 u88 88),(R Z4954 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1397,(R Z6372 u88 88),Z1397,Z1397⟩,⟨(R u113 Z2527 113),(R Z7489 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z648 79),Z5100,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1814 u100 100),(R Z6798 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),Z7702,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5425 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u48 Z2048 48),Z6980,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u113 Z2946 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u81 81),Z5492,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2128,Z7065,Z2128,Z2128⟩,Z2997⟩,⟨⟨(R u38 Z260 38),(R Z4839 u100 100),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1247,Z5840,Z1247,Z1247⟩,⟨Z2328,(R Z7316 u88 88),Z2328,Z2328⟩,Z3185⟩,⟨⟨Z460,(R Z4985 u76 76),Z460,Z460⟩,⟨Z1470,Z6693,Z1470,Z1470⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7543 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3351⟩,⟨⟨Z703,Z5172,Z703,Z703⟩,⟨Z1911,Z6835,Z1911,Z1911⟩,⟨(R Z2800 u102 102),Z7805,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3595⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4733 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1004,(R Z5526 u90 90),Z1004,Z1004⟩,⟨(R u44 (R u34 Z2151 34) 44),Z7100,(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 Z328 79),Z4896,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1295,Z6052,Z1295,Z1295⟩,⟨(R u48 Z2361 48),Z7368,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3217⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5020 u76 76) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6736,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2656,Z7577,Z2656,Z2656⟩,Z3415⟩,⟨⟨(R u15 Z728 15),(R (R Z5225 u90 90) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6879,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,Z2859,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4754 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1053 86),(R Z5588 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2229,Z7121,Z2229,Z2229⟩,Z3099⟩,⟨⟨Z375,(R Z4922 u76 76),Z375,Z375⟩,⟨Z1370,Z6248,Z1370,Z1370⟩,⟨(R u48 (R u44 Z2466 44) 48),Z7415,(R u48 (R u44 Z2466 44) 48),(R u48 (R u44 Z2466 44) 48)⟩,(R u127 Z3248 127)⟩,⟨⟨Z579,(R Z5055 u76 76),Z579,Z579⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z6776,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2691,Z7635,Z2691,Z2691⟩,Z3500⟩,⟨⟨Z758,Z5292,Z758,Z758⟩,⟨(R u48 (R u38 Z2032 38) 48),Z6939,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,Z2902,Z3774⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4803 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1154,Z5692,Z1154,Z1154⟩,⟨(R u44 Z2252 44),Z7162,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u63 Z3127 63)⟩,⟨⟨Z406,(R Z4963 u76 76),Z406,Z406⟩,⟨Z1404,Z6436,Z1404,Z1404⟩,⟨(R u113 Z2532 113),(R Z7499 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z659 79),(R Z5110 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u44 (R u34 Z1820 34) 44),(R Z6803 u88 88),(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,⟨(R u113 Z2739 113),Z7710,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3551⟩,⟨⟨Z917,Z5436,Z917,Z917⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z7009,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R u113 Z2955 113),Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4084 u76 76) u100 100),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z976,Z5500,Z976,Z976⟩,⟨Z2134,Z7071,Z2134,Z2134⟩,Z3008⟩,⟨⟨(R u86 Z276 86),Z4847,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1273,Z5860,Z1273,Z1273⟩,⟨Z2340,Z7320,Z2340,Z2340⟩,Z3197⟩,⟨⟨Z475,(R Z4994 u76 76),Z475,Z475⟩,⟨Z1480,Z6712,Z1480,Z1480⟩,⟨(R u49 Z2610 49),(R Z7549 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3357⟩,⟨⟨Z709,Z5177,Z709,Z709⟩,⟨(R Z1920 u102 102),Z6849,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z7816,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4738 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1011 82),(R (R Z5544 u90 90) u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u34 Z2156 34),Z7106,(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z340 79),Z4903,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1304,Z6072,Z1304,Z1304⟩,⟨(R u38 Z2366 38),Z7379,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3223⟩,⟨⟨(R u15 Z517 15),(R Z5035 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 (R u86 Z1540 86) 96),Z6744,(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨Z2667,Z7587,Z2667,Z2667⟩,Z3434⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5237 u100 100),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z2002 u47 47),Z6889,(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z2875,Z3735⟩⟩,⟨⟨⟨Z159,Z4761,Z159,Z159⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5614 u100 100),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R Z2238 u108 108),Z7126,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3110⟩,⟨⟨Z379,(R (R Z4927 u76 76) u100 100),Z379,Z379⟩,⟨Z1382,Z6280,Z1382,Z1382⟩,⟨(R u49 Z2511 49),Z7461,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3253 127)⟩,⟨⟨Z586,(R Z5063 u100 100),Z586,Z586⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6782,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R Z2697 u100 100),Z7660,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3517⟩,⟨⟨(R u15 Z763 15),Z5301,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u48 Z2039 48),(R Z6955 u88 88),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2910 u88 88),Z3800⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4814 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5765 u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u44 Z2256 44),Z7170,(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z4967 u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1414,Z6500,Z1414,Z1414⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7508 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z677,Z5124,Z677,Z677⟩,⟨(R u44 Z1827 44),Z6809,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2750,Z7717,Z2750,Z2750⟩,Z3566⟩,⟨⟨Z941,(R Z5444 u100 100),Z941,Z941⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z7015,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,Z2965,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23572 ok23572)
