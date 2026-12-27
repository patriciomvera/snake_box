import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s35103 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 990907372917112880) (lf 57349)) (node (lf 3557105669) (lf 92369446043676) (lf 3557105669) (lf 3557105669)) (node (lf 127007486173319) (lf 1044916484390510612) (lf 127007486173319) (lf 127007486173319)) (node (lf 1908841) (lf 7674512144379207122956) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3260753) (lf 8117459206319666413624) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 954858784151732270) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125265038) (lf 122609103093808) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663541456) (lf 945832894810177548) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161191059) (lf 13087408144) (lf 9002947965552190685254) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 113261912113206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 1004411581171810364) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554793) (lf 8117450179329202356244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569869) (lf 7822284257551779889168) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 860285394758287372) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 990902975072010314) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056431) (lf 945847188461338662) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1204363) (lf 3178801) (lf 828760195219259442) (lf 1204363)) (node (lf 127005875314855) (lf 105563585773596) (lf 127005875314855) (lf 127005875314855)) (node (lf 860241) (lf 860290894061338662) (lf 860241) (lf 860241)) (node (lf 1117024664621449384) (lf 909804095509233676) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10537246859) (lf 3293533) (lf 945857084065988664) (lf 10537246859)) (node (lf 35737416572945) (lf 9150449847353957941294) (lf 35737416572945) (lf 35737416572945)) (node (lf 50033618214931) (lf 860288695843356722) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 6789167512429386874900) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840614172431630340) (lf 13826023502) (lf 8560280153176907939914) (lf 83418980840614172431630340)) (node (lf 35737953558569) (lf 113262583201856) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164807) (lf 891820491177246788) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 7748569341049868779540) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730829) (lf 1080949679992307736) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980123837) (lf 945860934504169484) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 990906280049344592) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 7748569353144496685098) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8560199075189475590194) (lf 1105927)) (node (lf 7046897705) (lf 7822203205952626606120) (lf 7046897705) (lf 7046897705)) (node (lf 14832771275) (lf 122606687453222) (lf 14832771275) (lf 14832771275)) (node (lf 1639371844329750628) (lf 7674674273965792755724) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11745239183) (lf 3342701) (lf 9002902924058358759484) (lf 11745239183)) (node (lf 133603213631667) (lf 1080963973643681844) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092909203) (lf 1044940128856637490) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576213) (lf 6789203541226405904404) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 9663873040) (lf 9003002015344788996178) (lf 12282159251)) (node (lf 94300641436780481776877608) (lf 9150548944137946316878) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 8120868889) (lf 1044942872669577284) (lf 8120868889) (lf 8120868889)) (node (lf 68727329366109) (lf 828753594659766310) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778255) (lf 100059182432280) (lf 778255) (lf 778255)) (node (lf 96718788228421268288176160) (lf 1004393986301149204) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990891) (lf 115455969345599) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 909828284765110320) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9664774276) (lf 3227973) (lf 7231970454783723536440) (lf 9664774276)) (node (lf 15772115115) (lf 9150449844055423057960) (lf 15772115115) (lf 15772115115)) (node (lf 44535523139655) (lf 990885382885965866) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 8117459182130410602508) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059469) (lf 3539321) (lf 8560226106682844512324) (lf 114908697059469)) (node (lf 3825639445) (lf 981901273039798324) (lf 3825639445) (lf 3825639445)) (node (lf 64327135158293) (lf 909828286174543928) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 8117396136133673811988) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 6715398548333900709904) (lf 12550643867) (lf 12550643867)) (node (lf 67623924883483) (lf 131956025983066) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407790235) (lf 990900776048754758) (lf 138003407790235) (lf 138003407790235)) (node (lf 1139548161054572732) (lf 8560118003799113007142) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8191210140627507527822) (lf 12885426200) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 1004410478975811604) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 127550597431391) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 1098986069003108400) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 90119) (lf 3211559) (lf 1044956066809086000) (lf 90119)) (node (lf 1315106070263562244) (lf 9150368772665060474908) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1035941177349128326) (lf 81371108990996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751488355205487820840) (lf 666609717912698892) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7453250302387237781643) (lf 3227987) (lf 7674755362948341383224) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 7084369475098456277038) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436465169) (lf 115461539381296) (lf 5436465169) (lf 5436465169)) (node (lf 8255348851) (lf 1044912086612508684) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161240211) (lf 864783498371137576) (lf 990900776921169990) (lf 14161240211)) (node (lf 135802102669491) (lf 131953610063926) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 1004417078730031164) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283577) (lf 7453376399873705295892) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663780156267462668) (lf 9150449830861283524624) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 860290892316508172) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 1044957722653294666) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 7453286339975785627690) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 8560136024794692288562) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 116558702215196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175256455500754599946) (lf 891817740720455718) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742795) (lf 1044912086343614476) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537279629) (lf 3162467) (lf 9003002001051137835064) (lf 10537279629)) (node (lf 11215908654132681310224) (lf 117659421818926) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102157552558725185994768402) (lf 882810542271004722) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 9002776801278559600660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 14631067738) (lf 1098989367538319434) (lf 117108525670533)) (node (lf 66524279136297) (lf 117660629778496) (lf 66524279136297) (lf 66524279136297)) (node (lf 999917328870719638) (lf 909834883244310596) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 9002947938064399990804) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615939724) (lf 864783491727163416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 532543) (lf 990868890211549196) (lf 532543) (lf 532543)) (node (lf 942183) (lf 1044949469739343952) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 828760191729549360) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1171591) (lf 3522875) (lf 8117504239017405317170) (lf 1171591)) (node (lf 15637749927) (lf 864783491727261736) (lf 15637749927) (lf 15637749927)) (node (lf 14832722061) (lf 105014769352746) (lf 14832722061) (lf 14832722061)) (node (lf 1957999) (lf 828739304498331660) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3506545) (lf 8117504244514963456060) (lf 11745222791)) (node (lf 1089973376620322978) (lf 12482723892) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206032956583854226) (lf 1098976173398417458) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664461525) (lf 7453286327881157722132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429905047) (lf 6420169578360718196752) (lf 9003056064037875679324) (lf 14429905047)) (node (lf 136901614297257) (lf 138552290541646) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398278219) (lf 122608700719172) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 990883183661023270) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319055) (lf 116553870114840) (lf 1319055) (lf 1319055)) (node (lf 141300197728417) (lf 122605479002132) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315726437) (lf 1098993770618060882) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 1044936275599491120) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11275468932) (lf 3162439) (lf 9002857885863061717048) (lf 11275468932)) (node (lf 8633913991695749628042) (lf 8855392010868080934952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 105015306240048) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 7674755338759085572108) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114909770817677) (lf 3391869) (lf 945863681135755332) (lf 114909770817677)) (node (lf 7852236853) (lf 1080981565829988404) (lf 7852236853) (lf 7852236853)) (node (lf 7852433477) (lf 945860937456959544) (lf 7852433477) (lf 7852433477)) (node (lf 16577781975) (lf 7231970434992514236436) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 95667175669776) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 138554572243056) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 1044957722384859206) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 7674728331454972461094) (lf 1056863) (lf 1056863))) (node (node (lf 4362346525) (lf 14227767320) (lf 4362346525) (lf 4362346525)) (node (lf 11953940565910645915652) (lf 909832138022010900) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 1099005867393450088) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 1044943972181000240) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 9518817189505810874372) (lf 3424553) (lf 1099005860212703280) (lf 9518817189505810874372)) (node (lf 56628540203047) (lf 10469408796) (lf 56628540203047) (lf 56628540203047)) (node (lf 581701) (lf 1099000914557960212) (lf 581701) (lf 581701)) (node (lf 136905372803301) (lf 6789149493632830849036) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1206973497100812292) (lf 3211609) (lf 9002920936257845018680) (lf 1206973497100812292)) (node (lf 1071961176664227982) (lf 102266258800686) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948559) (lf 127556167467056) (lf 16174948559) (lf 16174948559)) (node (lf 8255332403) (lf 6789149498030877360148) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944596496403) (lf 11678277678) (lf 8117504252211544850506) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 105565599039546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 990895278490615868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445854497302812360888) (lf 891794097328144404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230805) (lf 8855401004873196158992) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810909) (lf 1004410478438940684) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763703452) (lf 1098989367538040895) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1827007) (lf 7305739408983605051434) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 8560172053591711318066) (lf 4630683653)) (node (lf 3288670247) (lf 131951865233436) (lf 3288670247) (lf 3288670247)) (node (lf 14698537163) (lf 936839988334166054) (lf 14698537163) (lf 14698537163)) (node (lf 16040943787) (lf 7674647252368028483596) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155205) (lf 3342691) (lf 7305793462074738245692) (lf 1155205)) (node (lf 32439284441139) (lf 136351119769646) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 1004411580500721714) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 882786895388868628) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 116558232961156) (lf 16644333688) (lf 9002956978249003581520) (lf 116558232961156)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (node (lf 712789) (lf 1004417079266902084) (lf 712789) (lf 712789)) (node (lf 16846119099) (lf 9002956945263654748180) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 1116985074618007576) (lf 270359) (lf 270359)) (node (lf 1581247) (lf 1044957718492545036) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 122609506025552) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 936846584397054000) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 8560235103986494619698) (lf 11208351879)) (node (lf 58827831894059) (lf 7084369471799921393704) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832672909) (lf 860290894329774122) (lf 14832672909) (lf 14832672909)) (node (lf 7449731119) (lf 9002857861673805905932) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854093) (lf 3228021) (lf 8560280145480326545468) (lf 26939175854093)) (node (lf 3825639475) (lf 963875879145439284) (lf 3825639475) (lf 3825639475)) (node (lf 5704933445) (lf 1004406083345154104) (lf 5704933445) (lf 5704933445)) (node (lf 1117027414004498644) (lf 801722104780570644) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10330428900450345598996) (lf 8855139796094808195088) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136352328261814) (lf 131955623329876) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733439179) (lf 909835989198389318) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 7674647266661679644710) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269903) (lf 136347495333912) (lf 1269903) (lf 1269903)) (node (lf 1153027620231151776) (lf 860288693830090772) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852630117) (lf 1044956066809110620) (lf 7852630117) (lf 7852630117)) (node (lf 3391763) (lf 990895278289027120) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2885787659) (lf 3162443) (lf 7748515317645549535288) (lf 2885787659)) (node (lf 12617859212) (lf 8855419032465845207080) (lf 12617859212) (lf 12617859212)) (node (lf 131405666967751) (lf 105015977410608) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722499121) (lf 909804097791148044) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3422724115) (lf 3359103) (lf 9003056050843736145988) (lf 3422724115)) (node (lf 31339772796967) (lf 16643981364) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995510293) (lf 105015709368376) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 7748479269057321205780) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 864770297587728400) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 122610311200831) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 1098987168514957382) (lf 51133398294557) (lf 51133398294557)) (node (lf 909407) (lf 9002902911963730853926) (lf 909407) (lf 909407))) (node (node (lf 10625612834976674545680) (lf 14362001432) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1630279) (lf 1004417076045676564) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 6124985642184786214924) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 1044946171204288560) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 7453313365971596410930) (lf 1335429)) (node (lf 100617059377319) (lf 7084387479601361141788) (lf 100617059377319) (lf 100617059377319)) (node (lf 860231) (lf 860285396503117862) (lf 860231) (lf 860231)) (node (lf 1117024664621465828) (lf 801717702841729036) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 86321394720907) (lf 3178845) (lf 936849884811231288) (lf 86321394720907)) (node (lf 62125695688745) (lf 7822284274044454305838) (lf 62125695688745) (lf 62125695688745)) (node (lf 131955422773392) (lf 14966161456) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846332147) (lf 8117315071340380995604) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801155093) (lf 12483584058) (lf 8117513259410799607882) (lf 46732801155093)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 105015977803836) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410180968632) (lf 8117477200926966628372) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 121506840682645) (lf 138548129792016) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472891) (lf 909804096918732812) (lf 139101174472891) (lf 139101174472891)) (node (lf 778319) (lf 945870276460675135) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 7674728333653995716650) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1613957) (lf 3424567) (lf 8560181060790966075442) (lf 1613957)) (node (lf 57727649128487) (lf 783718697629237288) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698504331) (lf 1044940128051331110) (lf 14698504331) (lf 14698504331)) (node (lf 1126030764498567338) (lf 9002812825677532119052) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301739535) (lf 3178861) (lf 7674737350748855124028) (lf 5301739535)) (node (lf 11289920815357227335731) (lf 864791188308672564) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 120410819158163) (lf 936846585403932722) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676543674628493180980) (lf 990873288056373268) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691192343) (lf 79168327057424) (lf 1044949470007853136) (lf 3691192343)) (node (lf 35737953443865) (lf 8043735292514105196622) (lf 35737953443865) (lf 35737953443865)) (node (lf 712729) (lf 990899682979577924) (lf 712729) (lf 712729)) (node (lf 68727732019293) (lf 1044916484659019796) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 221199) (lf 927837185984806936) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 1098983321835044876) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 990907373118521426) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 97863783039024) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 9003001997752602951730) (lf 13356032135)) (node (lf 12550791339) (lf 102265856147496) (lf 12550791339) (lf 12550791339)) (node (lf 120960239353996) (lf 891817740988891178) (lf 120960239353996) (lf 120960239353996)) (node (lf 16175194287) (lf 8560172032700990390284) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389090457605750796) (lf 3252619) (lf 9003056046445689634876) (lf 10035389090457605750796)) (node (lf 3557187605) (lf 1135012667535654964) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045651) (lf 891817741928415288) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986798647) (lf 7305739396888977145876) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959644171) (lf 7084306408210998558736) (lf 3959644171) (lf 3959644171)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 936857580520210502) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224522429) (lf 7305739406784581795878) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564823) (lf 1080963973643681816) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 846758100181942292) (lf 614467) (lf 614467)) (node (lf 958565) (lf 122610311331932) (lf 958565) (lf 958565)) (node (lf 3277077) (lf 936856480001851440) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3342667) (lf 9002893914660080746552) (lf 9597722763)) (node (lf 26941189316623) (lf 9298275998224501112872) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 122608700391472) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314385) (lf 8560226075896518934540) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 7748569368537659473990) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 7822284278442500816950) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206611) (lf 1099000916973879352) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121131065) (lf 9002857866071852417044) (lf 8121131065) (lf 8121131065))) (node (node (lf 51129505521677) (lf 7084369458605781860368) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150619963546) (lf 1004393985764278284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1567303803656110108) (lf 1004417079669555274) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105583) (lf 8560226090190170095654) (lf 2105583) (lf 2105583))) (node (node (lf 105563922071696) (lf 16107044888) (lf 105563922071696) (lf 105563922071696)) (node (lf 47834057990151) (lf 990896931314827284) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 6936642381429482881036) (lf 16577781959) (lf 16577781959)) (node (lf 3277089) (lf 990906273405468720) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 1044950569250865200) (lf 90117)) (node (lf 160532187643908) (lf 7084333436405832597532) (lf 160532187643908) (lf 160532187643908)) (node (lf 127008023044231) (lf 1044957719029415956) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121098345) (lf 7748299120674179547148) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476885643) (lf 3293521) (lf 8560181064089500958776) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 11677368366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092016033906830) (lf 114362027737136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731804368) (lf 9002956940865608237068) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013723795) (lf 1335320) (lf 8117513257211776352326) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 116560447045686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 909832140706365500) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 8560172037099036901396) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85835946946058649289785356) (lf 7896071233846752313360) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 1004400582834143244) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 1004423676739420234) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056415) (lf 9003001991155533185062) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335443) (lf 3211569) (lf 9002839868166017318962) (lf 1335443)) (node (lf 127005875364007) (lf 8855301932278463594524) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 882810541465698342) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 936825693676109836) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 3342685) (lf 9002956965054864048184) (lf 1155211)) (node (lf 62126769446953) (lf 113261375242286) (lf 62126769446953) (lf 62126769446953)) (node (lf 63227757748243) (lf 1004403883919212594) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315731) (lf 7674611227969055965204) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840616371454885892) (lf 14228414548) (lf 9003002010946742485066) (lf 83418980840616371454885892)) (node (lf 35737953558553) (lf 116561118134336) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 891820484734795844) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 8117504222524730900500) (lf 16980599019) (lf 16980599019))) (node (node (lf 6936696433977169445004) (lf 783718697226534936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 945832893937762316) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 990906273606893648) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 8117504234619358806058) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 909824988512075826) (lf 4764852231)) (node (lf 10920940896786848227366) (lf 95668786282536) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14027415693) (lf 1098983323579875366) (lf 14027415693) (lf 14027415693)) (node (lf 1639378441600868458) (lf 7748461250260765179916) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13892722831) (lf 3285391) (lf 7674755365147364638780) (lf 13892722831)) (node (lf 133602945163411) (lf 1116992771199516724) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056162730178) (lf 1044957721042681906) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 6936777493816350752788) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642899) (lf 1080943082922508304) (lf 1044950569519480914) (lf 14429642899)) (node (lf 94300641436780481642561560) (lf 119860592590926) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 991257) (lf 1044957722250641476) (lf 991257) (lf 991257)) (node (lf 68727329366077) (lf 882796790993518630) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572614215221262) (lf 102258474123288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268019740704) (lf 860280997248581652) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990819) (lf 115461539594322) (lf 1990819) (lf 1990819)) (node (lf 3260685) (lf 936849882931986480) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92368641507460) (lf 3260741) (lf 7453331383668640809016) (lf 92368641507460)) (node (lf 15771984011) (lf 113260972589096) (lf 15771984011) (lf 15771984011)) (node (lf 61028331806791) (lf 1004423674591936554) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040714415) (lf 8560181039900245147660) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026940559) (lf 3187075) (lf 936856481880997956) (lf 14026940559)) (node (lf 7852204085) (lf 14227767348) (lf 7852204085) (lf 7852204085)) (node (lf 6241820741) (lf 1004413779926663224) (lf 6241820741) (lf 6241820741)) (node (lf 16712130743) (lf 8560117993903508357140) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 7084333429808762830864) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665770) (lf 136354072559706) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 1004423676470984774) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204125884) (lf 7674692302657953431590) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1318945) (lf 1080969471201902616) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 891794096455729172) (lf 1728707) (lf 1728707)) (node (lf 134155989721284) (lf 127558314983528) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490073) (lf 936857579513495600) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3227943) (lf 120953527566384) (lf 155655)) (node (lf 160535408967684) (lf 837755296490618908) (lf 160535408967684) (lf 160535408967684)) (node (lf 1035945575395639430) (lf 122605479493652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 9002677717688710758412) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3277139) (lf 7748542339243313807416) (lf 1155085)) (node (lf 855780147877691534) (lf 100067235512366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434513) (lf 122609640030256) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 1098955282677858316) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 11275624488) (lf 9003002008747719229510) (lf 14161436819)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 945860937725395004) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641238713) (lf 7674737328758622568468) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736230924) (lf 113259361976336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738221977629) (lf 1004406080392364044) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980353237) (lf 111063493083210) (lf 16980353237) (lf 16980353237)) (node (lf 2023615) (lf 7674647268860702900266) (lf 2023615) (lf 2023615)))) (node (node (node (lf 106501) (lf 3277107) (lf 9002857882564526833714) (lf 106501)) (node (lf 8486322021408760414342) (lf 8855392004271011168284) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328513094792527882) (lf 1004411579695415334) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742763) (lf 76973062094860) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279629) (lf 3228003) (lf 1044936275868319800) (lf 10537279629)) (node (lf 11216124835161333678120) (lf 8855401021365870575662) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 102158438002440724053245970) (lf 882803389875388466) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 801722100888240148) (lf 2007157) (lf 2007157))) (node (node (lf 85771907383428) (lf 14631329882) (lf 8117513262709334491216) (lf 85771907383428)) (node (lf 66524279136281) (lf 8855401031261475225664) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108007568553951382) (lf 1004413780731969604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 8117513229723985657876) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414155484147122316) (lf 954855485616750616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516155) (lf 1004423672578670604) (lf 516155) (lf 516155)) (node (lf 942187) (lf 1044957723055947856) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 882803388063301680) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1237127) (lf 3244349) (lf 8560226096787239862322) (lf 1237127)) (node (lf 15637881001) (lf 954855485616848936) (lf 15637881001) (lf 15637881001)) (node (lf 14832771269) (lf 860285396771553322) (lf 14832771269) (lf 14832771269)) (node (lf 7584211047) (lf 9002839847275296391180) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 3539313) (lf 8560226102284798001212) (lf 13892706439)) (node (lf 1089971177395601554) (lf 1080966172666970164) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929206034056095482002) (lf 1098983324385181746) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513108) (lf 7674647256766074994708) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 963870385950048390) (lf 702640710196887568) (lf 1098999263142969436) (lf 963870385950048390)) (node (lf 136902151184553) (lf 9298239990318203011150) (lf 136902151184553) (lf 136902151184553)) (node (lf 104576584825608357357961242) (lf 1098986074036666436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 1044926379994775590) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564833) (lf 117653515960344) (lf 1564833) (lf 1564833)) (node (lf 869299194305118368) (lf 860285395295158292) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852597349) (lf 1098993765584724050) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 101162317971504) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1138699) (lf 3211591) (lf 7305793459875714990136) (lf 1138699)) (node (lf 12684976269) (lf 117659019165736) (lf 12684976269) (lf 12684976269)) (node (lf 100949364644900102929432590) (lf 122607492284464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 7748542315054057996300) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14027071633) (lf 3416479) (lf 9002956971651933814852) (lf 14027071633)) (node (lf 7852171285) (lf 14630469684) (lf 7852171285) (lf 7852171285)) (node (lf 5704818709) (lf 1004418177973239864) (lf 5704818709) (lf 5704818709)) (node (lf 16577781943) (lf 7305757411287486660628) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 8855220860888101011472) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 138555109113976) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 108864469827654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 8560172046994641551398) (lf 1007735) (lf 1007735))) (node (node (lf 2214797329) (lf 1080980466318344216) (lf 2214797329) (lf 2214797329)) (node (lf 15369674949) (lf 909808494965243924) (lf 15369674949) (lf 15369674949)) (node (lf 6912794663) (lf 134153237332076) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 108858899480624) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 134148204101680) (lf 1106053)) (node (lf 10847144912193109426215) (lf 1080949679992504348) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7047012421) (lf 860280998456541222) (lf 7047012421) (lf 7047012421)) (node (lf 132506789388457) (lf 7748380185467472363532) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1206980094371930122) (lf 3391835) (lf 7748569360841078079544) (lf 1206980094371930122)) (node (lf 8781505959233624260750) (lf 8855274920576303972398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448465) (lf 127550328922160) (lf 14027448465) (lf 14027448465)) (node (lf 7718199347) (lf 6936723450620822208532) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004497941) (lf 13087653934) (lf 8560226109981379395658) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 9298023806540972556346) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1004423675799896124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284664) (lf 9002902902068126203924) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730843) (lf 119856431841296) (lf 121508719730843) (lf 121508719730843)) (node (lf 11658900736126696767540) (lf 891789698409218060) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1826911) (lf 1098989372571549770) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 7453313361573549899818) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 565253) (lf 3424565) (lf 882803390747803698) (lf 565253)) (node (lf 3825541159) (lf 136349911810076) (lf 3825541159) (lf 3825541159)) (node (lf 15772278987) (lf 945860936248999974) (lf 15772278987) (lf 15772278987)) (node (lf 16846250187) (lf 8117369110137863028748) (lf 16846250187) (lf 16846250187))) (node (node (lf 1286285) (lf 3178857) (lf 7674728343549600366652) (lf 1286285)) (node (lf 32439150206995) (lf 138550143057966) (lf 32439150206995) (lf 32439150206995)) (node (lf 133605092925651) (lf 909832140035276850) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582389300) (lf 891794094777827348) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 954848892909928580) (lf 16644595832) (lf 8560280156475442823248) (lf 954848892909928580)) (node (lf 31339638497305) (lf 138551351017536) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120885333) (lf 945863686705791044) (lf 8120885333) (lf 8120885333)) (node (lf 9298289549712696230074) (lf 8560280123490093989908) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 95661001654296) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 105012756578316) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1098992671106433104) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 945853783786012720) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 945853785531105330) (lf 13355835527)) (node (lf 1342130966965370923) (lf 7822239234749645635624) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120960239354052) (lf 882810541734133802) (lf 120960239354052) (lf 120960239354052)) (node (lf 16175194347) (lf 7305793435686459179020) (lf 16175194347) (lf 16175194347))) (node (node (lf 26940249612301) (lf 3277173) (lf 990895279363031100) (lf 26940249612301)) (node (lf 31339638579221) (lf 12885426228) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433491) (lf 882810542673657912) (lf 7852433491) (lf 7852433491)) (node (lf 1135041812513980628) (lf 9002812830075578630164) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3959660571) (lf 9297861653864642740240) (lf 3959660571) (lf 3959660571)) (node (lf 136351858475176) (lf 136353669906516) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003542139091) (lf 909835982755938374) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 9002812839971183280166) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564827) (lf 864791188308672536) (lf 1564827) (lf 1564827)) (node (lf 1153027620231119008) (lf 828743701672427540) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 1044957723861254236) (lf 7315693637) (lf 7315693637)) (node (lf 3424531) (lf 1044938474622779440) (lf 3424531) (lf 3424531)))) (node (node (node (lf 5033271307) (lf 3195211) (lf 8117450199120411656248) (lf 5033271307)) (node (lf 1540236) (lf 131952670539816) (lf 1540236) (lf 1540236)) (node (lf 114912858267791) (lf 122608163455024) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 9002920912068589207564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570207763) (lf 3383707) (lf 1098986069003436100) (lf 5570207763)) (node (lf 31339772796951) (lf 16912449588) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327672045589) (lf 122607895412792) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440295481) (lf 8117414150532183326740) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15944730714125) (lf 9664102416) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 860268902083624972) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 1099000917913403462) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 9002920926362240368678) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805813393) (lf 14630469656) (lf 10805813393) (lf 10805813393)) (node (lf 5839118407) (lf 945860935041040404) (lf 5839118407) (lf 5839118407)) (node (lf 15638257831) (lf 666609713886167052) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 111057922768944) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 7674674294856513683506) (lf 1138823)) (node (lf 96218610196615) (lf 102265050841116) (lf 96218610196615) (lf 96218610196615)) (node (lf 663621) (lf 1004400584578973734) (lf 663621) (lf 663621)) (node (lf 1080992019110461608) (lf 828739301008605196) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731940491) (lf 3195229) (lf 9002947957855609290808) (lf 9731940491)) (node (lf 35737416622097) (lf 7896071250339426730030) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 134153237332016) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 747678909252026388) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 12886237248) (lf 8560235117180634153034) (lf 46732801187861)) (node (lf 35737953558581) (lf 131953878499386) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986667591) (lf 103361341546556) (lf 7986667591) (lf 7986667591)) (node (lf 8389615707) (lf 8560199058696801173524) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386137229) (lf 9150666003643397701648) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 936825694683004940) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 945870283775557712) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 9002902914162754109482) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 9002902918560800620594) (lf 10000375941)) (node (lf 57728185999399) (lf 6715398561528040243240) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314800843) (lf 1044957720237375526) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 7231952416195958210572) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301985295) (lf 3244397) (lf 8117459208518689669180) (lf 5301985295)) (node (lf 11289920813158069854226) (lf 954863182198259764) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 133604958691475) (lf 1004418177570586674) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676557187076642734132) (lf 1044916484390125588) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5838675991) (lf 819734300642705424) (lf 9003056057440805912656) (lf 5838675991)) (node (lf 66524816023593) (lf 116562057658446) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120885273) (lf 990899676537126980) (lf 8120885273) (lf 8120885273)) (node (lf 70926889558125) (lf 9003056024455457079316) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 778267) (lf 11677319192) (lf 778267) (lf 778267)) (node (lf 35737953509409) (lf 1098955282677751820) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990887) (lf 1004423677276291154) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 1098976173398310960) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11342585991) (lf 3522881) (lf 1044932977333436466) (lf 11342585991)) (node (lf 11745452171) (lf 7822284270745919422504) (lf 11745452171) (lf 11745452171)) (node (lf 120959836651660) (lf 1004411579963850794) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943823) (lf 9002893890470824935436) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090458612408334) (lf 3375481) (lf 7674737355146901635140) (lf 10035389090458612408334)) (node (lf 7852171315) (lf 981897974504865844) (lf 7852171315) (lf 7852171315)) (node (lf 51132995624981) (lf 891813887665029176) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 7453313349478921994260) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 92368640737296) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 136353804124246) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 1004417079401119814) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 7453313359374526644262) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826967) (lf 1116992771199516696) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 1004406080929234964) (lf 680003) (lf 680003)) (node (lf 827461) (lf 1098999263142862940) (lf 827461) (lf 827461)) (node (lf 3293461) (lf 990899676335603760) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403029131) (lf 3490127) (lf 7453376419664914595896) (lf 10403029131)) (node (lf 61026184060967) (lf 819750793317351470) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125297862) (lf 108864469516336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731804368) (lf 936825695555420172) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10134659219) (lf 3506559) (lf 8117504250012521594950) (lf 10134659219)) (node (lf 65424767508503) (lf 105565330604086) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330785941) (lf 882810542942093372) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926621024313) (lf 7305793440084505690132) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 33537050976269) (lf 8855256889685120040976) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 860280996711710732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567320846287716380) (lf 945866978798223434) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105567) (lf 936839989206581286) (lf 2105567) (lf 2105567))) (node (node (lf 1368227) (lf 16643981336) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 990873288258060308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 7231790286609372577804) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 1044949469739221040) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 115455969345584) (lf 155653)) (node (lf 160535408967720) (lf 95667980976156) (lf 160535408967720) (lf 160535408967720)) (node (lf 1035945575865442498) (lf 81371108728852) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161833) (lf 8117234002149041668108) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624369291) (lf 3162451) (lf 891813888537444408) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 1080959575597154350) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 114355585286192) (lf 1712209) (lf 1712209)) (node (lf 140753663492304) (lf 990868891083964428) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 14161207443) (lf 1597464) (lf 945864780647383110) (lf 14161207443)) (node (lf 101717107957927) (lf 117659958689846) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 909830485197799484) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775456441) (lf 882786898073387028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280084) (lf 105562780467216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 860288693293219852) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353243) (lf 1044946177043005514) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 882798990016774186) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 7231970451485188653106) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 9298023790048298139676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979639883) (lf 882796792805621798) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449976939) (lf 945832893065068556) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720901) (lf 3318163) (lf 8560280143281303289912) (lf 86321394720901)) (node (lf 62125695639569) (lf 116559910174766) (lf 62125695639569) (lf 62125695639569)) (node (lf 63228026183699) (lf 860290894866645042) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315699) (lf 8117333085738890510356) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371656237060) (lf 14362632278) (lf 1044946171472969802) (lf 83418980840616371656237060)) (node (lf 66524816023607) (lf 8855392024062220468288) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116066455) (lf 1004411581708681284) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 8560226080294565445652) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 92362466721816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1135012671898730652) (lf 1004418175020449804) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942181) (lf 1004423677142073424) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 936842188229836842) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764917767) (lf 3440955) (lf 9002920932959310135346) (lf 4764917767)) (node (lf 12416524455) (lf 8855220874082240544808) (lf 12416524455) (lf 12416524455)) (node (lf 14832722117) (lf 1098969576328912934) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441399517284) (lf 8117396131735627300876) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11745222795) (lf 3457393) (lf 8117477222917199183932) (lf 11745222795)) (node (lf 133603213598867) (lf 864793387331960884) (lf 133603213598867) (lf 133603213598867)) (node (lf 8043744303020015894674) (lf 105015306715186) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 7231925398996240449556) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159239) (lf 1116971880478343184) (lf 1098993765584830546) (lf 12282159239)) (node (lf 106115288719529) (lf 131955220676686) (lf 106115288719529) (lf 106115288719529)) (node (lf 1549304248285167640) (lf 107764958199876) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 68727329235005) (lf 891803990382477350) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319067) (lf 105557411659800) (lf 1319067) (lf 1319067)) (node (lf 106115557171361) (lf 105013292957716) (lf 106115557171361) (lf 106115557171361)) (node (lf 8929278100447367282850) (lf 115455969452114) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 945857082320945200) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11275387012) (lf 3293509) (lf 7674692312553558081592) (lf 11275387012)) (node (lf 129205167055019) (lf 9150512894450206359592) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 1044940128319766570) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 891789699281633292) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 3219847) (lf 9002947964452679057476) (lf 10805715085)) (node (lf 64325255864341) (lf 1080980466318344244) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852499029) (lf 936849883938816056) (lf 7852499029) (lf 7852499029)) (node (lf 16577880279) (lf 828743702544842772) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 7822203192758487072784) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 138553095848026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 1044943978019749958) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 8560136018197622521894) (lf 1056891) (lf 1056891))) (node (node (lf 2214830105) (lf 1116998268757737496) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 1004411578487455764) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1099005865245966440) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 945864778902454320) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 1098999263142838320) (lf 155659)) (node (lf 1368103) (lf 864776894657495068) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1098983322371915796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 747674507178983436) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887580933094851559428) (lf 3293523) (lf 8117477220718175928376) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 8855256906177794457646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965201) (lf 120959097602096) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 747678905225494548) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 1080956280485314600) (lf 1098987168515063878) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 138550679928886) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 1004418178241675324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956185273) (lf 8117459186528457113620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86322065875085) (lf 116557896908816) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311925) (lf 882810539720867852) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832803997) (lf 111057922941002) (lf 14832803997) (lf 14832803997)) (node (lf 1958111) (lf 9002812842170206535722) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 7305793456577180106802) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 117658213859356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 909832139229970470) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7181262891) (lf 1098955282677366796) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187981) (lf 3260771) (lf 9003056044246666379320) (lf 1187981)) (node (lf 11216124826914795094032) (lf 119858445107246) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102158438020455122562727954) (lf 1004410480989077554) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867061) (lf 828743699055116308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954848892909928580) (lf 16107462768) (lf 8560235120479169036368) (lf 954848892909928580)) (node (lf 35737953542185) (lf 119859653066816) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553853078) (lf 936856487451033668) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 8560235087493820203028) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615890572) (lf 11274616856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516151) (lf 1044940126306500620) (lf 516151) (lf 516151)) (node (lf 13060808272824844976194) (lf 114362027966544) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17248952513) (lf 891810587452260400) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1368199) (lf 3277117) (lf 936846586276347954) (lf 1368199)) (node (lf 127555698237606) (lf 11274715176) (lf 127555698237606) (lf 127555698237606)) (node (lf 14027366541) (lf 1004400584847409194) (lf 14027366541) (lf 14027366541)) (node (lf 7584211023) (lf 7674692288364302270476) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3391859) (lf 936852083834486844) (lf 13892968591)) (node (lf 1089973376418857106) (lf 1135009369000722484) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 1098976173398679602) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863588) (lf 7748434233061047418900) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3825410069) (lf 7084252365015470014480) (lf 1099005860212736104) (lf 3825410069)) (node (lf 105565532897448) (lf 117661971955796) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608357357895706) (lf 1098986069003329604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 91266713255974) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826977) (lf 426008) (lf 1826977) (lf 1826977)) (node (lf 1153027620231151800) (lf 801722103908155412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1099000918718709842) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 1098979471933243440) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006739467) (lf 3227975) (lf 7453367412465659838520) (lf 1006739467)) (node (lf 1540266) (lf 9150548923247225389096) (lf 1540266) (lf 1540266)) (node (lf 114912858300615) (lf 105015708942384) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695729) (lf 8117477196528920117260) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936836693155233932) (lf 3506557) (lf 8560280149878373056580) (lf 936836693155233932)) (node (lf 93091568025198314593337364) (lf 1080983764853276724) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433429) (lf 1044940129259290680) (lf 7852433429) (lf 7852433429)) (node (lf 16577650871) (lf 7453331363877431509012) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 9150368766067990708240) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 105013293342740) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 108858899685446) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 7674737338654227218470) (lf 1007711) (lf 1007711))) (node (node (lf 4362346521) (lf 1117009263874179096) (lf 4362346521) (lf 4362346521)) (node (lf 14295801989) (lf 1004413777510744084) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 134148204101727) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 1098987168514752560) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 6936804531906789441586) (lf 1138821)) (node (lf 10847144907794660253702) (lf 1134992876326256668) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 663623) (lf 105014500917286) (lf 663623) (lf 663623)) (node (lf 136904835899561) (lf 8117315066942334484492) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1206980094170578948) (lf 3440987) (lf 8117504242315940200504) (lf 1206980094170578948)) (node (lf 35737416622121) (lf 9150422825756193669166) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595473) (lf 12818677808) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395719213236274) (lf 7453232284685629177876) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46731190542357) (lf 1335348) (lf 936859780415881290) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 113262180548666) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 1044938474623066172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1121531563521933496) (lf 7674755343157132083220) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521223348365) (lf 131951059927056) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658900734477227950108) (lf 1004411577950584844) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 778331) (lf 1098989367538212938) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 7674674290458467172394) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155205) (lf 3359031) (lf 9002893911361545863218) (lf 1155205)) (node (lf 7046766631) (lf 138548935098396) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 1004418176765280294) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 8560090967907697573900) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3211625) (lf 8560172059089269456956) (lf 1171471)) (node (lf 63225878470707) (lf 9150666020136072118318) (lf 63225878470707) (lf 63225878470707)) (node (lf 118211795902611) (lf 1004413779524010034) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187077582258228) (lf 909808493555744788) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 116558702747780) (lf 702640708586242064) (lf 990906274479308880) (lf 116558702747780)) (node (lf 66524279119913) (lf 9150666030031676768320) (lf 66524279119913) (lf 66524279119913)) (node (lf 5839167513) (lf 945863680263340100) (lf 5839167513) (lf 5839167513)) (node (lf 2072701) (lf 990873289130475540) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 819750793317302296) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 76973062479884) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1098992666073096272) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 990889780730806320) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 8560280139982768406578) (lf 11208417415)) (node (lf 1342130966160039946) (lf 100066832859176) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 990906280788394124) (lf 882798991828877354) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16175194343) (lf 7674728317161321299980) (lf 16175194343) (lf 16175194343))) (node (node (lf 44533509398541) (lf 3309941) (lf 9003002003250161090620) (lf 44533509398541)) (node (lf 64325255864371) (lf 1080969471201902644) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704933397) (lf 882806688410271800) (lf 5704933397) (lf 5704933397)) (node (lf 1135043461982748884) (lf 6936804515414115024916) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6107144219) (lf 6420223621556246741008) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780456) (lf 138552693194836) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 121510733439131) (lf 1004413780866187334) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 6936804525309719674918) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826971) (lf 954863182198259736) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 1004403881905946644) (lf 565315) (lf 565315)) (node (lf 893029) (lf 120959097733212) (lf 893029) (lf 893029)) (node (lf 3178773) (lf 103361341259824) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885902347) (lf 3244363) (lf 8560172056890246201400) (lf 2885902347)) (node (lf 1433647) (lf 136350717116456) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 107764957872176) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 7748569336651822268428) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5570256915) (lf 3408255) (lf 8560199086184591867974) (lf 5570256915)) (node (lf 65424767508531) (lf 1135039055815114804) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135043605) (lf 1098983324787834936) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131113) (lf 8560136008302017871892) (lf 8121131113) (lf 8121131113))) (node (node (lf 51129237069837) (lf 1080943082922737680) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001260044443) (lf 666609717040283660) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556701) (lf 936859785985917002) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 7748569350945473429542) (lf 2105595) (lf 2105595))) (node (node (lf 12953329821) (lf 1117012562409111576) (lf 12953329821) (lf 12953329821)) (node (lf 6912860231) (lf 945837291984273428) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 6567707499954620760076) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 1098989367538040880) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 8117396152626348228658) (lf 1204359)) (node (lf 127005338443943) (lf 8855274910680699322396) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094341) (lf 860288695038050342) (lf 7047094341) (lf 7047094341)) (node (lf 1117020816129425576) (lf 882782497342357516) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9731940491) (lf 3244381) (lf 8117513249515194957880) (lf 9731940491)) (node (lf 62126769446959) (lf 105564793733166) (lf 62126769446959) (lf 62126769446959)) (node (lf 50033618231379) (lf 134148203995184) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 9002758786880050085908) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980732527781374738436) (lf 1080969474624847936) (lf 945866979670638666) (lf 83418980732527781374738436)) (node (lf 31339772813337) (lf 136351925076026) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426781003847) (lf 1098983325056270396) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 909808495837659156) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 927827290380009496) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091067) (lf 1004417075508805644) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 945870277333106768) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 7674755355251759988778) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 7674755359649806499890) (lf 13221601413)) (node (lf 3825606697) (lf 6862972514117985091624) (lf 3825606697) (lf 3825606697)) (node (lf 8634058124478159274122) (lf 105014501408806) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 7305739392490930634764) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3260781) (lf 8560181066288524214332) (lf 9731956875)) (node (lf 11289920815357093109778) (lf 963870381587218484) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 133605361377491) (lf 990889780932476978) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 81371108605972) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838659603) (lf 837748699420622864) (lf 1098992666073202768) (lf 5838659603)) (node (lf 66524816023577) (lf 9150539936938691559502) (lf 66524816023577) (lf 66524816023577)) (node (lf 991317) (lf 1004423676336767044) (lf 991317) (lf 991317)) (node (lf 70926889558109) (lf 1098959680724369428) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 188431) (lf 1080959575597105176) (lf 188431) (lf 188431)) (node (lf 70922862534689) (lf 1099000914021089292) (lf 70922862534689) (lf 70922862534689)) (node (lf 1892547) (lf 1044950569250971730) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 882806686598234160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342585989) (lf 3547567) (lf 9003056040948131495986) (lf 11342585989)) (node (lf 15772016811) (lf 105564391079976) (lf 15772016811) (lf 15772016811)) (node (lf 120960239304844) (lf 936842187357421610) (lf 120960239304844) (lf 120960239304844)) (node (lf 16040943791) (lf 7674737324360576057356) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389090458612408332) (lf 3424633) (lf 8560181070686570725444) (lf 10035389090458612408332)) (node (lf 64324987412501) (lf 13825065012) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158341) (lf 1004411580903374904) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 7674674278363839266836) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361555) (lf 8855193839290336739344) (lf 10537361555) (lf 10537361555)) (node (lf 32439015923739) (lf 138552827412566) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 945864779774967878) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 7674674288259443916838) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564815) (lf 12482723864) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 882810540257738772) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1099000919389798492) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 1044942872669356080) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11476770955) (lf 3539279) (lf 7674737348549831868472) (lf 11476770955)) (node (lf 25841409253391) (lf 837765192095268910) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191291231262545068174) (lf 122608834625584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663541480) (lf 9002947933666353479692) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10403094675) (lf 3539327) (lf 8560226107782356140102) (lf 10403094675)) (node (lf 30239992635415) (lf 8855301946572114755638) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 882808887433527356) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121032761) (lf 7674728321559367811092) (lf 8121032761) (lf 8121032761))) (node (node (lf 51129237020685) (lf 9150404794865009737744) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 105012756086796) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 1004418179181199434) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105535) (lf 9002947947960004640806) (lf 2105535) (lf 2105535))) (node (node (lf 1400995) (lf 16912449560) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 1004423673115541524) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 7305577262904345001996) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 114356457701424) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 1098993765584617520) (lf 548869)) (node (lf 160535408869380) (lf 8855220867485170778140) (lf 160535408869380) (lf 160535408869380)) (node (lf 963883583311200390) (lf 105013293449236) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032745) (lf 8559955859918876213260) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624500363) (lf 3195219) (lf 9002902921859335503928) (lf 13624500363)) (node (lf 96218744414351) (lf 1135002771930906670) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965263) (lf 122609505796144) (lf 7583965263) (lf 7583965263)) (node (lf 1990771) (lf 9003001976861882023948) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 783718705078321192) (lf 9002956972751445442630) (lf 12013756563)) (node (lf 101717107957911) (lf 119858981978166) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206549) (lf 936852082962071612) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283625) (lf 9002893894868871446548) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280076) (lf 8855301925681393827856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 1004403881369075724) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853149) (lf 1044946171204460618) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 936842186350526506) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3162419) (lf 7674692309255023198258) (lf 1089541)) (node (lf 8486322024707362447522) (lf 113260167282716) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519692063694914) (lf 1004410480183771174) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255283307) (lf 990868890009862156) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731940485) (lf 3514795) (lf 990893080339775544) (lf 9731940485)) (node (lf 62126769446929) (lf 8855392014166615818286) (lf 62126769446929) (lf 62126769446929)) (node (lf 102158438020456222141603906) (lf 1004406082942500914) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 765693307761541140) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 14362894422) (lf 9003056054142271029322) (lf 117108525670547)) (node (lf 31339772715033) (lf 9150539929242110165056) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951430) (lf 909834889686761540) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 936830093601931284) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939732) (lf 819747494782369816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 990896930777956364) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 1044949475577888848) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 9002947950159027896362) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 7748569357542543196210) (lf 4765048839)) (node (lf 128105521160359) (lf 819747494782468136) (lf 128105521160359) (lf 128105521160359)) (node (lf 13624713357) (lf 1099000915765919782) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441600868452) (lf 8560117989505461846028) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13892706443) (lf 3482023) (lf 7748569363040101335100) (lf 13892706443)) (node (lf 837769598262853778) (lf 954865381221548084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929188018558074372242) (lf 122607492759602) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 7305712375291212873748) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642887) (lf 1134986279256260624) (lf 1044956067077619804) (lf 14429642887)) (node (lf 136902151184567) (lf 136353267253326) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 107759388057668) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 936839987327270950) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319063) (lf 113254932578328) (lf 1319063) (lf 1319063)) (node (lf 141300197728441) (lf 81370236190740) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 122609640243282) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 990893079265738800) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11275468934) (lf 3342661) (lf 8560136028093227171896) (lf 11275468934)) (node (lf 129204361715851) (lf 116559507521576) (lf 129204361715851) (lf 129204361715851)) (node (lf 43435743043599) (lf 1099000916034355242) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 9002902897670079692812) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 3375485) (lf 8117513256112264724548) (lf 14026940557)) (node (lf 4094074901) (lf 14362001460) (lf 4094074901) (lf 4094074901)) (node (lf 6241820693) (lf 1004417078461595704) (lf 6241820693) (lf 6241820693)) (node (lf 16577880247) (lf 9002839851673342902292) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 7895990169053459496976) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 136355548954736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 1044943972181205062) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 7305793449980110340134) (lf 1056887) (lf 1056887))) (node (node (lf 2214830097) (lf 13825064984) (lf 2214830097) (lf 2214830097)) (node (lf 6778691653) (lf 909808493555867668) (lf 6778691653) (lf 6778691653)) (node (lf 7047274567) (lf 1099005860212703327) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 990900775847247920) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548875) (lf 3326247) (lf 127550597431344) (lf 548875)) (node (lf 30239724216359) (lf 954848888547082268) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436399685) (lf 1098959680724262932) (lf 5436399685) (lf 5436399685)) (node (lf 136904835915945) (lf 6567788564747913576460) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887580933094851559428) (lf 3342675) (lf 909828287046959160) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 9150404811357684154414) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513271052884099088) (lf 122610311200816) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986896947) (lf 6567788569145960087572) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 864786790463569966) (lf 7748569370736682729546) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9150666024534118629430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 990896933999181884) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284712) (lf 8560181044298291658772) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386186389) (lf 117657408552976) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 882782499154460684) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353181) (lf 122609103372362) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 7231952432688632627242) (lf 1958079) (lf 1958079)))) (node (node (node (lf 172037) (lf 3375413) (lf 7674728338052042227762) (lf 172037)) (node (lf 1384489) (lf 119857237147676) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 1004413778718703654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 7453286323483111211020) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 3309923) (lf 1098979471933669432) (lf 10537246853)) (node (lf 1466419) (lf 131953073193006) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222074355730) (lf 891817741525762098) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 846758097833033748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116558702747794) (lf 16107724912) (lf 945870278205522000) (lf 116558702747794)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 936856481008582724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 945837292856688660) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 1080956277062172696) (lf 270363) (lf 270363)) (node (lf 516143) (lf 1044912086343999500) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 114356457824336) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281792) (lf 909824986230177840) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1630343) (lf 3350935) (lf 9002947954557074407474) (lf 1630343)) (node (lf 1400875) (lf 1080956277062271016) (lf 1400875) (lf 1400875)) (node (lf 14832771213) (lf 860288695306485802) (lf 14832771213) (lf 14832771213)) (node (lf 7584210991) (lf 8117414146134136815628) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3178869) (lf 9002947960054632546364) (lf 1187857)) (node (lf 8929061901273685835922) (lf 954868679756480564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241820755) (lf 1099000916571226162) (lf 6241820755) (lf 6241820755)) (node (lf 1135043461982863572) (lf 8560090972305744085012) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3825475609) (lf 85771570872336) (lf 3825475609) (lf 3825475609)) (node (lf 1116998273120780456) (lf 119860995244116) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 104576584825607806998102042) (lf 1099000917779185732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067245789) (lf 1098969576328527910) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269911) (lf 131948911951896) (lf 1269911) (lf 1269911)) (node (lf 9445602264933595545760) (lf 1004400583371014164) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 860261) (lf 1044956072647655516) (lf 860261) (lf 860261)) (node (lf 3522833) (lf 936852081955274800) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1812045835) (lf 3342663) (lf 7674728341350577111096) (lf 1812045835)) (node (lf 1392780) (lf 119858042454056) (lf 1392780) (lf 1392780)) (node (lf 131405666967755) (lf 122607894986800) (lf 131405666967755) (lf 131405666967755)) (node (lf 70926084186161) (lf 8560199054298754662412) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1204243) (lf 3539325) (lf 1044942872938086468) (lf 1204243)) (node (lf 1499191) (lf 16107044916) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 1044957721445335096) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 7674692292762348781588) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 819734300642934800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 107764958093380) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605909) (lf 122608834936902) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 8560181054193896308774) (lf 974943) (lf 974943))) (node (node (lf 4362346513) (lf 1135023662652096536) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 936830092729516052) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 134155384815724) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 936859778536783920) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 7231952437086679138354) (lf 1204357)) (node (lf 10847144912192706764806) (lf 100066027552796) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7047094343) (lf 122606686961702) (lf 7047094343) (lf 7047094343)) (node (lf 136905372803241) (lf 6789167508031340363788) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1206980094371930116) (lf 3490139) (lf 8560226100085774745656) (lf 1206980094371930116)) (node (lf 26941189333009) (lf 9297996778346138517550) (lf 26941189333009) (lf 26941189333009)) (node (lf 16174948497) (lf 7248535600) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 7674593213570546450452) (lf 16577896691) (lf 16577896691))) (node (node (lf 29138736029701) (lf 12215148598) (lf 9002947967751213940810) (lf 29138736029701)) (node (lf 9076653868811560468630) (lf 116560715481146) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1044957721713770556) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 7748542319452104507412) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 103914654638229) (lf 136349106503696) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559227) (lf 909832137485139980) (lf 12953559227) (lf 12953559227)) (node (lf 778327) (lf 1099000918181838922) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 9002839863767970807850) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1220741) (lf 3408183) (lf 7674737345251296985138) (lf 1220741)) (node (lf 31339370061863) (lf 9298239962830412316700) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772377291) (lf 1004423674323501094) (lf 15772377291) (lf 15772377291)) (node (lf 15772246187) (lf 801717706734059532) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3342697) (lf 9002893916859104002108) (lf 3154255887)) (node (lf 11289668611578937106450) (lf 9298276001523035996206) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 133605361361107) (lf 936853737799548978) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434528969722038816768052) (lf 936830091722620948) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237015) (lf 783705503086870544) (lf 9003002014245277368400) (lf 1237015)) (node (lf 66524279119897) (lf 7896161339924160348238) (lf 66524279119897) (lf 66524279119897)) (node (lf 991319) (lf 1004418178778546244) (lf 991319) (lf 991319)) (node (lf 68727732084829) (lf 9003001981259928535060) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 221207) (lf 864786790262095896) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 122604942622732) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1099000918584492112) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 1044932977064558640) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 990889781804892210) (lf 13355901063)) (node (lf 1342130966965346314) (lf 9150404808059149271080) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 114362766885004) (lf 1004410480452206634) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175194319) (lf 7748515293456293724172) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035244966473436872716) (lf 3342709) (lf 1044938474891575356) (lf 10035244966473436872716)) (node (lf 4094074931) (lf 1116998268757737524) (lf 4094074931) (lf 4094074931)) (node (lf 51132995625029) (lf 1004410481391730744) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 7231952420594004721684) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644179) (lf 756683905725431824) (lf 3959644179) (lf 3959644179)) (node (lf 136352328261800) (lf 119861129461846) (lf 136352328261800) (lf 136352328261800)) (node (lf 138003542139083) (lf 936857586962661446) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719037) (lf 7231952430489609371686) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237135) (lf 12214255640) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 860290892853379092) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 120953527591004) (lf 7852564549) (lf 7852564549)) (node (lf 3227925) (lf 891820483057057840) (lf 3227925) (lf 3227925)))) (node (node (node (lf 5033517067) (lf 3260747) (lf 882806689282687032) (lf 5033517067)) (node (lf 26941189349415) (lf 138549740404776) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 107758515421232) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074449) (lf 8117504218126684389388) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570453523) (lf 3441023) (lf 9002920943954426413126) (lf 5570453523)) (node (lf 31339772698647) (lf 102266795671606) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785989) (lf 1098979471933562936) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 846758101054357524) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537319477269) (lf 1134986279256490000) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150620029082) (lf 860278797688422412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567320846287716436) (lf 936859779543466058) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2105591) (lf 8117504232420335550502) (lf 2105591) (lf 2105591))) (node (node (lf 12953329809) (lf 1135026961187029016) (lf 12953329809) (lf 12953329809)) (node (lf 5302181895) (lf 1004418175557320724) (lf 5302181895) (lf 5302181895)) (node (lf 16040911015) (lf 6789068428839538032652) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 945870276460675120) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 8560118010396182773810) (lf 1335431)) (node (lf 100616656707719) (lf 9297996768450533867548) (lf 100616656707719) (lf 100616656707719)) (node (lf 860229) (lf 1004403883113906214) (lf 860229) (lf 860229)) (node (lf 1117024664621465768) (lf 891789696731316236) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10537246859) (lf 3277149) (lf 8560235107285029503032) (lf 10537246859)) (node (lf 62125695688721) (lf 8855301942174068244526) (lf 62125695688721) (lf 62125695688721)) (node (lf 63228026216531) (lf 134155384815664) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 6567806583544469602324) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371656237074) (lf 13825761358) (lf 9002956974950468698186) (lf 83418980840616371656237074)) (node (lf 66524279136309) (lf 138550948364346) (lf 66524279136309) (lf 66524279136309)) (node (lf 47834326425623) (lf 1099000917242314812) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255135803) (lf 9002920916466635718676) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 10469212184) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559197) (lf 945832893065191436) (lf 12953559197) (lf 12953559197)) (node (lf 1827023) (lf 1004418179583852624) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 8560199070791429079082) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 8117477217419641045042) (lf 13221666949)) (node (lf 7046832169) (lf 7084333443002902364200) (lf 7046832169) (lf 7046832169)) (node (lf 14027415749) (lf 91266713640998) (lf 14027415749) (lf 14027415749)) (node (lf 13429788193594314408036) (lf 7453313345080875483148) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956871) (lf 3309933) (lf 891816087560699964) (lf 9731956871)) (node (lf 102816619585683) (lf 12214255668) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953375891) (lf 1004423675128807474) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641320661) (lf 1098959680723877908) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838921751) (lf 864770297587499024) (lf 990907373990936658) (lf 5838921751)) (node (lf 66524279021593) (lf 117661569302606) (lf 66524279021593) (lf 66524279021593)) (node (lf 696345) (lf 1044942878508122180) (lf 696345) (lf 696345)) (node (lf 70926889492573) (lf 801731996492890150) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 778263) (lf 1116988373152940056) (lf 778263) (lf 778263)) (node (lf 96718788228421268288241696) (lf 860278798225293332) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 1044957723190165586) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 891813885987192880) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92368641507460) (lf 3178821) (lf 1098976173398786098) (lf 92368641507460)) (node (lf 12550758539) (lf 8855301938875533361192) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 990896932791222314) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7748524300655548481548) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956877) (lf 3449251) (lf 8560199085085080240196) (lf 9731956877)) (node (lf 4094107701) (lf 1080977167783411764) (lf 4094107701) (lf 4094107701)) (node (lf 46734814781461) (lf 909832140437930040) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 7748461254658811691028) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 783705503489703952) (lf 10537361547) (lf 10537361547)) (node (lf 67623924949035) (lf 9298239994716249522262) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 1004418178912763974) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606779068) (lf 8117396146029278461990) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826959) (lf 963875879145439256) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 882786897200971796) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 127556167499880) (lf 15638241477) (lf 15638241477)) (node (lf 3408153) (lf 107759387836464) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624254603) (lf 3211601) (lf 7748524324844804292664) (lf 13624254603)) (node (lf 61026049810471) (lf 864786790262145070) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297806) (lf 111063492804656) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507124957392) (lf 8117513225325939146764) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12013707411) (lf 10939924496) (lf 936857581392625734) (lf 12013707411)) (node (lf 65424633258023) (lf 9150449851752004452406) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 1004410481660166204) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445950943288) (lf 7748515297854340235284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569877) (lf 102264245534736) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 122604942131212) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853205) (lf 990902981514461258) (lf 14832853205) (lf 14832853205)) (node (lf 2056439) (lf 8117513239619590307878) (lf 2056439) (lf 2056439))) (node (node (lf 1466531) (lf 1117024657037197336) (lf 1466531) (lf 1466531)) (node (lf 118211393151111) (lf 1044940126843371540) (lf 118211393151111) (lf 118211393151111)) (node (lf 9076870068535266164902) (lf 7453151215494289850380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 1098992666072973360) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p35103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153a2a5c5950a9511ae2cc846a88530f64214442d87b210b2213c3d9084d12b61ed84aca29f13ac8a743ef87ba0fba097c59b025d48460fd9210a43307f490c52098766482290bc3e3242d47ce31691f2a47307dc8f051cd8d4e47328c6c3d5231947162ea91a6a35b013c8d6518b83fe462a8e1c3ab238545862cd91c4826b0edc09a45898b124582146c3b705190a4e1db82928907167c24145638b36158a21ec3e10879456e0ff915a88fb167c23e447b8b3e11ea240c59f09010c461da8310862b0ed418a4317876a0c5a261c3e309850dee1d9837a845707ec115422d83f608b2163c1ff058d0b2e0ff82ca89970f8c26544c587c61312112c1fb0449102e1ef840a8a5f1674297452d8b3a14b2295c59d0a550c3e1da830e86270ed418942cf83fe0b3a164c1ff05910b360ff82cc84d307f4134440d87be1032204c3df081110161ef8404880f0f7c20344c987c61322293c59d0a4d14a62ce8528879b0ec41e643cf87620f3a1e5c3b1079515ae2cd856a8acf166c2b345658b3615922b4c59b0ad148a61ef9228a41f0f8c90751878b3a461a0d6c1ff035946661da9198a46f177436647e191be1f82147c225045617dc1475235820204ca919c28b0192030402f47f18fe2070a918c5bb0d99204646f88109073237c41c522da45a1ada917c6590cf9068e0b081a2a45b219446a522b8fb62352914c0590bfa1032062c0c9018a0092913c4d309da13a477f44c787c6131a912c3b7018204d2911c1530309488605e81e08fdb21743f643ef80720fba90fc5f30c3948762a0853313e1486e32a86530b89237646f88dc93a7274c90d89a9064a269a90dc33d065629424e9c33f06520cec4e950eb9e0e13548754a578eee1dfc3ae44c78d4e131a4edca5713b5131e08584c6a4330f8431b85c486ef0ecc1bb4aff809a017a52bcaff06720c8c52b4aff94c20c9c57f49db93b626c419089e4a42f040426452158bf64842909c01d00bd4846026822aa41f166c2ce84c28bf717ec2fb8792a41b0a7c550520b87c6040426352098e4e0dda8e0c7a52381481e1f184c6a40b0f7c2f88408844f07ec2f98226a40702dc141437987660de2900c161035147fe3cb86ad0e9547f60f980a901d90a461db8290a3f70ec40fa83caa3f30a3456bc6610cba1712561c07104ad274621e846f08b927068ac89c113a22ae419e8ac293a30c8c1958ad6938345644e889c1064a27128fbc77f0eea1c5a8fac02d23dd47ce03b8256a3e31b3c34d850ca3df174c1f44865914a21928f6c0f3005e0bac270918923d7460c09047db914a1f6a8f4c33f0d6d1f7642787dca3cf16e42dd8732a3cb16c42d98732a2bb17f48ae51e38f4e1d7a140c64f075e0a7c05b8280a3c3030407651df8f4e0f428eec79b077d476e0fb83d0916b174445a51d990261fea8ebd1cb0f461e4a8eac3df0b3e167420651d38e0a1c343c951d180ee0952413c8e3104d258e14c82a312c5473e2ec85d521e5473608584ca86030eb41804b39896a12fc59c481791e6205a8e5c7230e4217128e4c62f0cc908a60fd8228a2bb07ec8ae43d387621eac1a383d2a38f0ec41e9447f8b3e033423f51c58e5212dc2b351c38e3e056c1b251c18ca61e4a0d6c6a702160b2a0d5c1ab038a06b28dfc5cf041146f604185bf0b7a16e41348165004946ee0738062a3731964340471985d2082a38ac7190eee1c528dbc7a50eb946d632191b3a33a1ffa8d8c171025522ee3a086448f6f1edc45d8640a35f08fc10351ad8b6a16bc20451ab8cda19028d4c74109e61ae28d3c02b0415469633591a38c5219028d0c62b0c81467e430919d91b222ea8cdc17102591ee63dc88d30d7146663768149062521c643888e310bd465e0be8094a32b006c00a8060a32721c447187faa323006c00a918f81ce01828c6c5d7006213d41f4518b8d4a1cc416651898bb20bac10551878dda052429551858246460e40087d991861f628c0c87111c61efa8bfc7010e0e1e4a8bec17d012d45ee24891798cae1a02323c1c9038e0a443c38314826b1964148412f8e4a159a034c135002e04ba033c0690026019a321c6470b46190a342d173025519fe33f87790d0945de3148644a2eb171433286990f2545ce07e80fb03c111fe331847e8ec70edc14747618ec21dd43b1515783fe455a8b6c007000645b2407c59f08fd1ef63de880e90d3238c43847b38f6621a2409c8e3102545c6001916f8c56095245ac7430c89222e3dc888a8f6b1ed445a482b8f7220aa435c7b510d545b6314842a905321d446c8888901320244728828a2d7191443888e3117145a63cc867485170edc14548159012239440a480791c6201a8b3c3dd07dd1f2e46387caa2cb050c0a38024a2c705140a0802487a30ec41e851618e4a058c2b3515f816e0a6c06d515d80b208aa1e0c3a90781456e07f82ca8dab016c02e80248d9f1b542d986cea2b345648ad8337063e274a8add15915fe0c744f2515986620c6c19789daa15719cc33890aaa2af03fc34e82caa1af108485a4fd5a1ae455c7ea5155a2aa0b7c1689026a2af0b8c168902aa1af0b7c86b4fd59faa435e17482d720453f5680a82db20d13f4e7ea86710cd63f4a7eacfd50ce6435a8aad01b05ae4192028c05100aa07824b6c29d054e25b28a9cb630a662d5a8a8c03b0265453e26884e31e55) (ReplayFast.packedGroup 6 0x4cbe4c78489167d4cb6260852ea6571ea430b867c8d431a9435053299dba0bac84d52a7804a03149535327805e080a10ec7630522097410e85c4a64b193c246829f0ce94c8e0e7856aa643222c2d6531f8eee1e1c33e531d815607cc0d4531b82da1cc42b353198f461b1438940bf817a02fc0125317a4820f0a98ac15326271c741b253118dd60c5a987c39f07a14c360fb930586964c12985c83910894c2642188aea60f20143fa53058f56471a3f4c8c50fd14c0e2b9857116a94c0619581390dae0c0a97fc53b0a822d3297ed2fb13f614dc4f852fb8a72150c5ad52f9829214ba084c109020a078297bc03900c94bd62588526a5e7005400d8064a5e315cc21652ef848e1872976c6130cfd4bae0f6838d0f360cbc1df52e9876605840f052e782c20de2972c58d015e057401252e3890e2d1a95ec663019a120209fc13f25794b869648fd4a5bf0d9c4218852a5bb0e8c05982728c431a74368461f8c3e16bc31046db827e1b6c0e1883b06014b6e258852aa5b3054c1d581e725b6060c06892d90fa54b6e3f392d98fc20542969d2d302ce0b1a95fc663257d4b5e14581d7062d4b4e0d692d305914b560db81508fbf210c3ef52aba55606128c5c2cd23161a9c2b352d38d4a159a968c03700c14b3e0a0830ea40302cc1cd920082bb057409381a4a59b0ac48e152cb85620d92962c13f25894b2607f82c6a58f052429652c58b2e0eac36d82b1060220f445852c3818a0a4295dd2bb09621dfc2b352c187c60f842b252bf819a0a4295ec6db06014aee25885650a5610e48b252b9806e018495bc01d02554ad60648060a56310c495852b38d5e046c79b47ef8fde21f2958c7750ef24abe2b492ad83a2203a94fc345238e1ddc3bc929ea5571fac423481990862062954c7ed0e954a9e12d8762a54b0d9c427854c8fa30eac42087d106ca04dc1578312909f213c42352a383a215a2950c08b04dd4a7610c828d05161e1c94e529f84320a4494ec1d706294a6e2fe8059081549c61cb9270a53309648d7c0cd235d4a5e3e38866a52b00dc2ee928ea52700dc4ed8024a52317e420552538e4a494a947c50922cd4a3607f8130857f097c15f52758fd62162938d27504b20f440e281c924e10afe15f802482bf05740af86d4a4df054c937528b82ba057c012526f871249ba944c0ad04e5477e0fb91dea2fb18148be41a782ba049c0d352878eee1dfc3af52858c8a4a0e3e388c0a5031b943c946a18d421e4a93fc7b50ff949f63bc8290a4e70584939527b809e018293cc7b10ff6082a93bc6970da149d612c87750ef20de40e888eea4e70964938c8ef0f020de2937c71d06cd49b62f09166a4d7230c429526989720092933c16324a502be0578129034949964028866a4c7205c3e45261a2c60c52454c0bb08d51b66398856a814f029c04d80248c97209c3fb82bb0db2192c454525f818223be12c87628fdb1fb4477525d84d209ba92dc0c123f949660268228a4af17cc11452558be211ea929c4310ad149462ea91c5249f46cc322524d886211fa925c16d0e6215a2924c1150309491e05680eca48b07a4921c7a1078149063e68858a42b03043b1520382fa3aea8fcc8c50ce947be056845ca3bb19341f9846a9197216c46547e38fc621628e8c7cf01b5470606082590cb21d8a8d7c6630ec546a62f99210a313177c2f8861ca2fb036c3e78674a2bf222c431454b8e36152a875c0ab0349276e024804b03c11fce00887f293a7070c45647cf8f9e232a4e8c6570901258e46685ac91fb196414648fb82161a9c16648f98026007409948f787c22742147c1fb051d23d61db91f891e707ec90a48f1a44e43aa475c02922f923a62e891a89177174445d48e58e464702471c3af2405237e4e989da91b30a944b143a987524772469c3d523dd231e31691d0914f1eb434046478396191a452c02f2311225e2e791ae87870ea41e1442f87b210ba42ec1ef22bd0c0e1d6830285070ebc141442b87b210aa1b1c3ab06c50a161d78284877f0ea41df43e987aa0fa2255c3db09550fee1eb83fa894f0f6c25344af87b612ba254c3db095115362ca854c88d3166423447ef90ba1fba42dc85d10b5212642e8848907b217441e481f90ba207a3e7c85d0f9d070e45381c28fd7229c3f5487b914e21ea427c8a7112d1f3645387cc8fc7229c3f14805909e20123e3c84f0f8d00464528010914322944504883914a220a3e2c8a50f892236452888c918b231c462481b918e206a07cc8df01f120ce46f88328d2b23ac34a47bb91d61eea461c8eb11d1224e4758892908723ac421483191d620c2454c8f311511f4647987d0908323cc420483591e620d20f8c8c303e1233646188d2913f230c44f484d9186213241fc8c3107d227646c889c90eb236443a484b91b2212a412c8d910491f0646c87c091232394448487f91ca21fa411c8e510451fde47187f68f63238c3d8488591c622123b9c8f90ee522c647e8772915f23d43b948ad91f61dca455c8f70ee522a647887728d2b233434a45ad915a16b23fcc8ab0b591fde45485ac8feb22c42d647f3915e16b20f8c7f903e1070e3fa81c28fdf1fdc0e147d38fe6070a3e8c7ef038503e63e980f88f771f4407c40118f7600423d8c7b1002148fe21e923d88da117291dc5d10e310d961d5836486cf0eac1b3454f8b2a)) (q (ReplayFast.packedGroup 6 0x32bc11384131951089e6a8800718d2370c1138c650b9e10fc1038cc519661ffc33686290f6d35461138007006600ac654844d1701089e0038ab92702089c9cd8cae996f081462cd1b30c81089e63284171572001c9cd8cb6800f31942e78007044e316401e844d088e11446a883d70bce370c10387fb0ffe46746b284171aea368431491770fee1d043498db31b36178427e91669acb31946a8822718b211346b24d51844e3164223844d000e31942e78ab9270235ac6ab8d510cd618a432088c1100a377a62cc00718ca173c55c93811b16370c103938f0ffe31ec8ce8c210c5618a462c938d1aa1370e6e18ab8a71f10646324dad812a15cc8bb4d8b97662ae49c08d6b044e001c63285cf192a08fc10388030f8a105c6d6843f0896362c6ea807301220254067817d2796301a113c00718ca173c55c82271bbf081c6e1c22f2665089e63285cf15724e043ff919d044e104c9ce8c7b19b20b446b58c21271e4e4a113c7ff233a370c63a4007844e2ae4632802b0066173c9c09333045e08140038b7d18f631d422684171905089e01982d105b6089c55c877d076a1e2c1db804d273a08b466993b719ea16bc2dd85090e2e1b42003c02b006631943ff919d1b86001c9e68bb29b8731942e78d45235618ac31493b2800f1e140e9844d088e11442b48dc318ca2ae49c083b5076e013411685bb000e18a46a884171ae9370e55c8c65270235ac6b2c4171b59001e3ff919d0ff62ae46329391005e001c2e787f70d1a1a4c8d58c071bd6370c280921699db05340904c65844e377c63285d519da2ae4999822f040a1ffc8ce86450e6a0ed41db804d045a17949c08d6507ae1fec3fb85bb0b5e4e743be878b273633043468de50e2e1b32676c22715724e7467682d12761361661c820698cb18ac3148c65271a36129e6cc210c5618a45bdcb7b271a2e5a9e5c04d25a14f263df886908554f1e14f8640a78b0a7c15389b6844f2ae41da83b70492089a9dbd39b276e2f4416c8ca0a76f0b849db53c38d36481a9e0c6810c314ebe31493aea77f1d048bb53bd8e824df29ddc74726f94ee62e08268a76f0b449cd8bcaa76b1bc435b53b398a64e3469353b1a73633029d7c6670c811f4e41c87d2a75b067c09653ab8f6a18229d4c0e725a14e9e2a884c2a68b4d1452353a58e224e8e37b8af0a7431704366539f8d3604042809206a73b09149995393a72618ac9c68c58a7370ecc1da83b705920b1c2dd801d04594e661d983b51a963074654539780fa09a29cac07101214e4e9c084131aa14e461da83b70bca0134116538f8c5200cc9c0820b0ffe467432084130cda31ea9c6c3b3076e4e2e31b9389810e09a29c2c5cb05ba4e129c3c53b131d02ee2cc80bb03854e16346936ea70722344015381876a0edc9bfc5fd00b208b29bec5d504164dee8d99176a6f31fec40187ff10d21f148ce842b0122122c320537780e64db29bac04f081501de03b862d08594dce0398094a6e321941f4518f809e463a9b7c6f509da1ada9b6c8030f8a02529b5c801119a1aca915c69b0d9547a61d983b51887042c35382ce98734cec048482d966a0cac57e43298d1a03c419482bb105a209c3ed88cf23d20482194c327065230ce090922b0d6d30b656a829b150930862e491aa983b1a741644acd87022b3260cd283012930560388094982706740344bbf804204c25bbc7350da52ae655c822f1866306460a82d905a20b5c16d8bbf183a3084621936b0e1630e42e78c2d03362ddc015820718264cee3e087fe985b0ecc1d8933b00d1304e1d983b702e2066c5bb809500d601c40398c13185a18dc134536b9866306460a82d126d23072611c03f251d30566118ab9049630529b4c3b507620d429b3c5df22cd4d962ee86d0a6c700dc9ad5361833a4542506ca0d14160e0c50a4c3d8dea2bc260acc390b9e308c55c822f076a0ec460a83510de230f29a6c7fd0f6a1ffc8ce85cf0cda4d2a61ecc3d0cda08143ff87fd233a1ed49a5c6410b4e182299fc02f0242460c10453398df22bc299bc53718531a4c07b84aa9847307455c822f03b20ed43c583b113824cdc99c933f0c1e4d3461185db082208246148803009e102c3ed852b26962efc9afc03726bb14049adc10102614d2e9a5814d09d604829a6d3490a122efc0a689cca67f093455c5339804e00cc0178c23177e4a3e2f0928ea66f0ed41d88c1d13824cd63be878b0e2530ce55c822f07660ed41d882c9035a4b2434e8c33177e310c27082eb005e17641048801119a4d3437883511382307255cc3b3076a0ec499f933718320b240d692c9266a1a746198bbf1572291c62191ed06724ce29acc20b26af1adc99ec8cd10014cde1da83b1267a0ed499f83b11572291c1db9336a6ab1cd40b883a4a6a700fc8b35337a66e29ea99fc3b507620d3499f53518bc20fba9a7c68d0d6d4d361d983b505921a1c34e86b718854d2e1d983b501de03c41638c18a67f4cfc1d8934518394d262ef83eea68f1a6c90b5345a68a0c8419389c4a68b26941918a48a6870ed41d8834ca6831df41da878b07620d34388533fa66a30641da83b1267b0b4499c533b8d8a0e9299cc34d18394cde14a8c14a66b0ecc1da82c925921a745df82eb18854cce1da83b7044b013411249d1892a2742998c38d07514cb62dd840926590a360fe81fb0519) (q (ReplayFast.packedGroup 6 0x11c10a4a7d915e282e4218364938716ac256490f80e618a49bc47c38fb21f0a456d185238921363c3867a90170b9c0bd91850415202693f820681eb01cc048406f87b603d403787b08feb0da416647e580e618a4215473b8c562b0a348c3050455192e8f591c48c7f1bb497c43a78066082a1adc0730c5245ac215427d842a0ab4412880a8343176c0198b8103420b5c1688b89170a0adc5d384e304fa377a1a7c5db0066081a13ec3b5076208bc1a642518462081a0d0c1a104fa2e2415b8ba7069e2dec2718250869f2e9c3c281d3084615a49a38ba109ae2b8215bc3b30762067c129427da76609f429e841f15e21c2c5d6427d8066176c10587fb1026209c401886504fa4ecc15b8b7b10d2201c0038b8505e208cc1ad82bb0b5616a43438693042e2e84004834e86b7001c006800b01ee085c5d085a70d360d3e90b854708590ade1ad91f3172e138c2688ba717421a6c2a89216856b200c432827f8066176c1f4427d899a0fa20c3c543146501d60c3807517e609f40d0834f17960bac665427d899a06842ed803307d2219c402827d056a2f2a0d0c5db00661334505418780ea13345f9800707660ed41d88ca9171a2f7401782d901e2068417882fd05fe334c13f82b71a8a082c40187db024605c40c38d4b074a1b141a84187805e2fcc65480f105b22e341358c530416200c3ed8123024207943ff8825100223343fd88270c560df45b78007074e0edc1d8868d057a1ae4474835d06be1cec31f818718ea4e6448787e50462192c155427f9952001c5ee81a105e2334c16c802f04fe082c15bc5d51a8909fe67d8ca917ba03c416c802f099a0ed41d887fb1006200444287db119a048c090817f1a7209fc6a583510bb21a349da427f81e2133427c8d330d264dc20d0c0071b8603c416c802f0d1e352c0d08cfb040603c426687fb1006209c3ed82bb02461a4c0bf8d3309f234e20d0c02f05b203c400382b7072501d603a827f03411a3e2ec868d04120aec41387fa87270e4c3fd82090b4a168415d880904250e4e40388271b910ade1358c6483432e345f98ca917ba0b641db81a1150209ac6298ab9000d06865ee84ed09ce352c0d08d3884ff01d45f9827f16e613ac5f98b8105b2176c0198007195e3544104427f84fe138c13f84eb17f206842748c0c84ff09ac13f8bc304d60adc625427f8726001c13f8bcb19960bac1db8c6904ee2a021c9c27f072518fe15d82bd05e20d740c3927507510e4e9d9834f85b60b64606427d85b209f215bc5db00660b6450542518bb600cc1ea825084ff176c019827f179632bc15a421181ee084215ac5db0066001c1da83b10416081c168822f046a2f441a7870b17fd09fe2ed803307aa09f416c8251841609443fd427d8bb600cc00383b507620fa443388050416081c170822f046a32841a7870b198106861d983b10342094e3ad83a484231a4c256407597e601d46528cfb17ae2e2401985db05b2084440188651a32234c68c80330bb632945eb82d904221ffc8ce84df09ea342c68e869b04a631449c68d651a0616c45bb917684a72f5c01985db194a0b6410887fb1026001c1298d031b66231a05dc0bb1159094600383b3076a0edc55d8ac715020ad4128425389e211246874211800e08241188c7080eb01d4139417780d609a203acbf313862f745f98ca905ae001c1d983b700ea314c1ad8ab914f901d6078802f05ae4e346b28d271a8a188c2d885c107b2175410587fb100a209c0bb873500e905de00383b70da6352c34687430fea0aec1088a8680eb00bc16b8b6f0baa082c3fd88010ffe204c413884d233a01d4629938f1ac901d60788007074e0d6c315825304ae0af41c98395056e18fc13f827d00ea1a3c34887a102ee0bf44e953b38bb6283e0198a0b995e082a4e1c3b31386283c5e582d7158e0d6c5054a0f87660ec41738ac7159e0e040598a0e9387270c2758bcaa76318ac32249c385ae270c2758a0b8bb600cc5e18d65180e188c2d885c104161ffc8ce88b50c8a2ddc60649c385ae001c1d983b706b629f413b8bc506b60ecc4e181150166282a9cec85b11c14e6e46688bca31f00d48c75399800e0e9c13c827b13a52b862a48ae0a72f048c3ec886307d14e3e3118644a6e314e42554dc9842616a415d4db384ee31c26cdc80704292fce1578bf30bb617649cc4bf39b36362c5f94d5184622df25f9cbf31aa21bc401991e9000e36cc27a82eb231a219c4318805119a082435b82310d1632226d9c033000e13ac1f48867100a36841038231193535468f48d5109be13d46d08dc89aa300cc9c78d7526e235d40198d5107660ed41708db29aeb35d4003539387d24e468cf8640a71f0ed41d8834f270300cc1178dde97e747a45f98da1181a13745e28033000e08c46ef537185d6082440188652319377e65782069b67307467a4da187660ed460e4d9b9b1647a415780071a662f740178da11b3636cc1048dc3846231d26d9c68b09c203cc3fd8803100222143ed88cd0956048429d86b69b430bac9cc4d9b855e4e626c5c3b3076a4b22128c21104a21fda6bac231046631b26b5c277055535961d983b7272d3546657820899d313746744cc58dee1ada659c4df07d132be9b8880298cb314c55cc27718e91ede31588ba800f2ae49cd8006844f01cc2a4842c800f001c6328ab92702) (ReplayFast.packedGroup 6 0x4ca639c68b0d6d31464ce841317c92ec61768833108927de4fb89ef254127de02f89f7176200ac628889710061f146398d8f00e6024406a8db10896107c6a44c7380be173c01588970ffa1ed411f866d23aa30bc8ac8d970dea1822628c9f7176200ac02f85cf1902326431491d518a231cc0cf8de3193e46ac03451d58c5201cc6d991d5099a141428392f898a307343bd837d07a200ac2e78207238a08bc120823505ae31bc60b8c5118d54bee07f812a912f00ac44b51ab93ee2ec428284cd00be17246d991ab1afa320469583db0cda4e448fa51ab93ee2ec4282805f1b660f6420f85c91a6e36ac63c868b23561fdc45c52f987b21fec401886507d234dc6a78dab252f1a2c3fb527f8b9236dc6019217a34a118445c88690fc947562cd88030ffe1f148ce80950c8a469e0b887350b2145662838db31afa200c432803722b249b4695515987b613448fa4de98b9e081a6f1c19f0b36141c28f4dbf882610744ce8d5a9b6713ec5ee4bb193ee2ec46d98be10826017a6d9c44b00be105c5f844a58f6212943fb4d698cce12624fbc9f71aa3017c20c8bb1933a2f924fbc9f7176235a46d98dbf00be1dec3c4870f13ea35442a484191ba726746af4dbf976227dc6b48db313ea017c37a859d0b3637342a4853716ad36ce02f84191b5b26746aa4c2f8b3a167c2f485e7185e48a46aa47ef8fde11a26d5c59d0b3e17a42f38c27245234926c4c23f18f135a65d889f700be1dec2ce87890b3e1c3c6a18d2b1a9e1bd46a885491a6e10645f68d250b7610126a8c59b16c5350e20f805e99df00dc632c2451941300e2ce859f188e48a46b94bed8b3a166c6324bb180be267420c8d62966f16742cf85e90bce30dc9148d6293ef2cdc02f8bb113ee17849a94bb197f22ff45f68bf718161724314822710d222e46014b3797622ff45f68b371815330e2e791a6842315241084b3780e6133402f85c90c52330c5fb84fd17c200b41f4885f10ce218443487c7233a2cdc2164cc38c52017c1138869117218a42e48c03a3562f225d8c50913ed2d0634e8b3d81fe0b3259bc0731b5927de045845a8feb0c148ab43a78bb60e9a3e0c69d0fe919ee60a929711a5017e02f89f71a85017e33d805f0a0613f46e98dbf133a35a428c87c1088e36242a48d0a8f8319ec02f84fd1b7e1424601899d1ad214642818dd30b3a07340ea8bb1034a05f4516467b80be27dc9a88d4280bf017c4fb8d431bd21e0c3bd859d0cf611443e0467b8a7219ea02fc67b0a7237a44fb8d431b662ec43c4877b0e1e354402f8d890f06167422287c19ba6378c3ae874116b9017e4ce8d690cf6017c6e987c11b7e146459b8461089636aa59bc59d0b3e32945a047c18cf616742cf84f7089636ac2308b3d0a762cda02fc073133a35a41eb803907ba19ec2ce859b0a9236fc8e689f51986300c16e80f1005205f40a6812319de1f543eb87b10f820104023808f1876033c122805e9b6737a46d984ed180536ce6f489f509a636fa6a8c67b0ef61e242cd870f16c616742cd853b16ad34ce43888d29a3b013c8ea4d178c5215242134ccb89fa2fe23dcc7b910c527de4ce84111ad127d627f8bdc93df166c2cf89c7810e18dc21e451f8eb61642233c69d0599119628f851d08ce11944e9467b938e19ec68e8d51138e27bc24e89e893df166c4f949c7938e19ee6f487890ef61c3c8ac867a938f27d46a884f91b7e14646b4899d8b3a167c5e1467b93ea1e343bd859f13de300c4fb89fd0b1e332c242867b13d2345c4ce811b138d345e24389f8999727d44fb89ef1806378c6d58441089e112c6c48bb11a8600a42e98d3307d221848ce917693ef27dc4fa49ef93ea27bc4fbc58b13f927be6a8859b17ba36fc66589f7093a27ba665c9f50b1e01a24facccb1ba6166c4fa8dc9039a075468b8d658166069268bcdd31a2e166c4fa8dc9033635946a889f30ade27a428085091b7e116c28c92169a2f374c68b87471bc535966e98de919961d046f14ccb93fa27d66d98c0313ea37a417589cc93eb36cc6018dd31aa2273416c8cc324ea36fc26d89e91aca374c6d98c03139a0b6466192751b7e166c36291f91b12152466589f4a4eb16742cd8bd6a42f35a48fcc59d0b36167c20284070b72006c21e4db39b6647e490b80690f061dec3ae83a1099a1b142848de306ae350c2ea93809bbf00cc6ef5217874647e63c1877b0ebd36ce6d987830ef61d743bd87891b661c446f4916b93fa45664e686ad13f536ce6d989cc9b93267c4f9857313f936ce6778db305be0b841688d171806330c34e80ff07360b326d9cdb31aa1370e8e391589b6733bc0ed859d0f12167c17082d11806330c03491570a020c549148dbf1acb14646b44d518b3a27c26a5c59f0b3a4cba699c4f509be37a468ecbf91b7d340e68183c29a3316742cf8d0f967e121c5ac4d0b8b3a166c5ab4d03a3f2215a665c59d195f14dc2a189f0994b1bc42ce92fa97972f2c5d84ca1809a0192638c2770429319608084ca98a30c141a64c4b8a762b9a5eec59d0b362f725fcc69b241d2f7608084c497af0f8c8e64bd185d608225bccb9524522de25e5c59d0b3e104c5ca8bc3809e101a5d3c6291743174c9c94b9786fe0b748e14b8983f609325bbc4fd07dd2dce3d4871695c34e1c4cb4ac78b964dba561c7db111a048429d84aa9573)))) (q (q (ReplayFast.packedGroup 6 0x1829e9c7870f021aa490d53d180ae101a9e7c1cf038e0692996c01d02864cb24c5c98b091212345a2498b9316121c4ca53cd8c5e10f29e5c24b00cd4ede2fa8408a76b014c0f053a5843e0c529d1c5e904294e3e9c782db05b23c4a9c7cec705d640ea9b7d36f20ba0bac767536f85b60b6479d41a183422e32997c1d503a64a3e35082cca4ff167c06181e0a42f07a40f781ed1269477e44e8888a3b3165c5ad51cd93f614d45ad518585620bb28c1c3a123bd36ae32d85c49b131e044074d1d8fca18a422f8d690c8132ce3bc87810eb931f63d1870e98cf124c0618c6583ee491a1e7c1f5079d314626a84ed09d6353c5fc8d36985f125c3404c2b9b2e27bc6334c298a3230a259bc59d0b362bb634d84ca95d301340304adf8d3a1b32538c02f230a08224e1c2e104111fd62a489c3044d1a4645291d9118d18b620c8424898b109420984cd098a2fe431684d51a6d1316017862d099a16742cd8691184e353c17584e11a6e0f8c8e684c5241e32b407785bb0fea4e4c1778d890d1d1fd66a7877b0f12180438893a319ad1a4620984248c5b109453884cd0b66483c2f0862d08a21114225869109c21fd2538c4cd07dd1fd66cb8bbd24fe37ba348c5cf174a35f46cf92171b8d18b63168ddd09c236ea316c4f309b637322dec0ff0265127e8c18cc4884b26742128d5b0c02127c06780e716f231f444b88030f8a27dc01488eb01ea358c2208d54893f26742128d5b0b3e12643c6877b0c0219f2212c99d14e2340463e86730ef61214300878d0d0630ac2de86910b7216842e7862d047e2de49978d55084a35441738b36884b0f642ce859b0b3e4e049db87f515be2ba45768205084a127c98347f585ae0b7c6d587f5273129c64ce8c7d0ce61dec24286010f1a1a0c61585bd0d2216e42cd823f185e27dc6a88b792702378c99793b71ac635542a48a7115da0884122915727320b446d54c2f933a30ac3bd84850c021e343418c7d009a1a442dd879103be2cdc16c82e11b564e64182824505920da41474b378ce62bba316c5bd0d2216ec30085cf13ee18b4017880b099a2fe426a93b68c5b16742cd80ef01e6132c9db45bd8d2216f46018b37133a18b259bc59d0b361a2c34693b7239a36aa316cc2b1806172c34885bb0b7216843008c2f18a227dc6a88c6516f22fb459b932f276e35541ed87f70c5a4a3c62d4c5198060bac01785cb18fa08fc1048801119a4dba617cc2b0b961fec4678c51005e0bac1048241273230bc69284f50c0e1ada628c8cf0ff630ac2e586910b7616bc3008d5118ca00dc59b82090066349467793990dee1adc2669166966f0b6c1718dab27320c148ad482b85ca4e8a348cb371b5620ac9cc8d1d18561804628869105c635446018cb3083e3492628cb371b5620ac9cc8d1d0ef61e243008c511a4a4e3c6a893b519671dec3c485e10a121c5c3104c51966e36ac41593990482173c93a93b70c0200cc104880310ca31445bc8cb313ed314601985cf166e36ac93a93b71a3a30ac0268dbf07d2039c26f92d118a14e3e59b8dab24ea4edc4159399005e09042e7820910061f6c676c0f309aa33b261ec4e10d6d2cde68e8c2b009a16843c681df03b61e241578b3727320c4c115822d045e1d8c2e782d1187a300c9d280f1005e082440187db271e2fe42668ceca74b173c11785a10c0235449c0938fa76e1a4c947c9ef1aaa0f6410287fb0fee18a46b74c3da7321dec3c486010d564e9259bcd1d18564e4c61e8c2b048a01342ce859b0b9e0b640178c7d047e08243fd8827166e1a1c34993b70996005c0324c65847e31f261ecc2b0c0233bc6a845a18c0217942f485e71a3a30ac2d08d51187a36ac9478cef273130f630085e50bd2179c68e85a11aa220ac9cc8c3d18ca300c28493ce8b4317a42f385a10bca30ac348c2d905c236ac3489398a51f0b442d04dab8b3a167c9e64c658b42179c2f4860113ee35445bc82d105be32c49c78d00987b0b8c2d04c2f8072319259bc2ef060a32c407882ba8b43179c2f485a1187a300a415c99d18561a46122804d0d2116862f385e90b424edc5fc84fd279d168659b8c2f0bce17a42d085a90bca18049e7882b1aa21424571482b81e600bc4ce8c2b27260bbc1828cb1057620ac400820a998b00bc0904b378bce17a42668b3718062fe466293b709a236aa59bc5e70bd2180426984e509da4edc59b8db31aa1331626685e70bd218045fc93b709aa133c4fb8b3708a22de2617c5e70bd218049e589f716f24f449db8c2f099e134459b84511b5530be2f485e727a24edc9cc8601279609046a889f716f200ec2d085a9083e36ac2238c2f251e300c66288cf11ae22144028209000a12b42a48451166d4f4630093cb1aa227d49e7c41f1b554f36658922918354f2e2f385e9273205343c486010ef61c5c37e89faa76f16742cf8c352452357a9dad3a5180533162d085a9198930f6355877b0f1218043878c3ca73316742cf8cdd2452307a5bcc59d0b3e2de29c9c24524214e4613a8212a71f03fc0cd9150a70f4e1c16882df194d4e1e66882d71945312e2ce8c4b13994e062808bdc97972f2c5c85379809a4bda9b8c30505914cbe2cd859f00fe10f297cc19f00d14a8631487f68fc71f8c1df4d8f9b1e15246e34d319b7e34c28eac4f917f146ae3a086b0a2b3136435c4c818042) (ReplayFast.packedGroup 6 0x279a05dc05d0ef202b4a6091db261e07dc9fa948b072e092c137922129b6075c01094dd058e02ec4fc918313f62734301936f18ce1fb4a6186cc8fbf3ccc16c90548177510c3bc91db072e09bca6d8021058e07dc9108137049e4fd418c9183261e19243ef879d18ce1fb4a6186cd29f228445418af315ba2afc05d8ac88fbf2bc45198b1d16d60794089926f0fbe0542a80c25f011148863c7878d29b653f4910497d82d225f2a7fc313048a0c5aa7ec08329b502ee0f283af02a61c7436b8599017553ee3389146a9f3180c9b754f7a6de105c9c754f58f3e0efaa79c2d7209d53c681382db219d53be034810ca9db0a7455254eb8a762d62a74d0cd0cda432aa73c29d1565539634e82caa9c7030c23e54e185b63b42a69c27715715346a6894d2a89b276419289e2905b513441654df896a14aaa6ec78f0f1a1a12a6dc63104d15306a608543299d536696392fca9af177ca4654d58bea1012a69caf1065e534c4ff54c38b5e530aa69c9e5053a26faa68c33d0662273c14e89b2a99f27e44f0829d137551cea3f9472943f0dfc1c5838d143d53361378273073609a2a65c9e103ca2882a3ec69d28f953260fe826ea98f09c41bb8268a98b1e3c3c0878d0ef24f6ca4694c38b621992a60cb6716620a74558407b80f601e40f054bf820e0dac16354bd80a61022a5dc99f02362732a5cc50d0a2a1a6c36654b78a160404095547da8fa1442a52c543294952d632a865727ce1e1c90d932d0a5a02fc0e380eca9670cdc52454b183e64f7c0d254af8afe158aa4dc1c72935061638d857302aa0612a51c16d294552b62bf931aa9570cac53d54a9a4b20c5aa53c04b0295529629f8b52a94715fc8b052d783fa07ec0ff92d6a943018401c8456a93f17b430d549d803e10223f6c5bb0b8219920c2c1850fda47fa0c1c38f0e3a054c937874903061754a0e415d8156163407693df02ba069401b80bea937075c0765499908e0d9296cc38525b1525e259852aa8c715d4a31549583e6030c055849301d9524e01d812aa92316340d5548f83f607fc1884893912622ba955d2670712054c955463fa76e18faa46c5ed0c31522e1a293f49b57197c6d554899e5e13447825487865e2bc2a42c7bf0129520e25994818a56149c0a38408a8ff0f8c1ef8526a8fb07fc1f186a70b894a7e1a2929f0c8f0864323547b806a0192a3cc5d5040d51de3538510a8eb07f40fd93eca8e7459429654718eb61b3a7b6c2311ed951be2c28568a8db125c33f546b8a862d8aa34c54316d5519e2b581cf0a5d519638d815528c71d2c3f6818486c71c741b154618a8629d2a2fc4230ad5517641c8300a8b703cc5385459847e08c47bc545795160ac454854558a862ac2a29c149062d514611f913a945751445158a12a8a3044c08a8ae494570464515544f809e11f2a26c33d06462c3aa25c1f324fd50e6a1c89e0a89304e49ec54478ad2158c0b39206a88b00cc1f454438a862d9aa20d173029550fe2a18af0a87b121c590543b86e60782a1cc543166150de08381e0a86b1e1c463c7790e2d205613b8ab9102a231aa19c5eb07f550c60b68165099150be0a48314a85b397420c8e78a85700cc104542980722ba26cdcd9b0ff5509e9ee9425803a01828b8c62b0c8222e44608813100a45c41034ab98bd62ae2a00c1072801508e41187fd040d50860f4838f0751507e4498852a83b00ac46e9394a83300ac04988dda676081a3f3c11302a11d368c9842c83171d340c4c189035e062a3a6c6ad0f321f9c3f588dd11da47fc3a6876b2831506e0178206a82f0baca0b54198cda1bfaa0bc4f52765505620480c905154f96a03805927c925f60b286d492df25f44b78939063e24ea4b7c32b066e25ba4bec97d15e20c744a25413a8262bc4560832b139d504ea098337063e2762a09cb0f063a27fa855d0ab213219b484b405580aa08aaa08c5dd0e26187aa07c04b0a5d503625a8024a81716143ae5409a8062d9aa03c059045150162a18942906320c441b540393f215045a8540186d60b32959caef14622d449598b68a58b1c7496253ff8cda438a8e6d40127fd32be8e68caf16a5500633986711e714ffe793866d1e494ff6026804b062d4fee1b48316a7f31de43c38712842b205410a53f78f0e1de438753f583ee471a9f9c1090995025e3e280f48127025c0018092a7e3013c90253ef81de04aa9f6c0c105154fae9f593ed06620cbc4ff53ed95e20cf44e753eb966a2b5419b89e2a7d30a2433253e7809e10229f2c663276d11c623893b6a69b048c8ddc00d012932de01a804d237522b62ea8cb68c9700ac45643298056192a172c2e506514a9e14692a6843b2b5c10e46db8b2e1b6a47bc62f11ed06865f981a0a35717448d5468f85b61a3a405c02b10154cbe11f934ca56715d495948f3a66623ca90ec107265d473690e91cca7c700ac10349c3805e270a9f0c02d07d14e962e99176a34b17248d25273873649ca057c58d015d477624391dca62b05149d24c51899a31425bbc5e116ed499e1c49314a4a7161492951f58b0e499a1eac3d523e94d1e280934693a3030c4e845898b36162261dc62d18754f7e0e281d101d9283e2ed84f1141d45be038916e826745cc09953dd806e04c2963c6ed258d4f6e2f685ef0f254c3e0fa930ea7b31b5c18053d7932612245a153d58072)) (q (ReplayFast.packedGroup 6 0x25163538944930718ac0389285012125fe017937c92c3174c8e7494b92963fa42088fdc9297106420f8fd68db71b6ca654947864a0cf44ec49438c0619d249fc7870bea5204a6a493da87a2cba49dc5cf283924d6a5289e90a7a27ea465c7a1078520f629692fc906310c423e47d19196490a3cfc76b06cd026e12d809b04dd1b6e0f681e9133d18fe05684568b034b8c5b345419066461229dc93d27b112263c7878d0c6209a4a7e808103c111ae1d586d7063e0ac4458883d109211a69ec81b7836e0d920c1c5810eb902ee0c18779261e02ec234920c817702ec4a0846981761de40c1930f08d1062e1d082728307060c0c544698a8640520c5c18b017609bc8ca94da8307060c1ce8960830720c432b818b01761e043bc818308d627ec4e68941133e279c4fe916b13764f140f383910b320ebc2448397079a0f440e283770a760c64234453b890a03549768adf1ca112264e689fd133e0e443c087790c921e1c4ee81530e3a12244eb8345238e1f440e281c711ce0c4c8ff88fb0ada159c6e444898e3a1e5c36b82b1115e210c9334469875e16644e683910f2e1e043bc8649079a0f441a281c5038e275c36b846913e212240d6837713ba054c38e82b114f912263c3852a88d3275c4e687810c9211a41bb92c513b911a64eb87810c920abc0d6813f0db620ec0aa887b13e6517c234446b9062060c3cf853b0316195c9e2854303d6195c5198b470a821224235454195e2044c3c087790f0e0c6418e83cd238e2c2c1cb81c5038e2c7418982af11f64aac2b685730ace2d8a235c657168e16643bc8af10722044c0f587870a820d141e691c7072e071c58e831302a61c7496c82af11f60d9409d92ab108e2d6c2b9887b08d62d8a2a0c657168e16645788113161604e496c8541163914ee32b8b6b146a2bcc5a483370b3218fc5798113066e1e043bc8787161a04e496c8b1f072e0f440e281c706ee06b429d852b16b918fe5a48599146a1de457981130f0e0d1498a83cd238e0e5c0e38b1f06264b6447d813b0c7e2d723cfc0bb280515061cb8272830702ec0c1920d0176060c2a18b3488d71924235846907e2108ca334185808e085a0c1c22f127e26144cb89410f3e26644b9894f242e252ca7a86ad0a76044c2a0885910a2214c4c78185131a1fac42088c3132612c40c194ad12fd22ae9c5826e906302ec3bc8831261e25a2418c0bb0f021de43c3883113360d141e691c706fa0e5c1d081e3038a071c18982af11f6260ca8788ab140a0a7c51848ab953622ac577811316362da495581850ada159ca7c48ab853e2b8419b811315662a443568bb124cd20de2ba9248906302ec4b0837d13360e5c1d089351276543c4188b09053e2a2a418c649075a0cac36b883115de250c51b8a1d0f2e0ac438e9449106e20e442188ab03760d924a1cb1b022604e4195894290630a7c502829f128e2b8408986ad06562a44a2b9185106251224a3c13906562a1c54b811312870ac40a992d928921db449eca0b106d24ee4de893b156a2c3a49dcaf1132204e418e8a9514122adc158811324ce4b64422876f28b924d6324896f132e500c4a1893b126a24e449e89470f3a0eb436b82b10e3a499c4228843107222bc0df93d8a807150c4cb4961831609ca4a9c95312c128961c2838714491e7e3cf94b4a78b02e405b8aa2a02b2cd44cb418b831602c405186570caa02ec3c3897727ce007c616d47325f924be1c88b1e831702cc0c5490185ce3ca20c5c0bb0f0240540c5899b2a1e24042a08c2d2806244e14f8aa49203543c3c08541185a26320c5c0bb2a1e062c05880a303d602ec80a878715c2240414f892d125e28c45b4940329d6044c1c89165030a4b6c5b049018a822444a848913140a2acc552916502260e4496d818529f1062e05d901501161e1ca87899511fe24044a7899912e607940898391030a0cdc29d94f90316263c2ba898d014602c425891650a55062e1c8818aa3c7425c37a909aa02b2a6c4cb4ab19daa0b6480a495392a60a9c5584c2d8742162c8f14b2b8a862732570ca83053e2bba55ac29f151d260e8c38982951303fca494949853a25224c4c0ff0166524a4a2c10b099124fe544894513120cdc49f4945865e0cc44a24a8995e225c419e893892a7254c57e499b8176266a501c29f140525ee023943292ef00d4030496192f225844bd4953853e2a224a5c953071a0e3c4a5495392a60e2c4bb4ab185362a324b0c29d12c125d64ba895e955730b4153829f14fd25d64ba829d12e12a6e5588991853e2d9a348c2770d21260e570950e92cf26444c1896692d32ad44b4499193220a7c14d8b2a93232a6c1538aaa92d325a44ca498393060a744c8520d93c20a6c4dd4b3595620a6c598499b92da266c55acab5165e0a6c5574ab5854e54424cdc969280925b64cd896d166a0a6c55a496d92da48324cdd50b133526f64ff89bf053e251249bc9bd278a24fc14e8936aa230a7c54e49bd93c6250c14d89bcaa1f26ec4fc829f128154362bf84cb0a2125a64b4829d1309542e4b68988aa1314ec5545507a38e54160e38314aa070e5c16354f993262d8414f8aaca8cf1e043c39466a9bb18a445654b58f2e2cca1eec02b28f102ee05d80ad296a0f841ee94c3892e115aa5ac0ad28da532402e86770c2652d497e548b86324fd44e05221890e) (q (ReplayFast.packedGroup 6 0x177c2e384211bc1345643c8805192f225c64b45c78bbe171c2d78595084210546b3803927ce0fac68a8445086237442728b4e9a2b361c3148c0f10f221dc4348805111622e445a8d15275a36f48ef93bf1ba1477e2288baf2476477a9d6c5950b2e1a2c52290fd095e374427080ef275a30029f7cc0f27de372a092c5990b2e2cfc8ec86570249477e45291dea47700ac452923b1802067c68a51dfa46a30028cdc35b0d5e4712544c19b151116d62da848e90ff16642ca887e9b9716546e550fd8b2a165c34584a68b6b106c2da84211a8116d620d85b5082a348a522c5950b2e1a2c26c8a4523be129a522c5950e8213642bb45b58836291469a85b517be1384a8d888f1107201445245b58836291469a868b1a8e2dbc2db85b50b2a164c2cb93f1009e00dc4418b8f21fa009407784af111221d46078d2908ee54548b950fd809e02744bb407f80fe0092441c0370d1616542cb802b11061fec40188850f8a129c25784cd001a03bc8cd8094948b106c6a38b6f0b6e16d42e385af0b26291402790fd17be00dc080802500d601ec5c7802b1106243c40187ff1a521f148ce80870122315424691a0910700dc44183dc80f701eca8ac0e512ed43f6452841b1a8e13b42ca880321fa22846e58d3aaa2701f401250fd883600bc1758d4709da1fec40187ff10d21f148ce8c0f1a5211245c790fd26b2150c37c832919aa00341258091019e019a87ec41b1a8e171c2d586410ce231da67bc5950b2e13743458cf711a5372e3a0857699ef457c2534c9d80f201fc4074c0f8b3216543148426910708bc0324881993a2eea43fc0730851123e247841b1a99123e4408bbb1106303c01c8ded0b32165421084151bce35c4a8a84471b2a18a4213887910e6201443f848f019e4f14117824b19ee17544e1488191024d2487e48819106303c6e588812a25547e0be951b23be15e2a89cded0b32544a6e5c4cd0b2a222c44f951b1b9613dc6ed951d82fa15e2a8dc5950b2e03cc254551988524fbe4348898910737b420d8d4d0842379c2ef88831b2a00fc8b385990b2a18a421388771116546444c803f0b2e133428284ff1bb6372c2bc84a902e24fbaa8cc5990b2a21a421386291bd9327644b8c9caa2f040401248839bda545420d8d4d1bda111c5dd88832a2d43f62108de69107106c6a6803f0b3243f41178c9d07ba03544018883091d545e20a8d70aa275454a89848eaa2b19c464e551381aa327215dc693057554463d383ccaa1f135c9d9550b8c5210b2128c5db04a1542635e86c31b5553f61da86e30f25535624a80c1026a016602c94d4a9f3184430585c4a9eb1b84388405180a208b2a75c2eb05b63b12a6ac5fd0811532e9b78419271d52f6374852c909f213c93753598bb24d6234fc6a30d3e1e4a155c897047e1ffc41282aaa40b48142f894bd00b204d2a11d423055552d634c86970f2552b6123921ea3731ea48dc549d8dbe1b742e2531783de4c5aa4bc6e10e1d518607a91810fc9517e0f782a1262f4c5c06d48cb854e232aa2bc7ab27e951263d1875ca41b125c22c4a5f8d7a31f2522c52300ae102a4aec6e10a5925564aa8a4512ba0a6c52f4f4ba41a09047a54aab8bf21e4a51fd3db0c3125d6455845a92b32aac4ba495592b20a9c14e895492b328fc14f8958a87b4a6c148866329a950ce1468025018a0134148542f8c06293a7b0c231047a3d82149c1fb0525503e00c801f00c52bb628a8aed0a190f060f783c092871e744a154078b7e5272a02c5bb2979500e0318049009e1202906d20d1f914fa62788ebaa7cb102c029880ea78b013c031453b873e476a0d8c2a30c9a121c33a41af836206bc29d41b790aa214441c8841036e0c02996c7810eea19f298acfd31f9d4bfe3c087750d014bb6316805e824b1ea4341411f824a001408f52e38be2186a96cc6291841480e9018e28a3ff0f7c8ff52c586720c844eb4a0596c22da42b98a30935f28144d75097a0de107c84b4ab38c622aca50ec19d14394b06372949691530caca2446518ca222a295dc6e526594aae376942ea50b17f4a0344a587b61292232c59908c91fbe2cc87ee958703cc5615249a5824aea8bec48d22f9489e027940e9e9708cc7a552178bee4f92906c2351e8147fe2fa85c4a3931be437e9010a2d7005c00e8064a2834bfc4f450fd809e019280ac5ed0bbe186a51bca3709d213ac75f4f3188a209ca408c0e704e5090e121881110a9395e72b90db0832438272bc41f082243f2504d4591411394600c801f00c92ec602793b696b7104420f841b21f923c6478922709d613447984b35840a4cf435d4b1f8bea11d49f34a87809a2a1a586c1cf0acd2ade44e8860955f138472b408f82fa048c006808e954f0a541518aa694133fec11a8f46827704e409d8b04940b282414a82a3155d26be5028a5c934726bc4d4829d13452ad629a8a6a956717dc9f446b38b561aca54dc4d509ce4502534c4ed09ca134c79547f3808e1fca520ca4114b60a745344a979dae3b9c26e8ede952b17648094a918b9e4532545c5cf0baa176c8774a878bee08a253ec5230ad529d653a84f509be428a53ad07909c241c2521c68d0d7128de7f084ed1d61287601d84fb2469282e34586b894132cbc14c8a9c940b29cc14e8a42937b4ecc7ee499b94ea14dc5354997a8c226b24c8c4752391) (ReplayFast.packedGroup 6 0x28b45738119024a2d742c4939f16da2492092c59708aa123c8ec8ae70aaa28b42ca8b57024a0e1c58c873123e9049639a859708aa123c8ec8ae702321554516859516ae133409286d30d3247d2092c48f0b2e12142f085dd024a2d645e98d471812346c9cf819f1b8a135c6eb4bd38ce219ac64945558b2e2b9c2cb855516520ec408a8171099a1aac3b681bb036a1da4034892516ba0e4495449258b2e2494493859516ae164c392950929fa1e4c5828703063a2f4a2aac11502e2165c49289270b2a2d5c266876d0b2606ec0da8769077215545ae87252a122b9c034832f16da2f4c38187928aab1aac9548391071e2b4222ac4550aaa16548bdc0c3132612348bd8b608a430f0c9ce86fe88f31dfc290847688ab133449a8479090a10c423d83fd07be15540ee8593091e52d406580c303ae133437087930e5a555c295855312ee115223cc55503ae1e1c23c852ca55315d49548836aaaf17848b380190b89548e2ee9522aa83197c1fe8480aa47550420e95228aab1654aad84850aaa477a53ed4b50d361a5c0ec852a8aab5524247848514fa1a6c3c3947f0cb6197c2aa85c4aa93123c2f0953b8bba2ab253ec7872a7e14ac23a8d888aab1e042428555039e10c453e847c8aab006432b878f0f0e1334242852d0a5611d48b3892d091a23fca9d927f0aaa02b422a553b8b86133424781c524a61b4a2dac5bb0b7e0ff4934453d82ce0092247c53d0b6a16642cb848f167e247c490953b281e555c1f7857f09621ba421bd5472a92171421b8562aaaf1664247953b0b2e2cfc29e92f51676553629f89e6aa9312f4aa6553b8b32123c48f8597167e5524a9d554d8dca5202aa4c53d0b6a1ba42f88aad07de00e42bf92db039e4922a9dc48f27cd52be21b94aea4d336ac23d84810876075c5b7d4bd0b89123e247853d24d212f425883e30b6a12145b7940f22ce10c400c8dab08f5503e20a841b1a452dbe29e843124d2123c29e84b10b6a0fbc242847f24d20ff424785210a7a12c41f185b5155a106c991880f0392030c5b786190c36538c63b4b6f96de164c49a87a90c2e1e4ca079546a9c74c144b453238ef2195ca4f948d04961c4a934c53d08624c8c9348aad281b17c49ba53238b2e1214a7152698a7a10c424785b5090a49a495184f707dd49a629e84310b2e249424785b5090a49a4205801300a6459caa4880ea4d30f8c32f8401101e031c1f7803924d1123e29e84310b2e4c8c29e85b5091e1214aa6940d0ad607444079549169a1abc573540d890a14f495685972646249449384210b6a123c3c0954708f617c4a9d857f169936260e781d71b1215aa991c53d090a54fca0687870f0211d4991852aa81b121429e940d03ae477aa06c4852a7e14f4295877f08ee477e218880e88ef074423b856a8a7b16d42cc85950b2e121429e8b571686477ca9f940d2aae557429580c30eee264c246868116c150362ca84850a7a165c5ab8599168654fc1fe85b50f0e1de432b9555281a1c3aaaec595090a14f42cb8b570b322d0ca9f83fd23be24a449585b5101e555c29586e52a9d555e2ca892b1252165c5ab859916860ff42c981d90a4a475caa8553f8a52149c0eb87870901477e247859516ca37448ef953eaaab1654aa8cb630a8627ca8efc53d0b2a165c5ab86e10a5624a42cc8b431256477caa89555088a143aaaac03f086a4592aa8c5950b2e2d5c2cc8b430a7a1b8429383fd0a56075c2da8485101e1de432b9497281b1c4c125861aa3bf165420d853d0b2e2d5c37089f30a56051c8c38b07155a144401b806100ca4c341258b2d064633526e8c5952aa92ab6210841b1a8114f62da848f0b3216542cb848516ae2d0caa883ff07fa148429e81dd0186031c23b8993091a2d845568dd10162115a6e8c5951252165c5ab83e30b26009426084b5020217145a784e511ca477c22b80b30b212ab62ca89290b2e2d5c1f18039281a459a29ec5990b2a2d0c2429557101e165c5ab95510a420ff449483e3084216d42478593086610d42e284b30d4613045a78dd12aba14f45b187a90c2e1e4ca7e8a6f076e001c583820f155914f62ca859716ae12cc29e8b4eaabb16545b0861b091a55744c94dd19ba211142748d40aabb165449486d4aaaf16542cb8b57125216645a183e30b6a555aaadc53f13e5556629e8b62aaa3165449485991686165c5ab83e30b6a1214aa884812aaf36ac259955593e6554e29f8b4eaaa3165449485991686165c5ab85b5090a075ca5e852d0f0e1b9423d954f88661712a9dc4cd1b7a1374270953aaa9b121495685970b0a2d72a71c47b29c6195c4c7848d16b14a8e23d847d0f024a8a956c5630aca1e04956490f921e471236cc16d0db154fea9f8b62aa9715fc49155498b2e24942cc8b3f0b2a2d5c49387811b5612dca575467a8ce11eaaa3c7290e5a1712aa2c657101d550e2ec84d90e8a0ba450555419ace103c6a0553f8d5a2baaa9ec0c3090137466e884ef09e654ee6a09353180154e62ca859716ad54de2cc859708622cfaa9ac80507b954cea4686190be21202a98c33715d554be06191fcaa5b0064011812c99030054640552b8bde1b942e255298f4a1a02a93c03924f5549601f84ff22cd548e20b8d22aa4300dc93d5515913e15e29d6c03d22cd48ee0e7852aa3bf13b45fd45c783e603b22dac48f0b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c5c683b707664e2c6938d45012f0f74015809710051b2e63a8007046209ac67d8bf319520b5c6a285d5040a1ffc8ce83b707664e2c6938629115a191433887471a5a113c69c468f80420054095454d800e09dc62944c5a2e64f72251d48909d6135487444a183da07bc4a043f98642083c7a0417383be07342cf80ed1315011618e8952808705cc02180451a7a167c2268da5056702b44c542578b3a167c22a4173808a34f4021813d889a03e63c6877b0d0101162ed80330086167c398844301ce12646c18667191e37643148641118220141038251045e32dc61b40439756011469e876f0bb600ac02186ff045e04f4067817301f2186c2ee8dd91bba0f549d9886705d60b6c3e38bfd197e024c01b80ff236103e602180f90dfd05ce0678bab0cce37641ea8ba710ce360c3e389ef272a318a09ec59f02e604f424c41738e6234f209ec6671a7a2eac6ec845b07aa27bc4308c63233a4682022c043045e00e4022813d241a323c0318231009a30da09ec0430dfe177c117861b01f317cc6478231186d01165d5802b00861bfc01c859f27e2358c1eb822f0b36108c4f7843f18c637646d280710baa18ac02291c502e6199c8d088b9117e204c3e282570122025406781531a96018c9eb80410e3e1ec42a686cb056604f425080f9112905ce4f78c631bb218ac2ea8bab00e200ac02186ff087e36942ef859f27e2358c1eb822f0b3a166c30d898b0b7216ec2f285f3019e10f461b80910042011c3df84cb1a321ec43fb84a31b750116038859f10061ffc3e2919d0122468406786671315010e5d587971a7a010c6c18dd907ba1ffc8ce89ef18c618ac2ea843f0c8236943388c8e80871d545d580730f2e34f44ce8d6307ae00ac10388030ffe1f148ce80450d96004402381730f4e010c6ee4173899a13149a4805e808b01cc4ce8d630b3e2ff44fa8dbb0a3202440678d4b1b4a12649d78dd880871b5c01582071002233440187db0ff62214409807307ae2dc42c9859f0d960bac008880b267e048c35c9359008e01140218d1303ca05cc3f881c3108620ec980868f197e499c93a91f31b76318c255836907f22c523d3c803133a358c1eb87a70d96004402392ed186e20be12493788f4f2ff494a89f68f2f2eac01585db040e200c43283e90edf13342748ddd17f213446dd47558baa3762398c59f1b4a36fc207805f27e2358a365c0f301e21b2a37fc05f047e323a36bc68d0d161b2e65f92751b7519a63c6877b0cf916d63628c7c88d31a2c256421582ce04320dfc21504a906de6cd8206835f157c2ac850c82af0c7c15886d70e3a1e5c3568469105e236c47391850dfe1d2c3a484e70b9206bc422926706ca055c303802f040e200c3ed8543023906be356871d0f2e0ac418f846911ce1d2436b88db0dfe18040db81af075220e445493d9037e11ac324866913c227e42a0c7ad0cf906be18f82b1035d11a641a884108d114f61589267023615044224521a50a033402c439987324822247c6e10a4d11e636386bf0b8911de1db86610f2511562f8840488771a6c27e86ca82d705ac29e407f806a01fa092c43b2a920fbc09285992a92248448f8597167e16545a1848f0a0612c41f6843724921ba40e792da8877049455693f1281d0f866888cfd09e22f62092d549090a049421d83e1091e4ac43aa857f0da510ee2ca843b08aa54c44f9447583ee0f2a22ac43b024a165423a847716ca1e9c3d28b2d08aa2d8223bc43b0a42238442d8595036a11e423b8b2c88f304942ca87ad16c212342da4475887614840928595036a11e423a8b608b6b319c4c944798f4a1eb45b284791659148624786ab0ede1da421086fe88f3238442d8477a6622baa23ac5950b2e2d5c21d86f1091e1214333848d0c06264c0618de12a82177430c4455891e1aac3b781b50ed219ac338852088770494a9c83e10ef21654242892b12522d8c3d48b612a9212344c980c32a82553c40743e187c2123c2ca89f308761afca35443b8b2a554a1f0c48f0d3604943bc8775090a10c423d8477101d04962478485024a11541f0869b0d2e10ec23a8d890a5511d62478595169e1afcaaa443b891e0f8434d84550b26121453e84752a7d0f8e0898ae287c35524242845512460f8439881250b26552c21d43e187c60f841ef9466887736ac2da92692a8e171421d880f03ba11e43c949238e621154092848f0b2a164c242892b169e24a427c85032a7e0ff455695491b561714491877f0f161b848bc8a3e924714ac0eb81d9101e18cc3c9473188aa123c2ca85930e6224ac4948923124a0ff423a8a7d2a92553a492c455091e1214492869b2a7d249622a87310b2a24944918929125612146d5848103ae10cc5b74925891e1784a9149238e6216540928b4f091e248c35f955092471cc44928595125224ac6d58922924b123c24285e108a5248e3988595090a45ec407473188aa0494247848508624ab495183e30d3612c41fe89230e624abc396955708a51cc6247865b23fe555ca9d445588aa04942cb8b4d0b2a2d5c247848508624ab427e84528b134c9c01780f123d511562cb8125169a16542bf8b56824b049437884cd091e1b3c2ca859708aa2d5c24784850b0a16542cb8b570e4a133421894470d364ab22aac3a508621b62092c4550b2e27c422a91d90b2a165c5ab848f0aaa) (ReplayFast.packedGroup 6 0x142a940c02b0c521bfc15380f4a4bb18a42ea8c59040d49363d583cca48b141c22d523d8eb61b4a90bc77f0eea1c4a0c2c5eb03093d2e6408f4a985f20ec9c7841326dd2ff66178bfca3cb07d498251a98dc251fa84fc11b0d5e518a67dc65708f5323e23388fb020e04ba1e9c3470dc60c4c0e383d2959b16bc2dd860b0a9928e61c78a0c943f08fc11e909e91df283450f8acc8ea748f422d452189220162186c30d248a243402c852109221a02290ca39061a4914290890d11de013c033947b29aa09cc29091fd0f4a1eb41d2455fa1360b7c867430d94720edc4ce804f061a187c2f893f125c647c49ba92bf019a198c2d885b30bbe46a40a492f311de019ca3d916b249209cc166831323a614ac2af927f191e07cc40783a50ab61d4c91f455f8abe05bc1d191e4951b1c942da84c88a27162c28943dfa57e4edc148430d94720edc4ce83df248a07ec2908059253617f490b915d235e47cc0a480670a56493467d830d03ee2a3492f88fa861b0edc186918315190c3618688faa49b491494d915d029247cc295805900ce013ca3d8065007245ac51c91af242e17f4290925d01da07cc407924d08ba30cc2c885e325824862934c7930ab647fa92ec49300b149260fb83d2a48b28e402792bf276e0a440608066a4830e941394a399472019a8ffc69f099147d69c5845a83470e6c0d150e9a3e60c5251cca3918ce28e4027806528f610242dc8273072e2f4a51cca3921d147ce2fc86ed26e943a64cb90e914724a141ab8c8082d305a4a8050e99472187c9f8890d092a1a043d6899728720a54a2a89ba947328e407390e907621eac8f9826ea1d343a44d751f3a5e647c48748a3901d6013c238899d0f2647ac1e889aea3e317e43709374a3d718d41b88268a3b3013c97b50e9892e28e26a5c5ab094d29262ad8512947326740278a39135e0ec43d581f700ca51ec1e8803927be526c93f93f11a962f0c20493b70e1e2a7c2d785bb0f261d4487486d294731ea4340890d8cae2ec2484ca391491241e4868907053a2422528c32f149f0c745284a39949e0a7451c51b18afe49228bdca4912ae0a6c51c51718d361b4a874c4f908b90c36186943a934328ac4d0811b139d3f4e3ba86a89ec31e8c38b4a0789d63ce24f1c5b12741099e133865d242925464a8829b140d27664ec89e306460c7456a4ec382862a7a6eec6e129bd376635e86c30b8936fe0a68dc89b770e7c8fd4da5872e2d026cdcd9b0ce64ffa6cdd0e10ce243ba487c7ab121d278e4e7831b13c52c6e0ab8b1a951f0c745474b1387222c4a6c4cfd329d1360e0a1852a95fb41bc06a8e3a93b32b044ec832f15f9358e27584e91e79352e2fc86e1081935160fe804f07be00d4a894d3f84ee18ac9d1800904a901160228936992746743214b258b161452553c6e3062d2a7e370852a95333c0c27690f093032a9c54c8299164925964b28297052a26024b2ca99054225924c3c23f04623daa4b5c5c11925236646c896b052e0a544c3496b92d60a8454f4d3daa1a1452640c23f1ec1027e04f8c809a73196405d4d2d84e601f4136484d8eee2132561c4d51585349e0d68fb09a433ffc2748fd89a3303041484d138186195c24a880e99f731f4a8486c323ad334e3d2922e997f1bb4a294cb79f760b6475f4ca98aa22512649c25d11e904fe1c382b1259a4c2c09f4c3389f230ca647c1e101d6019a63ac46d00b1318e2dd85b30c31314e1758328986f17843694c338d3615442644c2f85b60ba41758ec297fb2ff416c82e720552ff677c82d71da522a610c829081b3490406c47d382721f4c45443ff8cae0ffc2404bd98b6217043694bd3802a00d492e4baba3e21b325c6c5d5046209dc3389170943309dc8b74a0d941a287c5128a1896e302cc0d44b6f8eb6116a5b6c50519012d8e97694b4963316749404aad889e09ca54bc5bb0b661872491c39f12452a4e35082ce951b05243769199062e08641ab4a7d8d1603cc6194a7ba2e604c238cc5d90e3127fe41689fe81bb00dca8b40d981b206cc06e4a7589ce139475f4381870249140a992de8d07195c24886828ed71dac1b24a3d8742544251dc059258d25e63d693f492a71eac987492b81824fb43b181e10cc20152492c5af0b761b4a491c0a904e5055e1c38156924302dc32788e324c6036a487c3470dc61c5a3cbc5d50f2d238653a8a96857703dc15d48db8b9e08121fcc29507f1225630b867e90c3183c30a85c490b751040f048438b7e16dc30c483ba9d640d416c8f06906b176c2e790749017174c2e685d722991e9e015820b267602323cbc02b121d1dbe2dc85b10c310a4e0fe82928eab4b1c94292aa8e630ed40a094370daf1b8c189454da43619f2107c6d717e632a463a820f0a9a35141d9878f0efa0ed41db8d3f0cfa19b45498a8d05622a1236bc6d718ea083c2a683b3076e1d54125873114791d561078bf3195231d42a68007076a0edc66982f105a229ea398c20f17e632a463a854d076a0edc51d82b114711b2e23693f0841f31d43658b8d0dae083c1db83b32716349c6a28629000e0f7437f87fb0cda201c4348d3f15721f94690845f27e11b5e63a8231000d083e63a80070f1e1df41da83b10dae0a5c14a8299041e2bf461789788daf0edc1d9938b1a4e35143658b8d0c5231d436b829f0dff175462c83dc8daf)) (q (ReplayFast.packedGroup 6 0x8042c98d3709e201a45fb45938a9e2fe42f084e726a62fda2a7c77b0f0615b43ae85338402153c2998b548a9f166c2b8854f0ade28d22a7c59b0ae228ba299c2011452166c2b98b4e8a3b0fcc573451b8bae48b4a22449d8b3a4502231c6870d161a349078cba840308042b681cd03aa3592100cb7107462f745b8819b021e0804231856f093a2bcc1cf8ba513ee146c675859d16ba14cc2728b6b0e16373228dcb33065e27f2231c20116e215b40e681d50b3602cc1cf83a3034a2bac5968463065e27ca231c59b15d62d943578bdd021e118c2678ceb174a373438589f688c716742cd91528403166c5a78b7104020e8c5aa420196e20df40b8856d0b3a07340ea85930b3e1cd438d8b3b169a02cc900839f034a2c5c5718b23021e2f741d5815b0f36522409f8b0329be083491482010a3a0c14a70846316f227dc16d94d51805118e28c84610a36118c449854e8a3b0eac0ed85930f1233ac1899399055e118c28e930923850806a4e859d0b3e48a41068bdd021e2b8ca748d5f16f2356c2a489f71aaa091c4f7843f14ce316c6928d6f040219eaa74c59d169a167c1f98b3aa9c332ec28c8cb0a9bf076c3c48317055e470c420885125d627a2a6ac70b0d9d52762ce8b4d0b3e2cec0ed8789062a08341f99398a9130cbc4f44b718ada07340ea8b70893b16742cd8b5d16ca12745aa448b89162cea645cbd719151a5634a88aea907373416d8cbaa8ff0bac6e6547da8fa304416d8bcea8fb0bac16c8cce97db14545f6850a9493162c3628a568aaf155c524546f85d65382a35c24d00cd1ee62eb84ef0e821ee4469533ba676050c2945467942215cc5754ec185d63b02a05c725281551963708712a8bf3ec416d8ffe9c33386416d8e2c9e03453c780545d88621162a0fc573283d515675f82db1d55398e2088e62a8a70cbc98b50eb8b0e058c87554478bba1b4a9dac057276951068e581a4815707cc055858d286f4a2c0d250eb83e643aa2fdc20d0bf617cc976543381960092904c75b0d3650c4904541f82aa152ca0f9420a7a74a1423f8058a747013c9ce533b8a4e4b1c37282caa6034cf410252e585be081296fc5c511ca18628e8c4b90049250e0f591d11285376601f810109fe04c2555c5f326751ec62fa8aaa82ef201c9d187b104ea05da482c9051bb12b364828acca5872414961496b920a25aa06ec90501b92186482886088f3241423c407f920a01fa21bc905086d4b5e482952a8a9b24142a6416b920a05aa966c90528654a2e482928aa54f2414a4e5261920a4982949c9052a110afe48282be92fb24144be415f920a057a6d5c9051b550576482815ca46724149e9521b920a4a9a05fc905017d0876482821ca3af24149724ad7920a2b5a8e5c9052525029e48280a6a2eb241490d48f5920a23d28b2c90523ad458e48291ca9f0f24148ba4db5920a458a6d7c90522c91b5648286d4804b241401245c5920a17126d4c58d2401368e1c392cc86032154428883910820c02351c671174d154e3518553099536763a086429aef1ae46acc5ab117534be0178ad98d1a2b62683c39b02550eb61d68456954f07fc0fd8aa691ff16cc47f43c18f360f02672c38f2601249e3278926920f00dc96f48ef877223ba1aec35d120d2d8e0038b6283071c940c14251806609423cec6dd0f390ffe06583fe99731c94a37471980561c62465c1ef1195297e36e8a5e97df04945f74c85824a321262ec1251a5d30c60928da8973704946d14a9b824a30c2512c125197124b60928ce4923b049462e491b824a2e6a48cc1251b5d245e0928d76922b04946ce4911824a36d2485c1251ab10316482827500320312047c029011d23fe2dd947c906f15cca3247d383ca20da3cec5bb290511ae2768a9a86ff0dfc51243ad88ba161c21e43618ba618f21afc0c3101d0d7600c82950532247217fc1251a0d0bf60168c1485270d2c9264019922207ec0fe93ed003102d63bc81c9238d00664888293003248cc24c401992220a4c48f8019121648cc496864d0b3207fc0fd81fd28ea0a3414588ff286e1e1c3bc8781016a07440e492d706f6245c48c83ad05fa246c1e8930506fa240c498891503d61e7423582b11f160d843e942fd875a07fc0fd81fd054e1e840f78fb11f0e3d1c1ae835f05fa0bfc4e9523383f607f447e4019922208bc0fd81fd003248caa1dc0b9262d50de47f89110526122c48f43c187060f02a15c33928bd0a4e066866305254c062b99300a81f07f4136476b83d60542180c76b06014ffe00c801f00c14f661a58066a28b142427f9144a7af17cc1249210a75f29d475c53a18dbe17fa9cec03900c51cbe482872b0e5e53e256cc2db26b115c62b8857516c925561c48ad891b323644aa4d038f42340a9cac9050d7e1b1c10e533b8492186a998c7a90c2e48ba3f9c5eb01e61fca931c85d24c6238a987c6e306294c2e42f918c9d3f3a7c16d8ea8a60f0ccc19f8af091530304454517d854a45f2911c389244546a6a2e8844a1cf13548734eff899e3bfa86ec42121b924ce139826f072e09a2493c7a1053a19d2482d307124e46a4482854312654c1e29c8904a6031c6c3cd874aa5bf141c09852b18bb650aa957c6e306214ab614f8ab8895f165c2ca84aea4f300ac0399278a54717543149307041528e62ed8dde91df28e447752958b1a) (q (ReplayFast.packedGroup 6 0x455c212c8931a4a109465848938b3a10446138cad1a6e0bc41688519157918b61008789027a4c642b681cd03aa166c31646698bb60b84334463d84021e2409e877b0e264c640e691c70ada07542cd85090c5b069424ecdc9029a2f942cd8dc911260cbc132c31d15f508ae09e8cdd027a2e1c0ea81cd04021e243bd8713263215b42cd859f0822105466b8ce70a12126467981a517aa033c2ea8dc91126044ca0c41df81f2077c3c682910ef6073409e91c704021e242cf861f0e264c64115849901ce26bc09e878903b60c5410084cd18de305c11982650a12455c63c8c6b084b176c168866884cb04f4637856d039a07542cd81a51b7e2f22115c77b039a04f48e381df248e167c24e40f9849203e2114c61725f903e62f981fb084a04f4100877b0f12186c90f871308f203e424b8aff027a08042b6878d03be076c2ce87890b36004c00b83ed045608a457683130ec609945a040f98be6109407c861a884b17745a5413d948616742cf813d245218b46b985d9041a109402f8b530de20804266859b1ade1d0431e88bd119a1ac438d868b19622f5c6af463d948616742cf813d245218b46b98d6f0e820834212805f0be6091c5a5861b0cce176431e88e90c5235525afc037025517362e68d1f05ae333a521c13d19de290a5a5c2010ada16cc5a54b53827a091c31682010ada487c54b8b4b8bbe2fb2521c13d040215b420c805f148604f4100856d0b3a0faca56870b0a1e126c15989cd14e314e457348938b36519c4494a438a2a177438594ac93eb17cc30d462d841a1e443c1877b0bf64bb42ee870b25dd04f6316805f027a27be38589658b3a4bf2316c13d0c5a08d44688ccb084210646e989651b5a10fc8fc8d5a92cb26746ad844d133a35bc5ca862911b30f748c9822691a3107c3dcc4190b3a167c5e18d248d7300ac9ac45cd85b60ba465342b38b361674a3e8bd728fe2fda09ec2b30b3a167c35c813d08aa35ca09ec6b9027a1dec3c1856d0eba0acc10084cd0bb21ee446c825717ca35bc4fa87411abe1a2c2e686b1119e23444348885233a23a46aa854912c3542c006846891d327bc3db8c5a91b316742cf84551a491ee635c82b30b3a167c3dc874108aa35ba3dcc5d904021334a228863119a0f9435c82b30ada1c6c285859d0b3e49d422a8cb08e37176416d8a428d7304f446c88e912c20f5c100856d0a162fb424d92750d0e1ae42f58c41184e306c01982db0f711ae62ec8201099a1c6ca228d49195a0b6c35c88cf0fee18a43158d2b13de315a38dc5d910be218c3fb88cd0d720b6c38d86290c5629c44f78c4c92c304f446c83d7040213342b68c471bde353c2f58961288a217c5f6868712c923a609e88d907ae0804266856d17da1a1c47489610e82311c6a785eb288a217c4b2c7f70c5218ac61548e9827a23642088d4891b3236460589f51b8e14646858d8f087e10546d848d98ef61e0c2b6875d11b230444fa8dcd0a32342c2a48d97082a10fc6db48d98e82224e2ce8b5d0b3e0fcc5a445cd8b3a14dc5ae413d827a17542ec8dee827b043c159813d0b9a49d4a3e9275199e03c40178201099a4ecc1058d4f1006095c3ed8d73024605f45de844d082a36da2e6c10f0b9904f608782010ada04f424d850e827b0bac017813d186a310493a8c1b0d1a2364474413d821e08042b6851505d60acc10084cd112608bc1188c990e82259447486bb0b561a3437892510c3e04f45d29275170529c62ce859b196a2f5c6be496585d600bc46cc8d7100a082a449c20105d600bc266820910021ffc466919d11261d0438d80f10d1a4cfc45acca50d6d224e10084cd0d7216ac34686450e3716742cd8cc717ae371a33dc2e9040a20043ff88cd233a1ae42d588b48cd3511493292b08b9b08042b6850e8567017c2e78c3b0b9a1c6c15986690472224c33d8b909127017c10084cd288a219c4028897179519a602f8201099a31e45bf8235288a27dc43382eb100a4ac2159c6691876173438d805f0566167c05684988567167c1598d308e37017c2b687830ef619a438d844d0eba23644b28db10cda224a4b2c59f056523666438c990cd6224e3a08b688e37017c2e78201099a16742cd871b16fe08d44fb817d05d629c407880f3191631aa38dc66900be173c11c867b0ada1e0c3bd859d0b3e1d745db866d0e8226745af8b4b07e62e5233dc05f040213344fb802b02fa225c175880314e21f148dd45cd80be173c2cf8c9f047e17346a786690cf62ef44fb817d2832033c06a84991b6d19ee2cf844d056636da2e6c23f040213346ef4593900a0d3a2a7c5cd00620fa224ec8d91316321a100c49d0b260804571889300d235440898a28856b0ad4958449d893a164c3bd81cd16ca471c59189650cf61c6c2ce859f0c1e2b8c2028893065e335c299c41119b9127624e93650a9d12762c9854f0a661af424e859316a52d962a7870b16e125965b5822f0a9e17745ee80f9092e2d9410681df0f1a0a442c9877b039a471c591896518de0cb45714bdd96d6083411785930a9e1e340ef877b039a187c3858ae3238e0a445918981065a31ba5b5c22f0a9e17745b58bdd1556307c11e8c1697bb08bc5bcc0f9092e019a5b2c70b16c92dc62ce8cae96d7153c38585dd16cb1b442a7870b152d224e2c989e88e374d442a7467b94ce164e267854f17f2) (ReplayFast.packedGroup 6 0x10c0c68684827b010c9da840881f30034002809080bf1d043598644808705cc20d81730822010c02f841f02e5010e0b9859f27e2356c021851d172a35bc09e83d4808705cc1f280f9008610342688532827b04f443388052389077e026824924ad05ce15981df0f1a1dec34080f900860acc212845103be05ca212c2b301f2010c22281df0b3636dc6d88d790ba218a421284631b3d10962cd82b303be36dc34580f9008611445ce899d1ab6146426985a100be4d242828bf101e600a421284aa8b430acc0ef899d0832356a231c1df133a356c1eb813d01f2010c6d9927509ee2fc4231934900be16844b18ac68c5b46cc8d146219872330a2ced1c5005630e2159c59d0b3e2f0c1598d248b9b16ec2d9861a8b37167497e859b0e1617322cdc59b01f2010c8ea8d37027a1dec2ce87890b3e312c578871727e2349428c8ae68b9b166c468805e8b3703e412b80428a6747546af451d81f2113c021442581e61a2c266813d111e22143ee88cf116a0482206c0f9008631442068d4f182213446d98dcc881b314407c804309d2134c5f08db31a6d0ace09e859d0b3e147456e422ba2d60b320efc0f90896010a0edc50525f107360cf8b5e827b103411581db027a07341598c1109a6077c288853283bf167c6a893f117ca03e4021844b082a2fc20e6c1df039a03e4021859d0b3e067c01b92f925f614146568411178632c2206c1db03be073407c80430b3e10340cf803725f24bec2828cad29c24fc46a1440d845604f42cf82b31aa214649f88be48457076c09e859f021e51fc20693f1045614442cd85190849166e09e81db28fe1354299c59d169908ae2cf93f101f2010c225822b082a04f4212c2eb1ae508ae09e822a881b1dec09e87890e1e2592115c2eb1b6d04f609e805f045603e402187b904af140c9a8422b9a8604f60ef80f900861d6c2e6813c83bf073407c804303be08ac12b82e71aa227dc283890701fe01a40ce8b8284af08ac02f8257083e33fa12bc0f9008626742258d01082e3422115c13d13de077e0e681df199e347c1738c1101fe4f740ef8d1f04560b9c12b8c1084570b9c0e68ccf182203e402189f7084a2ef20efc2e903be073465382eb17b603fc07c80430b3e00dc9f88d01026214142088cfe83bf073465382eb17b603fc07c804313ee2e2c0ce949283b703e4021849b23aa36cc15941d58e160d5a09ec13d03aa33e40ed82e919a1076e0ed826f027a077c0e68ca303aa33e41758bd501fe03e4206804283bf04f467981db18de03e402181d519f20bac5ea819f0b361644266850504de335c22784490066339c3518ce283b704f40ea8cf905d62f540e68ca306d22cf42dd878903b64b2418a80ff03be1e3401b804d0492486c92c41df827a075467c805f0b9616842cd859d039a328c5eb8ceb0d160f6c07c804305d627dc1158b8719ae13742248cf3288a077c671440d8b164d82115c0f9008627dc2288b8683bf4a8442f41d5827a073465180f90086076c2ce87890b3e1a740ea805f25da083418a915705960074115875b03be16bc2f0840d19ae104c66e41df8ef61e2438b8ade83ab04f407c80430b3e07542818cd727e214ca0eac13d039a328c0ea85dd0d3a03e402186d30eb608aa0eac5dd027a0734651869d03fe03e402187910f06076c3bd81d50f12378c8ab8b410a0e0c541bc86210da617ec1308904839b0b5c16c82af027a03e402181cd03be2f546a8947d0eb6173638585dd0d9a092c54b449d80264ada0efc0f90086378c6d982af05b6520c97c80f90086378c2828d4f0bb61334a22885f10ce327c44288051852094460141cd8b9a2f6c09e8cd101f2010c2ce8507039a1c2c65741cd97b603e4021850713ee304c5c5413d81f2010c0ef91d50632076c2ce87890b3e073424e82df027a378c68683150a3248a4680449d81f2010c0ef91d5039a18b411982e10b3a167c24e922917ee14645f241cd8c5a0cb419983190ef616740e691c713bd18b631e81df8c5a03e402181df06321dec3c482e318061c4c5b885050822353a31ec2e10b3a167c18c878903b61fd418a922906261a7407c804323aa0b7c4498a430c7a141c5fb88e917c9290e07c804323aa16743ad8d011a1a23a628c8a6a91270c643c481db0fea0c540ef824925d91fd60ef92ed027a4f5c24ec2e11781077e18c80f90086076c3c4820d062a1274115862d0eb60b841688d51179e177434e86d30596140c00e8be103be10445f2463d8ef61e2436794470e2d18b617082e31821127618c878903b6083418a813d0ef61c4c18c878903b6083418a83190ef607346e1425781f2010c2828d4f0822095c6b944258076067497d413d863203e402191571bc64e1a07cc0f9027a1dec2ce87890e2e4bf215dc869110a1fd2115c22b17aa0b7c5ed422b85c20b9c668420185e20aea0efc59d0b3e17c420640f98b3a4bf407c861716f103e60ef80f904ae2594117877b027a08043c48713263208ac2128cdd0822105466b844d19cd10963bd81cd027a471c0598035027a1e240ed8315040218b424e8509084912762cd849c884b04f43c481db062a08042b6850d22ae1092316c2010b364e0459b8023003a0184055849c884b04f43c481db062a08042668424845708043c4813d0ef61c4c11781cd238e076c18a84cd0b3a08ac31e862d273e)))) (q (q (ReplayFast.packedGroup 6 0x8bca4d8f0b0492092c2668f210a5214644ec85030e9b111479486f90e992766a4d850f25fa4c3435f930f13962dfc16f82c91dde0da413749cb95a2272c1918abc8fe736bc294427d815a4d2413e84fd17c2092412593f1293614a4234d2fd0c2e4c3498789d9127a2f24197922084fb033c1008be1045e4d243f9827d0bb20b8c0568459040a1fec3ff919d110a11a45638e09283a3a9a563c671234236747524469899a07f404389c70daa151c07784b908d23cac79786711b39258601580f484fb2f841248e9d27e23c4c2f580470fe6033c100822f26923cf43388b8d1d5209f40fe827512c2021c4e3938b0daa12e498d496197c2080479e82491d3a2e3475481fd181a1fcc02d93490072116406f80e516f11fce5f0822f269213349f884f708a21114a4d852925fa1bc43a684151e251d362ec82e317aa0814345935684032f84124824b27e24d2401c8ac700b61d341178bf90fe6258410084151e8908065f28bf109fe08bc26684151fca3fb42ec82e30d161adc46788d7104e201410082091f5a00ac0ff80ff1c3e02740124be597ca1be45f84be5882a3fb24b0c22f17ca2fe23f9c50917c91d365f08ac700b6033c124824b045e4fc49a48039089a112c21f80e301d6125c3a685091be63af404b8eb48e9b1fcc3a68ebf1be63af475a82e3170d1d3611784cd0bbe13fc609860f242e158c60d93350a665324012806b0e9a40147f58ff3201614642a48b568e9b25848068ff5200e38b42a486290e9a0f724b0c2e30b3a388470f8e0d1c4e17ac4b04c1b8dc25202609c61925fa17bc2934ac7a6924fc45f0822f04962b1c5fc843f0896113412484990cce185c60d85091825306e6f98ebd18223ad2609c7f31826305e17193388fe7133475684ff0fe5304e7fa8e2d2026304631486fe98170184601d2fd009614a25fcc4cd1f863f8c75b850909fe3ffc7fb86f90bb20b8c28c868b0d6e233c46b8885100a12ac5fbc00504111fce7df8f411f9617ac3f942b388f20aca3f9cfcd0fe63f1a563cbe11316185c24293ff27e2177c01c9195158e2fb43bb8c2c958f262c9ff8617158e4bf25f8c4151f7d2f865f0806697db194c3404be1a5ee007c9a48b8b27e2012c5b88049009a29ac00d85df015a31945f089af04de09cc97e87a90d0245d4a6d86bf06d2528c91993cd09ee48325f0cb8b25ee007c9a4815d27e22f8424e8be5882a3aca5f0d2f7009a012c00f801b17164fc401c806717c23adc7858e9704622f944ae88c497cb177c30e85ef18592f8697b801f26922e2c0ae849c96bb3f0c1188f5c94d704d480a8290918b23145354aa9a26213fc79441b197c24fc497b804b16e206c403348c587e6298a0d8d2f7009a2e2c9f881b10a72279c4d683f31eda3f8a0d8d2f725fa01340248b8b0c0227c45358a2d16ba2cfc5f28b290f360ce4a108857118a06c45ac813515520a547e1870b1ffe127457382eb1d6d2f960248c6497c34bdc00f8b8b269205740334bdda7164c6c4e34bd597aa3cba5edc2eb1ddd2f567908e030f2e3c5a5e7c6a105950ca6794909b1cfa44f489880f305c20ca25e5c487144d2f2656e848715dd2f064fc853916b12ef629c8b5c976f18cc21e4ba5a07a3b2c824904d005e4eea5cec7470c852e567bd8f630e8e3dda5c8ca490c79090e12183c28f8701cc0be8029012a1f0c08f4b8b9716019a397c3b30e5e14723f9cfc10b5a3f121ebc3d70fe51f56079817d00520aec3ea812287f327844eb89ad07f226ea15cc2f105712c1629c8aa9160a29ac1fc8b2897174bdc00f8039009a007424b90152586177c30d85b9089a03ac00d881104de09a41d9836f0ef52e1e039859c92c31d042d6862924a238923fcc8fb24962f5a2d6c5d10c520f642a4868b0ff216b443a888b12c11fce34585d100e600a431487f2970714743ae83b307492dfe5bf82e105a23b2a5bfcedd05b2406a5bcc0ed08a20274287810900492dae5b5875c966f02b4a4d40638bbe2de401c8b37087e124c24180cb00c52de632b949e96e352f44ae8a9296d7162c9a445258a4a4a425b2d06f029a3bf25a9c49522f12d2e0a0810c966f54f4a01495b94e6121c4ad953d14c52bfe31b81fd0eee1e1c2f792a727812b1e96b9472956b486422b4a97896252ba549c5df0c3929ee14381e085ab0da447d420185aa0802521d3110282132a099c133031a078251fc52d12ba49da4fbc50726c127be29581430261277e01b859a93b736bc09493ce9387020c0f0499d83d20cbc3f342e58bb20b64017934f05ca235c40289c292cb125c8f74963a01e3f7c2098bb11fd524ae7148e1d08262ec470f49078baa0812021c04327691ec602187b091e7010ca2048e980864b7a472c04324d1234602191fe90b7010c42d48b5808629ea449c04315251fd6021892a88ef010c23b407b808601ea262c04309891cc602187308fbb010c94747b9808628fa34fc0430d3d1e4e02194b480a3010c0284791808653f2099c04302651e3602193da8d43010c350478980864ba2084c04302111e0e02191ca8ef7010c4ed46b380862392351c04311e51a1602191d28c7b010c8b245a1808645fa2cfc0431f0d166e02186848a67010c8b9451d80861e4a0f0c04303c1118e02185dd0d0228fa0aec1f302b91096021869f27e510364d68ab514cd0ace953871282e7) (q (ReplayFast.packedGroup 6 0x4d242ec8bf900de034c2828175882a4202069cdf708a23b82037c00517c2092c9f8934900de034427f841520fd034620a8ed880df2f84100800504964d2426693f10a9210542ec90850ce21d048d1805f8aee228445f400584022f841179349099a4fc40f885050a1213fc02f800500de17641718ad101a2034c345854902ea1be43a688cf11ae22144028bf7095905d62a48423090a118456d85630eea1e043408bc881a7105488240d1882a4422037d3f100de1054885406f845e01bc20a910680df152403786710baa468c45c88c110d22014a858003040d01be20a910c800b017c9a481f10a1214141008be1049208bc26693f101a20014886913d228a452c22685190a9201bc745400589fe14242828629000a441c8859101089a2364733400589fe142428284cd02ea0b7c0698003000a00ac0bc82090a92542c43b888b0a3212a2104c4ff0a123a0c2268aa881a718a42ea82070ff6200c3ff886904121f148ce80730dfe03d4322950b012a19bc069883682eb241c3fd8209005605d2104c4cd02f209e42268209155109e674182098a32152460b4179a26e113474341758baa18a448387ff233a191440187c50ff621a440388ad00e62e1ca858095053e15cc55c8f8281a3017c9a481f109fe14141008be1049208bc26693f10bb20b8c0bc8465005601cc068820910061f1404880cf02ea18a46b486fe82eb01cc01582e30bb2082440187c5012a1fec434887f10022334403808b07b209e40ba87ef1f02370437c80471572061435c8ad90d7649e413d82f905ee1a2439e87bb115d1fbe17185d90412200446687ee88cb0b8c2ec820505c617643fd8801110a23343f88465089a1fbc897446584f23a042a484648fe31ffc8ce8801119a1fec2ec83d90c5219143a087f1089a385473f85eb252d1fc617185d922561fbe37c8c7282f30b8c2ec81790fde113487f86f90e9a4cf448347ef8bb239945638e6082f30b8c2ec802b0fde0822068c2e30bb200ac03982090ff6200c400880710d21f14466887f12c2025406880d302f244ac6cc8f7502ea1be455c81850d721aec13d82f905ee1a2439e89d282f30b8c0bc406f805630d202fd34903e213fc2828be1045e13349f8806f00be105417185d9040a1fbe40088cd0df21d3635b86bb0d16440c3a0910480bf01bc17185d9269207c427f850517c208bc266805f087e081440088cd0df21adc35d868b22561d04897405f85c64d2426686f90bb2017c3a6844d221e44543459357120d1d362ec8e6d1ce239ac3a08907267a282a02fc5d9005608249ac88010ffe1a2c466919d2232017c88e44658d161464253427985c644fc74281798d161be435c406fa69207c427f85090a0a08045f08249045e13349f8817900de448c21f8415226d05e68838f7121ee111c21f8e672202443406a83dd171a19c43fd880302f23e6a037d34903e213fc284806f223e10fc20a8aa882f31d3437f406fa69207c427f85090a0a08045f08249045e146420a84650baa1fbc7b98d91222e011c2f5844d1ce600ac1ee81b70ff6200413d82790f66201c03783fb030a0bdc0bc47ef888e10fc73e8f7d0056011c2f581b704ea09dc5ee8fa688cb44a421f913c81f312ac07c8d9c84fb17ac2d641f184022f84124822f26924fc413e8485089a112c21f81f081f30a7c07c41f1899a11947848e951e323c746ff80470bd617541ee802b0ff620043ff81b7100e23348ce827b04f2085c17b81f11e3e0b8c3a08d7683e31ecc5f384fd1e2e146403783fb02f31fbc0a780d302f20eec0f84465899a119439b8e0b1bfa381470484fd0baa380c28c8c1e8e6f133439b85d513b23cd478884fd1e5e1464613473780e600ac10387fb10061ffc40388690f8a46744b080950e6e18a48d1950b0c8a0a7c2b98c468e6f221443484cd1e7a3cd478884fd1e5e14642a48c2a88cb0f642ec82e3040a1fec40188010ffe201c43488850f8a23348ce8c41005601cc43f8961012a03440698c4b1e6a3c4474d8c0502ea011c0c2927905ee0bc43f887bb0a921a2c50584a708521cf439b8464989718a48d188bb053e311e7868ab91d31310670293bf1c112f565fc85a317a91d3644287c5010e03e43a64c3b8ce2304e1ee8c0ba36636724ecc5d50bb23cf23a6c5ab0c4612b42a3843c84fb08045f08249045e4d2426689d904fa302c74b8f21008e17ac28c874d182530d661382070ff621a44428c2b9a96089a613c5490b4616941138829094d304e7918f211e4e175460984471e2a307e2a48c170ff6081c00180052a1620a42544c1790d22214a85800d0951304e79385d508b2380401581b704ea09dc5ee8ea28e9b4d24266850308a21d32605c41504f92fe606a8be5805623744b04bd581aa01cc9e4896084fb276413e8be100724fc47858b79957a302a4ecc27d17c24fc45bb89d91e163c4c55e8c1695a319c4a6e49d9a69213dc5bb849b17c208bc4ec8447082a2aa47918f271e2a17641718ac78e824dec10249d9a69213dc5bb849b17c208bc20a89d8957b185c4c549d9899a2aa47918e010bb20b8c37c802b040e1ae43ff85ab233a22ec793427d97c209241179349099a4fc4067827d1e163a5c0568e010056276424d8b7709ee2aa479185d90df25074a0c820715b23a8c0c087fb1d963bbc4038369030a0bbc62149d9a692) (ReplayFast.packedGroup 6 0x47a194c02f0baa082c3ff919d06523e8c9de8f9c865317549d8874122223ddc3488ff8842b3dec7fe913d222a1a447d241b18c32229c4e04111803a25da008c06f063220bc2ef803904de09cca648011087e11144e38aff010e4984088836925a504461378011138e1114a64882f000a043c9a485df0072044427e8209263617b49c582912586075c10a4111802210fc2ef826f15fe271c9a4806f063200e4043882f299249849c68637088a09cc002810f0a1e12dc2ae84b90ab6486401285ed0f1a1dec96183c927160e740d8886113810046139826f00de20bc0029349099a4fc401c832908b22e2c117857716ee0b541708011029a0d0c74381111c650d0e017820310061f6c66280f11c7238dc9de8e2e802300441a1817d08c2200c993446180521f6c3e2934c8687448c81f81118df20b92008c02907b201cc2308203100620043ed87c5107e25849a680cf002203c408890591f6a415c37c92810685004632280108aef4d2419485768c8b0104030457785c24d24087850f0d561334017820310061f6c676802f04061ffc8ce87fb100e19142bb8e811cfe397c7098b9f17460f649be85d50c5217ac55c81850e7e1ce432087f70c9e0bc417c86948c8b00bc10187ff233a200c3e287db0ff6201c9a6817d22323dfc8009103227e03d455c85d50c524f1a230c14d0f850ca6266850309ee112c1708461065200a4337864486530c64087814d065119be0a691ec8c8b44bc87c8f752262443c7fb85d10c522e1c02385eb046e1bfc14f81b68afb05bc0f045779cd639c407985d5029a4cfa230c14d08c114de676910e895b07540258060894b25b429b896688cb17640db44619cfa47b473a43d7a6da080a1cad49b00c10a86416944d13fd075698783150bde1862037c06f04962e2c97b8049054231949a4801f02ba02b44178a6b0096006c1eb824b03aa0d341ab826f0dc61c348f58b6b07290f5e94482a0872b092c1a683a527f609ba150d3cb00dd047e08f87d70fb2212c4008395172a00bc1188202852f1d1c3a2913c84fb1d044bf427b821e34bc5d24279852e0a8453f420184de0dbc139417985d632da069c8a706ad01be037822f17164fc4417808f082a2d72068d3490bbe2a4c30d87a917da0aca047cf5904623efa037c0d300de111422380d10d5600140879349299209bc04389c7011e1b5425c850e811f4d2400280d100de111c222826f138e1aac087808f0aba143a047d34901a601bc21f84cd000a0344223844504de271c2a3808f0bbe18dca6491610b8a18344c54175a13a05f472140d3a692133400280d100de111c21f844525ee006c06985b9087a151c04793f100962dc42f68067019e256c305899a811f4254720909903e205f43a08803114215f2037c17501a220bc00293f100de4d24266808f05d600bc0bc8fc7277a3f2a0bcc1f10ffe467440187c5005e05e484c90a7089a3924039919682f31764314864502f21d0484a844d1c89023e0f887ff233a200c3e287db0ff6201c175907b1eb642348448fc11572113471f908f011e0a7c6ce41f18bb200bc5e8417581a220bc002934927e213dc228844b02ea105483d8e3d210a0bac3cb41759eba4224720907d21320f5c84940d1905e00149a485df01a2111c21f844502ea13f40f8820104de08260fe89c70c6e486498d847922c24e2c30c81d1026908069a484fd27e217bc293860f25f907c69a484fd088a111c41792f70036012453580d30b7210f498d88aa82eb426c8548fcd1c9642bc06a80f982fa1754a0c40d3a5ee007c00d8445087e111c9a485df1526186c3d48681279a45d48b093df00cd03460029349099a4fc403780d101f213f4069907d21124254849802f0a92146407984a9111e2014a3c909881a711340ba8fc120f63d6c069908b1c7e423c01780470bd605f428c80f30baa0f740db94190ff60a7c44286ff0b5612aa0bac02f03e2392471e8e431c8a175428c854902ea081a0f8c073005e07c485090a701e605f415d948483e301cc01785d50c520f743fd880310d21f14a85809502fa42047af909d008e17ac25240f9a1364244854802f089a392c857807307ba05f49b640d18a06112c84d406fa7e22fc49f8806f082a41ea037c00527e21054842802f0ce24972002d34927e22f84117824b04920804002806f03e203e40688509082a421a0f8c44d089610fc0f88edb0e6e37da0f8c4cd0a1213fc84390af1c96428c84890a90a320f742a48175982e1fea07ccedd0a12426a037c00504022f84124824b045e4d2426693f100de05d407c81f11dba3d7483e850509fe17ac84a90930b5a42620f8c44d089607c46fb81791dc907c62ec84cd09fe07c48508e49214e421434585490a3200ac2539383040d07c60bc8e111c7a390c13e8e4482f318a401583dd0dfe1fec40187ff100e1f148ce80f511760a7c8408ab91ebd03e6266817901a6422483d8f5b1db611342ec80470bd613fc71f908f211600ac1ee85190d1606dc3fd88030ffe22143e2919d01f105d611784cd088e10fc7208edd1eba41f484c802b07ba13fc02385eb0bb206dc3fd909304ee221428c868b1f2a129c2a389c681a7425421f908c80df00141008be1049608bc9f8934900de034c0ba81798a0a111476d40d3882a41ec2238e3d18764212037c00504022f84125822f27e2))) (q (ReplayFast.packedGroup 6 0x2b3433e8653120a4fda626d4db04dd312e0418268988f02b4a6445538aa6145261dc353092e30ea620c48904dd30ee7288c3522d64bcc33f80050e1618443828c3b0f0245d4056863f12ca4f342a8834d0d52540c1394c3b8f521a0261ac7a916a530ae10c9224984f125ca4d81df04f60c5260fc0eb01c60782374c6e90a3930163d48acc97f3043c0bc4bf78d3604325f8d38f082220ea1b6c2311ead0b261b682c896d72f9c5fb4b5d96ba08f45f840a5846a3a3204cc099014a009256dc79326c927964f2824104663d9252ec77f15b504b601b916b0259296e20d841520d517ee00385fa8f374f449429311080918ce1ec92a28aaf1474472869f0aae18ca3a4c79b0e9249ac9754a53a92e13f454f49e59eaa08d4833456582d615923eac4db0fa902260e780891b6906860d08074938b0ed46da802503c2041c18b49ad935a29741918a548c8b296c1918a5286771dec32243359cae2d6c20a90dc865b4c1c19d832d066a279219dc33b15e10cfe0a18b6a86770cfc19d89c4950f1964543472fa54e1cba5fbcfe308223f625f8cf4704663f0a5f3c41b082a3f5a5f0c533021214425eed2f318590216042816b08791bbe6d78db50ddd2f465e880048c6718cc3994bdb807e459c282845897a346240314a3ba7ee19f24d8ca3b197d26a64d289a9066226c22a9c5530a211bbe2f786ee82971b840a54bc18c2e51b25d2c15713ad2e7e2108fdc952b175454a4b3781ca2cda5cac2e105c63ca25c5c1eb129d2de63738312957b021c22d4a8f957a2bba1a1d19926fd0c7e1a1831f066e2a3a18fc31f137d18e631c85c496e30c34a6c4b6b896a14a25b3c77b28f52cde06f85330da91ee62ee87510f712cae3c9869f0a212c6e9fc8d189633037403a8108961317c4a5e4aff8f1607642964adb8c724b5a4dac78b03b220f218fc31f13692b1ea2189f8957b27e40898a3095531e9433e452580361492515d199253527ae21a880e934328ac4d089ea95272d9c58d8b0881d307cc0d240e181d203840f0473d80361cf2535ca490b691fbe3f78ee4942b4a9c3874287850e0c5a4ffc1ad26750996569826513c11cf6009873c8dd32c6437485c492ff27341958abe92db40cc16c8f0492cf259c72984191cb1259e20f8e6291b32c8c467c9e10a6a2ca2457c7a3281522ae2a889c6914f271c2c2845c911f137c27a8e829097042490348379bf6382c26e8e02905f162c22d482da57a271a375c7b108111b9e37586e70b8915a60b585688cbb09d400c86610cba1fde23c93f68fe318cc28e47ef85b240823ebc7030e1214723e1cd19256a0a423ddd36f083e20ea292c0210295015e02b85248f2f2ddc086473f8e7e1bf437c90d88e9b1d3485a841921611d36208841f21791d161e583cd039249f239fd0690dea419a2ffc5ff22c50146106800703c236d4028473d803a4b3239cc4bf0b211cde34d921887bf013c02c83de8d2b4afc24c4687800a1a1c95f4691845e019a344c2e1267d1a1e1248005061a018a337c447101d19160a581e08aef41a41758ed4858b0b142e2455d97b6433a29bd2a70c7912e60fb80ec896f17ec116449f809e25da234c0ff0049118e024944e8793178427e9170872b173c2ea8e888727106470f414188ce0b240a081d486872bc4a5589b2864b0c945784329893e4c9a13ec46110050856170820996562bc208fc16b0acd04460e581dd01d90346a2b89790c3d01be05184590023021c1374005802212140378319105e4fc42ef8039000a4ffc0339195157a09f44c5860d03621e1c6164005841204440088485269200e405694c908b2001402d826f138e021c8e84005815a53240088485007208a40378319105e00149f892f701a24bcc5b880490bde498463288df0c16047a104c11126920014087850f002201bc41793f1007208540248209015a2de4033420982220044242882f2692177c22c826f0412271c2f6931b05224e2a10ac48504524fc428782150632019423480608453012c59b8060842b14a429381d90eee1dfc3c3870108c50446008848527e24d2401c84f708a204442948147072904460889349000a01bc00884f708a208a424293f11316526c294811f829a48845e0411188a253249a48503002212140378319105e4fc401c92f701a2006c2f685ef24c2044430f898b0e261eac067893d258a256a088c06f063200e497b801b105e1144a648011090a03442f792610bda182c45388de802301bc18c882f000a4d2426693f10bbe00e40088451089a111c05180b3015a09f408f84fd02220ca4135802f063245541a18ced0fb2200410a4343a25644bc88793bb218d0ca601782e1042a1fec4018807110a1f6c29b8329047a0d0c87c8f7529a63e821a1c7db05c200bc67643299ff23fdc1088fb0842b0b840179327041608f40bfc5d51ff904469a48451089a111c05980390bbe0c6405180ad04fa047c34e80ad02220b2a08fc10f099a0b84287811f226a44447bb90fb226e3fe40a683d9046e17ac01785d50df24cfc95182e501de1a1c1659048823f047c1358215035a05fa13ed3ff1b6a0c54256827b8eee1e1c340417f85c200bc1948fff1efa3e9c827823d04ee03c41788392823f0b843b0817f227a433408f86f904f60d6447d417f82fe430c13e90ce82ff05fc3a38a14823f3ff4866814d02fe) (q (ReplayFast.packedGroup 6 0xb0416189d09a9f4de422b4b1ba7ae0d3458d4cc3806e330c97d4b9f9a9e2e7c7ec4d4f8836107c7fd4d4ba7e22daa6a4c10116bd350e361863c9a6f07dc686c77b00c9282669b8d0d141134de9bc8a0998822824698c30d1a5f187c19a4d2b932e53641a98c80993f0c3419a4a09941234349bc8a099882187c6958997193e106c5044d2ba7a60cd2692d2710fd9122623e847b257a07240eb8488985b1eac3718c2c9a3f184418b4d138aa20b32686d1d900c6311c4cb83531e95029611a80a51e9d1dae3f0876a9a173adc1758ffe9a1318d431887d69a0315442334cff8f220d3267cc33313d133ce75d82eb2021275e4eb8bf997f25152667cccf20ea10448414ccf8832107c8354aff8066333a2b0caff0dd1156628e8c1f23ce15842ac4cb7a7720b3a643c25d190d15662ac845a825b3ef470d802d1f96174c03380cf22d625e4266820b170e200c7e087c5012605c40968ead196e13d40be8fcd18663f1a543c5b90b622a1a675cfc31f92105c7df4a418b7216c430d48cf919e2902673d4771a79314e03380cf1c363ef40168c5308223efa629ce1b1f964fc4365845f28c23f023aac04f07be1d5420340d181a2019a2cecfdf1c3a3f84758859d029a00346294ce391b24b1420648cf899a233c20682a319bb27e429a8b5899af147468c91ea99a316cca4f4a4196a22c8c151840c930326045204ccf805600bc6fd437584d20ecc28e8375183d32b665682351d7640446978fb693af4ecc4eb4ccb809e11c2663c77f0eea1c3a455c0bf09710c9e3c387810d5236aa190c457115611720bcc17906422be419389e887f314fc1fc4621937a4ecc70e8f8500e21882661c1f30f0532ee2e7941897972f2c5184cb79f7a3ab426f8fc486bb309c1ae4cb583fa042c621825f004929d653a93af09da4032658c4191fc532b67468f4f1a5e3cfa64fcc9f1fb9329e8e48fc90dea3f32652cdab0901328e56b82908c43387475880290c41327e11a8f4299334de4645cf4b132d0a3e7de841f1f910896999804d044a03041474c878446171263cc49306bd1f567e28e1b1f823f1c3ea8eac98df005c9094c47a3b25362620c08f00cd30ee61d82e705ae3b3a61dd02905b23bd261acebb05b23eda616c3472a0d2a5e613939494fb1c8453e453d8d5e14f24b5c4f924110a3614692c291ff16c44b548f58b8223fa10ecc2704391a9661388f485931a94164472d8e5a2a5a031c0630009050e0a18ddc9857311c9ff4c27a8ea4ffa5fbc5b3099117ee10685fa97a307949544bc1926230b21ecc3d924f12a361c8909e94fb1dfc54644e189c229f23fac3b70fe901ee00d807a974b1e1c991453d871214f25cac29b24c50afe0ff82be814b0bac0528eba858b0b9c1748ee682cb05941624ab5956a3b5c26a907096f3182c2e08d3c96cf3ac416c8faa8c73023c9ff863896a708cc7a14b2784d6115a55ac4d109d63b7a543c5c1156927b67f082eb1d61275e7f08fab1a5e3ac24b2cb952651182e22b843d092f15fc22e438f8d3a2fda182d3fd1389034e4eb89ed071a0e3c508408fa8da125c0478965076a034c0e781c716ce526a069c0d30c1646e41828965011e09eca5443138626523c6da40d3815a034a510cb7903f60c3a100c27304020e92069c497060a526c047827b0626259418b8a8701a50c1624b83048c2309bc2a88268860b07fc04783050f521a0433f861122ea0b0432991b912ca02b413792f304d125e69d98fbc860b02b424b83048aa309bc1b48272860b0c144bc8965011e526c13d867f062a2a1c0ef95292382496c920430592ca023c1da8305060e0d5c91287ad03ee476c1cb8551144219dc90e8c1e9443023c182922512ca0d5c3d681f723b60e5c1838c410cf915462a8826e93db2b4c1c88a2093af28d4599838b15e527461d280bf23f926ae353943111f525964b2946c933700ac6c24965849602b4047946d1856309a397c337164d1256198832f13d9023e056946d011e09bca64860d092a4f9c24b872f04f6526c41e449580ba016c309860d1a26274424a9219010e102c13d86d50982316a498c9310a86240a46fc9cd13f627745d289fc86f7097c1bd472f9782023a132c2650e271c4c4e6831b13ad1c4e191832f157d19161ce826886f3098c13742c5a81e0b141bc4107820e0782047c0ad011e09ca0bcc645135503d607a92832345023e61d8979011e237c24b827b28da05e404794c918761ea4305861116a62fb49f885c50e261a743978a4d121b2434168902f082240da486c41b082a0b44816472f847a2daa2a8d49b09121a02190c33906422752047d46d011e05e60028c3517a1023e137946d27ae489461d849712ca530c13d949b0e5e05e49f889c70aa214bc047899a8e5f09bca3693d7244a530c9c58637092e30eca6487a90c221cbc4868a5b94b631ae837841120f905e6a978d1313a24e2c18685f122d60da47de861d16be17747568a3702f24eca047cb5d06da103c047436d86da3ef2632d40f017d2f76032804f17b9269e18d832f134d315e1a583a49877315c61d4c4b92fa312a626cb55162e0e0c5914b1393c214e45944a2d933e14e45164ac5a5e631321bbc99f0a7e28a2162c261058a0dda4aac95515890dfe1bf8b1298b736bc2954639a2ea18e262bc24b28d9314602e86d51b5e04242974acd8f4a) (ReplayFast.packedGroup 6 0x307ca0082cd06e609c21bac32b00ce02946208e5122d60f7c520860b0e161774383870108f22aac971949f1a32124c4d289bd294e0dd413749bd9a024aba4d2d4bd03b215f2305c3df22d6133419586f100ce029424989d727e223d467392c705950f7e03380a50926167405280670926182c19580e307be515c4a58621a2d61d5402c94e51e96181c9a2812c87bf0cac37080a500ce124c30580e326861c242be83df27ce16e4310850d08b612c491f46218b7213e48c389330699182e1958715268645ac26686f1014a019c07580e3019e343430588f5059a0b2c18381e106e6188420f89ec92f325e49a293b316a5181e61a841f16cd16765e1894a865724d4195859d23b24bdc27e8c028b3b16741a98c410c3e252c8ae8c8a8b3b0294620861f00ce124c4a580a500ce038c1ef875527ce330c1ab432b9882187c2ce8039194226f41a9882d1e962bc430389a5148e0cac7e449bd988e1672416cad51d5a0bac7e646078c0e2bc2305ccf31379181e303942e8b3b14442ce855111f516765fc82088afb123c97a84f908b618bc21e40af87620f141cb857c814b019c9ef8111015e00e469b80a4845734646598d5a814b31042ce80af014a019ca4d822b0c160d7454f91d900c6265c41683eb254e16d467f482d932e2574467460b807247640318ca128b1167605780a523b2018c6588ffa81a34a4c9fb40af81a2019c91c822b097202f40574241950a0a8c14c8a7e81a3310411580d1061a117412082c306320d74033949b12ba2a7c979860b2a7a197c218949517964fe2147c7a30e210906068830d014a31ac1ab8067293608ac1a683b504821c14386862f01a20c349638c41051e4bcc305428f861a4af421a8d1e8483327c068c0a504820a3c620859d0bba03422cecfd91ffe348417193b284830a3c03380cf014a3fec1208fd90bb6388c7fe83dd2832200c0b8886522d609fc5af8eb7135204544d2428f814a3f642ed8fc306ae0d34371806729362a9c9ef8e23005a2e7c3858fff1a420fa4433880525e645ac19688a51d6d03469718b6a814b019c9ef811101a200e469b80d104561114037882d051e034401c91d900c6029462094350b3920b606891d900c6029464c428f905a019ca4d93df0222034401c80a51a6e00e48ec806319420a3a416c0d123b2018c0528cea83eb0ec45af81f5105a47ea4d6c26f04e60e749c5459da2d64b344d74557959e272419c8a4a851f26b416140d1814a16740688c9f0b3a0a3c2ab8066851f16740528c4100ce515c30f80670b3a0294a2b8c411792353c2c08337051d16760528c4100ce28242ce830d2a7a0cd43c387792822527a2cec0670222526c9ef8a0924fe07cc8b58b5f019e02946208b9f13a22dac97185dd146e2b5420d859c979711e448285909413019c50492f3061a526c6208bcb12ba0cd4520860b8c16233a5e5cc411a612a7e31b826e86430c841374a0980ce526c0528c41153e2dac504805921d12a7e05289d188363ef24d6cf4b261e26b21a3cead05b23ea2057c26f0c6e24ca052c0af00ce0294728916b115600e41d8949b27be07dc93f92f30f0608ac6208bc913a21eac1a38a9f11ca0cd4385841b10752de69fb8bcf17f12a7e8f88d5e93a324d4057c067014a39448b588ab00720ec4a4d93df03ee49fc979878318822f246a780af1796044c4e8830d1a5e25745bc870b0669274620d8eb092b70e5c9c547f18fda1e4a317c62f0fe123961d88bcf058e349416547f78c5e197c3fb482d831e23ca2abc0c3097102961158c4106ae0d3437180a500ce3944979916b019e4f7ca4d832d0aae0c344ad92c7105a233c3858063293e16cc69e482d905a4af44d7482d819e256c1ab834d258e4f3446793f70f0215fc2b384fd0669155e1ab834d105a23946a5870b0e1a08ac21886e300ce3944979916b27be526c19683b50de24764a068b1f153e155c46848e5845620b462080a506ae0d340338433019e3944472895b258e197c4e893f6905b0d34052882d11ca4b1c4628d5091cb47645cf40a586ae0d343718c41014a019c72892f322d629049ef949b065a23941868d65257a347e0ef8d1e9acb0d3418692c700c60d5c8b592f30e162de446748e5814a23946a5c06316d52396033822b014a0d5c38592f3069a1b8c728916b27be526c196870d076a1bc48ec940d163e2a7c472855788ba162c2ab85511a1920b60028d4a814b0d5c1a686e304560294186806722d64f7c64f8445007201949fe826f0aa2462c416938a814b0d5c1a686e300ce3944979916b27be526c1968b9f007201949fe8d0100ce00e465091d9188202949fb953c814b2f240528cf29abf013c9db8bc311ca2a7a6a7d22113f10cb61da832c9a1b28dc4eb4cc38b7224ca56ac2e105c63afa05ac47d016a11ea0d1c1f303452a1656a8295150929868ec8062941324f496289ac93530b8475b432d99de330c18b42c3865a26a4161833d290d0b0ea598a608457019c0888457045607dc01c93df1a1908ae504845723b2018c161822a99ff310413782731ab626ba161c7a304e60b0c22c875b0e2a4fdc67f42c38ea2331a115c0672936282422b91d912ba018c22c8d4f04560d3438a8f4b0a061032115c273299200e4a4d86e3062e0b0c2a8822a9ab7496c6aac259074935462108fe893a311e420642c3862e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b41868063035e0fbc2d985e104e21c541124271814a4bdc025916b25e63944033803919420d5c138834c835f05540338c4125ee04b4025803919420c3403181af1e960894987895d286a346458289a2844b00e46508223861a018c69541af814a055403392f7025a20440758049009645ac9798e5100723284186806306ae4d0c1a6877b0dc609c42da83050d7e1a9c0d7850e82ab0554052806701c604b462082230622089418593d70e0e173438585dd1ca24fd465183328617019c0aa8223062208941ba87ab014a03ac1e88373025a0c3418581550622019c1ba80a5025a0c3411187ab0656460c5ec80eb07a20e5c4ae804b17a60192195c1550622089411183750f56029403380eb07a20dcc096830d06560c2a1b9c20d242217dc5b1837286170c2c206432b86ea029403380eb04461eac1e88311044a309ca2b831902aa038c096830d091e1a6c1b98ca307f21b0c29d927106160caa1b9d2110d4616bc1b943f9825a0c341858a4c86eb0894188822302aa019c1a69435025a0c3462088cf0dc2123c7b0869b0da616bc9088d19135d0c461888c41044a17340aa916b059604b41868bf115c614fc4e6433387f22602188c22504460554052806701d6038c0968c410e2a331c9fb834d07621eac38786a30dba1b8468c884b11e2103419682991549090611f936e844b088c0aa8067025a0c346209249258e233a111c155126908061a682411902333c19989a2832709bc66b881082ab11c4033815528ae04b462089af188204b4238806702aa515c1ae82250d8e1afc56b83b7040245ac97986c5014a03ac071830d24be20441d2822306ea0cec0c98aec8483333c11e9344844b0804238806702aa515c096830d188208941208511035a2fc2112c201044a11c40aa806728ae2c6a112c47102aa1c52100c4710402019c62080a5025a0554a2b80e3135e04b435f86c718820d746518ad7190e1d8a100c06708e23104052812d02aa03ac0718731061a0802111c1630aad080638a92c70b9a34f20d7c36b03260e920aac47100ce04b418680a5188208041d892490f56124c979916b11ca06bc520870b0e0a088c28a92f50b1a162c49985150ada144424d80a500ce03ac23887ab07a24924096830d044a093c1cb8bf115d62bcc5088ac902aa213c2a541af80ce11c41009249025a1eac8b592f31ca20ec41868553294e0c441d881ae86234fdc1884553814a4bcc24987ab076204b418686e10afa525a100cc4108e20d341da812d061a4b1c8b58223014a019c1ae8201135d0c2e4c3841f082208c47b742238e16154c69e8cd10d09080637183b50b6a197490a82231a3215641858515183e16341004241848224222accd0908f1155e2c180e888e311c497e453d861a333a238c12d061a4b1c8b58471014a310430f80670a7a11d49fa83970eee0b1c97a8527092609bc4e3845b09f230bc104453d825a310430f8471061a0b0c66744778a221454084857f099511c61a98b7102590f7e18388fb17ae05b460f43c59dc60b6480f4375891e257427c89da86670ccc528432d99ba2d42195ca6714aa280452c853d14ed06be36286bf0e121c0c13782731a120f141cb8479126611dc32e8733274206bc53d422384464e82188cb2b1a7905e61378d5504e504b69798067025a39448b58179062207d65af8475033e07d2188c179025a00dc032804b009e45ac0988b5f1ca2019c0528c410622257419580631482124c19686c70d8a1c1c23c8701293e0dd463d8d7511890dd607180eb00961e242ac432d814a04b401b8ca122d604c4032804f02f20c445af804b0656018c987806701c603ac3c484cd266a1dec0c792e112f10cae38a850912950c460bc812d006e01940278c410c3e0b0c7e484191f7d05e6096916b16be029403380eb006e0194728817907621dec0c783d10eee1eac5ee4179825a45ac5af80a500ce00dc032804b1ca20d5c1a686e3065a063c408412d825a00e465092f700960cac0bc930f23b2018c7a5806728ae45ac38a94e5149a0f7c1a34179814a04b4728803919420cac03380eb01c60c441a683b10f560f440bc85e107de1afc651826f1a1224ca0bccc4100ce02940758493025a45ac0bc91d90656112c01c8ca100c61bc45bc8a75195a2932188c12d23b20cac05292f70096257421f844b22d61b8c9fe87f91a024bdc37193fd22d600e48ec806327ee143c96683ef0b621842096c067014a3944249812d06ea0cac0718c4108e2515c1888557129629042ee8707293e186c2dd94470b3a16842b08ce318d916763a78725176e116a2abd3f10c410c468b58c41076a1b8c3aa894b0bba1c1ca4f85a115561e4c18894470e4e0b32238c067014a124c0968375065603ac384870b0b3a0d341d883d11296013c23891ad0dd61e4c1b9c7510da504b61ba832b00ce0294249812c82f30b2c1638bcf297e1fb41b487f4825b04b40528a3706e6515c38a817918a50dce51b812d22d61bc405280eb01c60d341d887ab07a20dcc19d94bf13ad0dce51b86f1134904b692480a5146e182c5e18373105a155c0964373946e0ed48b586f1014a31044a5870d13ae0c1c60f826f06e60b3466887dc934b1b8438793f113ae06b42474225844a4fb22cec59d0c170ed40a49187136226ac60f43df934e293c4f0427181d6038c1da86e3060a) (ReplayFast.packedGroup 6 0x17242e590f2953f0c6c1988b0e864b0c945604a8594924c6253fc41920591ac62e586f50d61261679a82d920ad12862508a7f03d62612540c1d7021a1e22371c1e50dc50a56130826c84f309e414a4a7f894227824b8c9711fb129ee01084b518b527fe96389fe94ef086495f4a759cfa0bac70049b193622f3a52ec18f025525c62758eb692bf165c2cc8b3e8bf717ec11649579f9e0b9c75b416580420594134455f948e157c578427984f245ea14ac95712e20a544af40fb82624d6c07d417383a605ca33dc7430cf508e611c8d3e94ab141ca3841a38152068a528c5bf180923fe61388fe88d307fc2344a4f80462c620a0c69d02811ee63c38a5c8b5b1d5c3dc405183f601420e2c4d90b5904ce01d813282e707140b9467b8ba219ea4a1c48d12851d261da859a871b0e343a44837906e28a2525c2c525f63f521ebc02b07ad26ce94581a892df04a4093802481f703ec297431f863e504c14f896e8b3b0864955457793662bc2162ca43058a15da2aec7770ab9157e2ce82e30abd291e52391e28b3b16742af4a478df21bf489d4a4385c20b7c1718ef893670cdc19e89b28ed7029416343c38f420f0ca158855037a1daa520cef305d6435251bc80f08fa197c2054a03854e280a51ac04d2739286e86586f5219d284e89b86f522652836a0081a4941300bc0158e0093db0d448c392fc8513086c14449eb82021fca4edc24b00c927461bf874c939f065c0c7877a9397005ca1249c38f1212024decee905d642da497c047125d26de577848d12e526c61d982c6935f096c06249ab804a1e244f549a79e06269616c9030934727b420f8cf293031a3416d8980930f17d49ba4981a6d6081203fc78900fe11f24bcc3c70f5d24e614e8a80925f09dc0db48c5819a4dfa3cdc9cf12720a7c4d94407997e1e6a066d1af11890326a1e80c9019a101a462c8c500b216bca0a4705832a1c12244d38b09110cce19982e705ae3b2a062c0c505150a26144921a8fbb1f741c2892e92ab193c54149078d361a7435f94ee920316ec5eb8a4291df2b4c1538aee91cb4a6c8c3937e919f539c5b448c5a35e016435294050515229e106800686ff229c50688ef06fd229e477895514191e26063943283331e24a784191833206440f0488f85ce0ba4783484f802a2efa425cdb5062d1fd63bb87f4906f28d42b78a2e8feb1dfc3c386e88fbb28d41c38a1a8f130ba4a79438995e628441c48ac88abb1dfc3c3878b0dd104fe09f8b5486570cac2ae478394262bd41c48aca827f2c0c5a68b17027e2d3a19bca7f15420cdc4db4763906e223c5578e5a8087010c0f0813d018e00923aac08113851c9e32191b3120d197622e865d08ad0d861b088d28e4b00b45d0408983ae0222386c7250e4e1c344f04727866e0cbc598472595e22b4c19e89cc8e1b0cc44fd4705824e063402180248dc7079c4a04361a33e0d8236ec6c10d92171235dc2cf1886360a35ac5d518b2082a351d01705b641e202ad2c700a90a3632c828c8d33177c9a946858baa302c1034455a7ca115232ec4310b21154e28385530b41101602c84048afb15f480d46318a124912310c5f10905182e28e878d0cc91016955840527a217e418a45ff97b6115a2fbc5df13e9173631886350b41015602a852c8b4b1aec2d286b48b3b0ba48324583a15e0bac16d8ee522b640822bec2db213515ae38387010c7a1e4ca2345578ae6264a2a9c6990e9e511a2a5c5df25c514f64e5853913990f3e3d583ce8a770b2c0d68ec288e336ac23d438395920e0c57943f985b240921efce9f05b20bac7c64375a29e0dd42738efe86eb453c8738f0086e70b64825435d8836435a1a9c17d08c10cce81382d91ddd0cae17489008623512465985fe8617439416d902e860b28445758ad3283e2bca161c8a708ad019603280ad00cd0a660b5856a84e3503c0cd952c84831b8c4e242258cd6402a100c66b1d7907d63c5877d0e1d06be08487f2832720b46538af082c30ed405292ce82ab16bc918412d8eee0f32083c2cd0fda1f72052c103020d0196052815500ca0ec409692f700ce3944979916b093a03ac3c1818f04e504b603283b102aa00dc05280671ca24bcc8b58ca101c603ac0fa878316be04c40c8818f02c20f443bb87ab06a60c145a088fb0a1501960aa8037025a0c340528c4106ba019403192f700ce4bcc8b58ca1093a03ac09888110a12063c3c193411a5501960aa8037014a064c65080650096310430f812d06ba019c07180eb25e617348b58b5f0f122cf40d7930f026226bc58d86c7194506be1a687050609064e0aa8037035e064c1128155006e3284032804b261e019c096830d1882088c1004225825a0c340c98155006e0194025895d014a019c07180eb22d62d7c3c48c4119424bcc1ae834d076a1b8c60f830503222d041ef850a8447197468c41afa2d604c20c9c2c306ae14f40964155825a0c340528c4102aa018c01c92f71942019c07581af07621dec120819307de178411187ab24920f44a5f82248483055403381af00723284096830d00c6515c6954193835e02940aa806701d6088c3d583d125ee0ec43bd9249297e04b4186804925e6394401c8ca100c6310411285e10d7e1c0c6518397158a064a112d3f71a320894a658a4c844b090457782991505088e0aa80391942088c09641af82aa)) (q (ReplayFast.packedGroup 6 0x1dcc0488b33103601b414248198fa241748278819082e40ea40cc2450fa241747dd905f0cda013411f85cf0bfa102c8cc937f118a09d415688230ffa225c1028e3904d63f52406c869100a01646f4845f22d9153e026823f069e200c20e84130f8a2194827903b18ea153c9d4876f8ede38e23e8c24900c91e9e40c88e28edf25848224733889a19fa397c01100cd153e76984eb0a9d1bbe9d180628ceb09140324173893a01240098173032a1dea2bbc17d0a6d12561ee86ff0ffa169c9d540d9854e036446543378a564bf2198c577066e0cc419789be867b27a419e84950e5d0cf6578833d159d192656b94da8c171af4430459f911e26f22a6c6bd0a99160e50681aa8ac32adc1f4453d849a019229bc02b26ee4f8a24bc7ad245d11961da81f506a10fde0af8064877b00dc0328ae90499064e38a8192877706b498d92d284834afc90241cd841a001c0fd8d4282971e440a541bf84924afa0d9c0b70c9e0a7c4a141af85aa32fa0a7c62f0c150506614915f04fd0046056826f00ca017400886150282001424980c32692016c12581fd015a526c0a7940d0902329435f93f8829f050c9608dab135505060a081af00ca0044124824b00ca4c340e68b128283053c0d7814101d6038c073848500ca00441248601011e090448189f904de20440df837d036626ea120c1af011e0cbc57781af065e053c0a080eb01c6039c242806500220924300826f299220441be81b3150606fe986805b00ba096c120826483670a743e88926829f06bc0a0848500ca004498682490496180404781b30926053c0f683bb077a27e44f381bf0cea232443d91dd039a27c20a7c06500224c340d7814f13c107369558264837f1924327864d1a32124c4dc41af8282124c032824b049200440a080eb01c6039c02d805d045e033c9f881af037e07f411781cd19b241ac2e68a3910c2134434d907e839b07f438387010c2a183c117808f0822083c7ab85cd10c2167c34e869b04ea096c80b9071157200944068533111a2ad461441bf837e3e442088f8e837f0fdc2d185db1c763d5c8358fbd00e206fa0d7c14127e20194125824901ce08bc06781af039a01ac1fa83f71336385a0e6c0cf00ca08bc07381cd01d6038c1fa83f7189e385c7cb853328322e8436a8171099a54b21fbd41d1c3638ec7088e3d006617ac49741cd839a0fd4a0e846487eb17642ed9078839b3e5c75094171f1d06be0a080650496092400880eb01c6016c02e822f019e07f40d783f5039a090401283f70a6e07f41fb834f1472200c47087c5092d14de1078b191075125e0848a4f271a258466f43f78a6603741078aa114710736073806b0042021c22d81cd154e033c57f820710061f1443280911c76392c8c68df687eb06bc0328aa703fa023c0a0824b0022183c30a80eb01c6039c986805b00ba033c1fb83f500d6098c043825b0cca116c29b82cf02e2067c3d384659c76392ca0b8df687eb009429983f487ef2e14678938d170e337a1fac025021223845f08ae2835f20440a0c01100ca092c12480ad29364c3c0d793f10c2a4c3424b83f5147e296c29e808f121a15440a043f580ca092c00881af092e4fc4986805d07ea11944b283f7251a2432232c08f1a9e24f41978a5a87ef2594946857c87eb06bc0478bc9002201941258249015a526c98793f1261a08bc5778ad315ba1c4c84d8fc320fa3d74720829d07ee0fd40158464892f06bc0568457092e271c13744c18bb2081440088cd0d6e4d3c3459046835f02b406180650022092c9ef949b022203b40f981af0ac24fe40328011035e008ca9e940d0b061304761458386be10cc43045618046185438087070ac20d7c3c9862f10c1158601189071b5510f69608a36859f09bc696825f074906be032805b00ba06bca648024835f10d422b4011835e0b3c04e843d0022115a21ec08f000a177c0619532859f023c421806500ba016c01281af18c61dbc124824b045e02b411493df25fa24d458492ab099a0cfc8d8861927e20b3c2ee85df18ce18444e08209177e160c2be8671158d0b3e0d7808f0ede019412492bf000a10f422b41af811e210c631876f00ca016c02e80e709264fc413781af010a021c9c68c1f0dde2f020d7d2fd00ca124c9f880eb01c6023c421805b00ba0b3c01289b5035d0b3e49a802100ca092412592ab011e318c07380e302d2124c137825b298a001422d93f110861dbc417858d0afe1ccc34782cf0bba2de43d78560859f0b3c5f88208977f28e47de4bb7a9b227025d0ca390bb23e3ca0e8e3a96f3460c91b45698ad213220dfc5eb037d2b6e33b85a115b52b3604793ff15990116022895896e3133451c4a8183a22a025b4c7410b4a4e6c8bb4407a50a101a5b1c7771fa52d4e4998350844b19cc1124991a49617d62fa8990967f1b8463e4b3da9b20d42599c66d05592cc6287844b0a21233e33994fa84ef233c59941bf84ee011c0df42178bd2085a560cac116a12c6e29f94ce8353163c0d44191833e31940c84b1986d21daa587c4cf09ca44c225cc4b9017a24ca582c5d5249e0f7257acd8926292bb63ad8ac495cb1c547b086d295ab1ec42054acb8eb225e2562c9ad08b524e6567893915c92b06a768b22955f51bc82f82d91e792a9e2ed91ce954333a467a480b8aba14ba2e5c80b0b9643c42e890ee8b97) (q (ReplayFast.packedGroup 6 0x11522a9c55314a9249e2188c78920b2414a24490d8d8a51221d1c31902a106a60f980a902be0e8c0d448aba81e0fda187c5df1226001421f830e8f3b46cca0d46ef807e13fc91a455f8e2a157a372c2e305691a860fe931b2716159225cc0110e9912de6d5835e896b0044190440580222e7a1bdd3510e290c8602c853c81f703ec190840500ca016c05684852936044435080110a7a01641bd852d0dc224d21bdc3eb0a5a1ddc3bf86e5096e0576060821c81f70c84202806500ba023c056848529364f7c35080110dde12d43708bc901f605740a1879d14a61b54165812b0b6a1dd4384837b18ae2ff207dc08f00ca12d45e486a10dc20c84202805d00b602b4242949b00224d441f785af04de4f9c29780fb196a53da25ac065048a0c8420280ad090a526c35084b507de16bc2d893e70a5a1e1c68c84b906a112d6350806500ba1014377805b06a21214056949b115612d42c046ef815a1214a4d940712ba24c2190c06500b602b4242949b0d420c842c0c52b0a5217e42044321815a1214190440580ca1bbc2028349011e16042a18d4e8ddf4b1c350c08f1a9e14e468746458d1e11a2200c65f08f610041af89772941181630287e4894b28e483743fd84e6191413740c78cbe11ec186865f08f617c433f865f101e031c23d83fd08020d7c23f86a10b7212944bb89328d430724a7142b9a57e17f495e4185830a3c1c20f82b8885b151ca8542f188da4f9a0c2c18505e2382c226842d1e750bc679d82f1085b108479442f185e23cf446483dd0ff621a479d85cf085918162e7887910d2201445c8de90c0a468a178c43f1e3d0236067808c85733cec0c2c2b91e0e061420d8f28857306147948011000a1bbc117824904963afc95f8e9d1dce3cf44ec8b8d05723aa410293e3058a09ac70542b98ffe46743fd88271d7e17543388b8d234619047548f1f0b56188c21a938b088e18441ac806305a20ae20c2c011030a3c1c22680050dde10fc7058f3d08be08bc78f87e52a6a21e20c2c6a100221cbc117824904963afc74e8ee704a21fec40389cb232a243478980470bd62ae40c28c7104ea0bbc1788ea900c632dc1b4831f249a0112486c72f1d7e092474e82510ff621a4008804f0d964fc44bb8f1f08be382c3f28f3c8d430044350824900cd1a8600886790cee3afc79e89131e0e24347898e9d00ce17ac0238667181a08bc125860d0c263b9c1a782850ff63c7c403818518e20bc475480630d424862489c4910009243679e8ebf0cce0c3436582491e3e0a1474e442d8c5201cc29b8b05085a112c2b98f3692130b44031480b94a60d42310c2eb056906960e881c903490c4e6d7880a814300ec01080a102550c3ea4686210c3105160a2830e825b0d140968312920f244c5a84903814611a2453ca2314062532447cc9b09ba322219bc8a7066e001c118888e914f0cdc10788a7120613a464d4903914e326c19b8bf318d20cdc10782db276523261178064866f019419b88c9114e1df43c5824b0e1d23264539335066f24d40ec878b09fe0cda453c8a700c91c4e3898b12914f08bc611888f841e2dc49ee80690152272a446c011111a307a0adc15b25492236453853c87ef112c1fb931c84f309e4047890890f700c49cb484392ee013429e44c793fe131a417c4eb09c63ae21d6c0b30759206e17082d11d8a134476648198a0630da406c07318311fd606492bc81fb03f452e4773a96e2c923b7c02b18720f7237dc2c515e11bce07f8d0725910c263bb8309136118b63458c3c8c4f022c1394625a38a200c3e287fb10d200ac3148073085a494404a8547234d17de3fa8526848f091c2fb407780da3e7400884211f3d01b6073826e80c7018c82e80770842413a031c06300ee004401b806d206a177c207c005174a49ec9ff803706a7272c4e1406d80c6004401b8077209e103c93d903a80c73b4c03184cd269213ac81a40639f7601b47a9823100c628e481a406380c602d6008952680c7018c2ea905e80c701dc827903b1f7601b47a98231081e40d402385eb1da600bc10381b7100609d40088063000a092c81182e106a633ec05a895886a7111c2228e3906a6416203bc0771f750a162ea862d04a101de82f806d1ea6189481a8231147201dc22084e320b101de0368f530c4a40d412887ff233a1fec434823114720a1482e9045274a189c22790590e8e15bc815807704d63e32313c06d1ea609443ff919d0bb641148d188030f8a1fec4348807046238e43b787e5053e117c55c93f1207518960368f530462113421f844b1c72417c82290590a9f0f742ea862900e614dc3fd8b0510d24bc2142c06d1ea608c420f9035089a10fc82f8e39208a19b4608406d9f761f4482e806d0cda417a036d05f0fa24174036903b050a105c82742858a9e1f4482e8fbb047e0a1471c86ff0c5210fc8224285889a153a036cfbb0a9e1894827806d208a18a43e8905d047e1bfc142462580da41147dd87d120ba08fc8d288b9101a2302036c06d1f7610fc82780d5088e38e22a7cfbb0fa2417411f85cf206a0d3c3ff919d2346104c822903b0fa2417420e8c75209d01b67dd87d120ba01b42a7903480db1f4482e8fbb20be08346668cc900ca0914811881900da0a162268e3880db19b411f85cf0056225ca0e84950dfe200c3ff86fb0de6189431387c5104a) (ReplayFast.packedGroup 6 0x1c212413d800e04f23c2c0070f611df600388f28ef7001c474472b800e234236ec00710b51ae600388b48d67001c44944c5800e131234fc0070f251a36003927e8cdf001c3c64109800e042231ec0070ef51686003863c8b37001c2d04571800e166a299c0070a651476003851c83c3001c0f045318a6214fc29c8b4c8a6327c429889e88adf4b6c2588b0c8aa7001c04793ff236e1acc36e43b7906e4c0c2b88b4e834313c40d043b5800e1fb434f43b385a20b847678ec508263b1a1d8c2d105c23b3a1aac2e303090cde0f580da860700dc2de42fd90121822129c71f00c9005600a8252856f023c3318ab300220932159c85510a220e4420879f06050a1636186bd02b905860608c27253a08640b0825b0da909e638b86150565094e01089ae84731b8496d423784b2094a10dc4e909d606120fac0ff13ed07661f5850a8397076477a87d103950776223827283973a4c757823103b23bd40e58ee904e611347778ef70ce21754002820f08be11442238ed51de63bb456891a3148622e45bb88691a2e3bc20ecc1cb1dd207740ec8eee83bb072c77492891dee113421f844b1bf23bb4779854f045e08d451a8e9283b34a2420b95271dd5072e0ec87d10396076620f8ef483a7204c40382388397276c0e584111dd5072e7498eaf1daa08dc12887fb100e072c944940d061a17c49f892ab08be074c3098615063d074e75782510ffe467440188650ff621a40198ef704da09cc6968d4502ca188c31b8eed050a4e9446984270ce215bc4c04165a81e1714134872b02c9072e7498275257e2ae49f88eea834313bc0c24187807e4bea091c21b018902a62ea85cf201d029e0c3899e80eb13fc34c400780ea001c106878f03ba019405380a902460934a9381110009048e05480a700ca0ec403a878f03ba0ed41a8932b2a4e1264088c43f090502a605384930f160764088806500b6029c03a80e7002200e4054878507660ec441e844b03ea2434a6482730a1202ac1d24111814e07640e9888d00ea00441d880a90efa0ed44058bc2814f019405481dd03961e2c088805b01da004409180fb1b4e10646ab94071786250c053412380ea1e3c0ee866e8223048c1d883b70f1e1df43408968815301940d0807507de16dc2d893510f0a0ecc3c7877d0f160edc1d880ad25120444137844b04d22e0c42780a8834301d41f785b126a20ec41db878507661e3c3be878b232a09a4137826d08a202cc5c14123800e048c11a82b71921048e09186f10341083e1258a608247083c5e2812318da09e464d8da118d20b6417e870b15e10bf603a8c910842320c21f844d089631fc64a8b7d0a9e323213cc20f178a0bac2ec812318da0ed41d884ed04f2324415b81f1100218b44668c8923d231a49a786f104960d5215bc075045e298213cc20f178a0bac2ec802f000e08d48df88010c5a2334644938523d231a2107c279041e326a13ccc2300e9083e19b820f19222df46c58c6900ea0b6c34686f508421ae464184e508963232107c12318da362c634833716fa01d40d086f10e16326c16d868d0d72133434c41a182464da46364123876a0ec4132407580ea107c1074075824601d419b827280eb189c03a41238246068413c8011076e0ec44b48c410cce0edc1d98075011609bc9c5820f045e185c15b8a39099a1b3c00389bf050a2fa427a8d92856f199c1db83b300ea022c137938b041e1cd45b7800704a246d44df427983422f1413c820f07660ec48f48da11912223c64d80f30bae463443188cd05d621ec9aa8a0a84f3083c63482d913624eca0d0c1230342325410781230342176c464833716fa00b410387ff233a043c1d983b7076209e4624938b18fe14dc9aa93a484f3176c0168207100621941ea87ff233a1f143fd8813283a1fa417e41a1866e06842b683b3076e25d20d0c8c9066e154c33381a104de093c13c8bb329ba2dea0d0c1a11b160cdc15b455383420cdc0088d8b076e0ec44ac82b784f22e0416d8bb884f3083c0d088c9066e2a9c13c8a39099a4be213cc78507661e3c3be878b076e0ec45c181710a6e09bc9c58d7e83430cdc107800707661e3c1db8553034209e412887fb1026375450c91f518bd09e610788c91472138c1074123841e048c13c82b71b9e2766464846589c628e213ccde50246362c6608c91000e08341db83b104620b6c232824d04f111961d884648247001c1078c9104a2200c3ed8bff13b20ecc1d88a0d1bca368466080f105b2048c1d2875b141e373a091c20f005a05c44d88122941b083ca0b8bfe93b327645d641a18342276619b80748fd3079c8d0916f0e760bf49d885750f32488c3f49324937f37aca0b8c0682c707440b18424937b004403049bb96be213c0cf850a81d310647f540a98152057c07449b99a7215024dac55d18b504768dd811c936717445b440f5805203d24d8c4eb041d2606779844f1ddd25968f983168507193c141494d8d3a48f23fcc9ff0ff10b2e7619187059518b640088cd100600bc175868b158618b238fc337166d04ce19b813282b71c7c0ad4173866e05ca324c1fd0c91250e00b8a7a8aa70adc2a9407b866e01ea184c787061115ae1a4806487870a8c1e1439f8bba15aa057c39f015d12b600884ac80ff00d403f470580761c1249ed40f136524c62ec8980925f07f462544558be2)))) (q (q (ReplayFast.packedGroup 6 0x2ea49f78b9889cb0d3c17f84f5063601dc22584e5175113d61a7844d063513766078d28869f0d3c18d82ff00ee13745c78d471a7613d49f784fb888634a227ac4dd069e21ec69d44dd80ee13a427d834f063613746eb80330766158226ec4fb0dca01dc01884f509ba1bbc6f087d1187e00d438c8d6d11021ecc985471989ba49ea377c03500ee00c427a841324f635b2372c4fb063601dc01984f5181205cc9d446b184661b9227dc077069e0bfc5d484ef006613ea26ec4dd015a0bfc00885d7883e2eba2b0c4431b0113d62eb84f489f701dc2eb82ff176a2ea427ac5611b95137618d82ff01ce2e3a1f4c08f002a09d456043b39a66303a1a7c31b05fe113c2208bb5171e2e64607886910be09fc274807686370bfc03b891b06360d3c1d9891507d2317427a8a1d17dd0fa617f891b08a20c6a1d9c4dd07650d3e18d82ff12360d3c1d9c45118b90d3e18d80771232174417f891b00660fa442f8869181e112448b431b80ee24645cd887b063631746e5889f10c609fa18dc2ff12362e6c43d891900ee111c9f7891685ff01dc18d891907662e6c1a7891509ca372c451889f1142201445e88d50e321edc15b82ff123a0b5451243b3863601dc48c86b118ba13a401685d107d2219c402808b0ed6245c1a78915114a47145f782db09f60eca358c445122e16643f28879100a1f1c1a78915005622949b986ef17dd0d3e1a78c5d0d62245c522844517351ac62cc87e510ee222c44790fc869f00b467b431b80ee21c42e88893063600b467b83e90c0a218c44f8dcb069e35ec2208db8869f224c18d807710e2174430286b10e3611045f5802d0ba20fa443388050c0a107c6c384111aa600dc00893c5045e0d3a38dc02d0ba20fa4431889f1b96219c402885f1026471438c82db1a2232f447d82d506b21cec63046b180ee21c4449831b005a17441f4888310cd0c6e449887100ee22d438d843f08961ac4087831a8d6301dc4388893116a1c6c225843f1b02372c45088d5113e22f43a0889d17d613fc34c8d871ab21ac218dcd8117d6372c18d88a4913b1c6c45a889310e201dc4688d7b21fa222444e8dcb08963602468c43f0e3521962cc895f09622cea38dc8b51a52224c43880770e3634d452288648e37110469d87411b96228c44f88a1100a22f446a87190f6e1c6c67e8c5505aa32aa45ac07710e217443b88599036a07043b486290fca21e443487c7100a22e44b083dd22fa1902377c1710ddd224e43880770b3221ec44984e91a7610fc4478d80912721c403b84e90896224c2208d2891271664447c7e510f220142e8919a910316642cb897a90f7139403b487180ee16642ca88711a8e21ec266844b1bae13cc604843f0d3236346f080731a2a10a2340c0730b321654a8c868090f721c46a3843f1b1a22042ef8de1192e21ec3fd488180e621c46a380770b32165421488771116227c87e8dc52a4a3024340844b1bad21ee434887e90e301dc2eb84e9083e18146f08d8d08221b2c6b64865888234ea40dc66d18ed1dae48d8c5d0bae13a430246818b2a5472330c86302fa5452302c87f10e24f82213c41117250ece6548a24874f1764316431b900a228a03bcded1222166418d8bbb005601dc06794611b2a0e9c21f8d4c874f01dc008841f1bcd01de18d8bbb00561754488876d0b3206ec0da87690766379c2138d4d00ee11046ca87e506b621e443487c7100a217c9b983a7151a4f8203bc4271a9a0c6c488845b0d9635c403b822f0e5d109e18d8bbb122210fc2258a611b2a376c1f1c22f0a9d0ece18d8bbb12220ecc6a6844b087e376c6ca854f045e08d451a8c4487670c6c5dd802b122216641d98ddb088218146ca43b386362eec1d9880310ca0f540d084132a4235c21d9c8810637244418d844d1a990c6e488831b0886365218dc5990b2a18a42138879100a23241a740778b32165c2098de70fa2311402385eb07f6164c437407180e201cc03b42b78e82139438d428b9df61064781428590362ad211bcd390d01086618c8dba8353013c4e1413f93d20f8c5144015802a0192060c1a913aa0c6c4e44015954a030443d8019126a005410c813f03e600440af927300ba19d40f087150cea03043b584c526a2026c6d780c9199e06a41d989c883530cbc1918aba827f2a9400a893510f60ee433a813f00220a1438a413f815a05e200ac935154a21ec1dc8019002a030414582591a3219843c088ff027e24141d29288827f03041458d19015a00449fb823704e5005655280c10516096468c8787002a00640f9815f098a078402e888f1b5e06a415b831915c643ac09f42b78182346415b828a911f016c02e89c490f72c8c43d888da61a019243dd4a513d1162616c858890b70014026824c88d711ac5348184907b50a4126416382c6061441cc2d900c5058e16d8ec0800f001c0b14837800e512a23bc00708ed202e00389ce8eab001c3aa45f7800e17da0a7c007029d20260038ad48fe3001c56d4191800e06422acc0070ab11dae003876a8e0b001c3824043800e010a1cfc007073d173600385cc814b001c0524107800e041a317c0070c5d1fa600387f08faf001c66b47b1800e31423cfc007183d1ba600386e88677001c19d45ad800e16b23c9c0071655038600380e08dd7001c375478f800e1f5a3c6c00717211e2e00389de884b) (ReplayFast.packedGroup 6 0x1540168a2907a212bc26f8d7a8547046c2bf810500aa1dc40da81c10ed204bc4328493092226345a88235a2fa28e20b3c0fd05fe01540168beb07663022097c11b020a110407e82ff09ca13ac02a411b825e199c1a780fd020a015417f85990b2a165c2488a270a52059c08d83d50e4a217c2d58885094e2fd40be8db88237059c2cc834f025e04142488a270a52157433380fd00aa01dc355876d037606d43b4811b1692518c2ba84df1b71046e98d859900ee1cd43218add191e22e408d8bcd110a109c5fa416780aa0f940978599020a12441a78a2708b615744af80fd00ee156c43284b107c2059c5a487a5073a2b7447d87f1162a046c5e6922f18020ac411a8b0117c61bb40a494ff080d059e2cc834f144e1db40dd81b50ed210da097c561019e0d3c08282ff00aa00b41f285990926289c5a289e70a52116c2e984390ace2d244c19183164215142cc834f144e247c3b6931b025e2c540b3838105461b5453145678b320d3c513855d01fa01541f280770d561db40dd876917a221942868b3a8ac3041424c805507ca10c422d455d81fa0bfc0bd818117f514a607e82ff181205f46eb434f820a05c402a8595069e11042c3858d169e13ac1e8c0fd05fe015401684af17d50d3e082834f01fa01541f28595279e116c23684310af62574aa8434f869e16542cc8b4312be03f4082805507ca11041e884b10a190f462cc80fd069e0414220805516760f442718bfa87a3166459d89e702322b721a7c5950b322d0c02a83e50a5103f61a780fd00aa0f941e880690a53161c22d4437951a2b721e8c0fd0c6201da1a7c0fd00ee18c46e841579052109a07ec1570b3203f459d85992a99055e03b815708624d1a0abc10508da15842bd80fd0b2a149c24785290efe073c2b39559169d03f62b0810500ee1654280857b01fa11b424785270a521dfc0e785672aa103f62b080770a0215ec8c385990b2a2c045a1891f26361cb458a81570bee15741a7810500ee140421b857b0b32247c5a285951686461c580805518ea24fc24c85d7164207dc1e8803701fa46c22ebc59913ce0c8c2eb829d1a322a8a2ebc1250ee206d420f8d02886f10dc2bdd5372a7110de04793ff00ee14042b081050b3216542488b430e5a15ec2ee84370be217da2bdc599020a124403b85010ac216545a1931b162a1cb48c38b01011e4ffc0ab855d265a15ba0abc0770b321b1c3648add168e055c5a44561888204122a2c53f10c904160828bef00aa107c2088c31121613d60089520820b0bfc02a802d0b2a24640828b9b09e21984469410580aa041421dc41f186108d62098054820b015427580770bba08d448a84f905fe015448c85d30d3616642ca8605122e30cc9d38023020a2ce4219855d0b8a17c4296423585fe015426f951b1116218c1ea891880ab0bfc03b8055184608d421d8bef26a201dc2ca84cd0a0613f45cd951f122910ee03b8c23089610fc21d935116ee13342b0854509ea30222b0c5951b022faca8f8d7a8a8b21fc314887710d2222c45c8c21178e1a04a8d8db889cb13945f544f59bae1a046c6443b9b0e13d46f0423580ee015411a85e118460bfc21f844517de32145cd891902fa15842a2843b0c32187c2f885f3045e242c54d888110de1ef43e38ab9053e024a2a2c0770b2a165c378870b125a139c0a685790a8a224444d4561887e24642228b9b0cce10ec44a8a60887701dc2f08595087615e42bd84cd09b61cd49158914887701dc2f08899113e221445e823b0c86245439a843a846b015417f82351b1a01dc6118beb122e112c6c0817d26a22ddc10784cd1af6338407982e10c9508d603b8c23046a139627a8c08846b01dc2cc82350896139426684fd0d0236e4a8d888910ea1f946eb423580ee4d4403b84cd0a061a045cd4055846a350417f80550dde309463b8d4718ba1b2c691888110de201411883dc80ab175c11a8d4108b617cc03b85dd18ba31d412489f50c3a1244380805512bd08d611a8d46869f1dd42b74235846a13342eb8d3b05fe01dc2ca8597069e222c44f857902e205f45ef85011a6a12a40778b5e869f0bfc40082f191920f7211dc4db2a3508d62eb8d3b05fe1064691823b1a8e01dc62e8ccb0ac211b463a82f1235a30942dd823507ba200c450834f19fa1b4436987510f1d08ee20c8d2318ba0bfc2cc8cd50dfa1b9444c889b10d21ed46a385c90fca34a463a82f1184a179411d881b0c111b9620c8d230bae34ec62e82ff00ee351c1a78cfd0dde0bc437287510eae1e12377c5d708b51b9662e8077124a0bc22ebcd4705fe15842208c5c8ac334a427ac5990fca21a445c8879100a1f1c3b881b503821da42ea83dd12c245f48d144af90fe46049b9434f8b2a06043a3857a8637308c03b42ff80ee0bfc5ba831b18462e3a18dc41117260d3c18d8ba8869f12bc019834e895f0bfc5ba8077099a138c2688ba917464d1c2c380688637138c20f8baf00660c6a213c69301ee12ba17fc427171e107c5d782ff084f109c266807709fa2e8ca8d888910ea13d45cc8c0f176913d621f891a884f13945c785d709ca0bfe5c7803105fe2ea427384270637246c365831a89cb4d4403b42ff92360bfc2258b8e85ff13ac17f8b8f00620d3e48d844106372e641d98bb485ff112c48d407789ca0d3c17f84f5176a0c6c03b844b087e)) (q (ReplayFast.packedGroup 6 0xd9c0b781f90c7901f603e845a82671334117844f147204cc45686ff1bf60b8471d4133a0ee3c14a6c814d06361624819403d8c2e24d4125803c825f4bf413d83ed00a613dc259845900fb48641374053811e4ffc029403d8c2e4bf4266803d0c26183404793ff0cce08bc097827b02662efc7e5807d07da188c314826f0b8a3f04259808718b504ce13d861725fa133404793ff045e28e40998fdf1d7a0fb40a689fb0df2404c28184fd00de316a099c22f007a133451c86170c26183410a92fd011e4ffc3338eb11be60fb437f86230c5209bc2e28eb5010e36bc960412f845e199c01e86130c1a023c9ff86170cf219dc09985c50c4601f409782151d7904be1178667007a184c306808f27fe185c33c867702661714311807d025e08546f9412f8c46199c11786fe80fb386c37f8fca80a7520462d8435028d00f630b8935099a014c30b860d0c2600f404793ff045e4bf403e827b128604f4224814709f204bc6a28be6828f520429581d72a8904f628a850d0e6e114a03ec617099a014c3068613007a023c9ff86670cf219dc22787930a2a1714311863529721cd43af81c3028e0822029c6170c1a184c01e808f27fe014c33c8677126a1e4c227844325fa1ee43bd94b880a7185c49a86170c1a184c01e92ff011e4ffc97e807d0892014a03ec27b25fe14542a98baa807b023c9ff93ad088e113422892ff25fa00f4029c6390b8212cc960813d0bed00f697f93ad25fa09ec2b7808f27fe250c01e807d1b5e2f0401292c100a617145f687ad016609ac14a81f902de07821e8c27304de0e6c0cf91f486f3028c1bc41cf8aa20e920cec0e115bd04f60e781c703ae067409e43b3926a09bc90c8105258104ce34f81328703461c35d4367947a2eaa0d0c1a114710d868668e4d0c4a430a1adc2bb0f7e4dca1aac94f0aae26621a7c03725a2202c095431b8aa21aca17fc2e106a906762489544828f051c5b3836103390a8e913897684ff405c2c48ed684e3280c4a4410b82260e2c0e54103815a09cc070c69d28021d6c3ab875103fe09c448686c304fe1e448ba8dab15ae0a8c0859187127e0e741d08b41059a005c081916706ea09bc0e180e1002a0cb446c829d16d5042e08588fb098e264426442a38d3a0da43e080210c9109c6138827f873a3072138d2fd230e0e7447d423b886611c211ac17d1d6d070e1ce81c283eb1774337861a83871a744e582cc8383023c9ff9174837709d400c8ad6836b093402685fa833b3ee416c8ebc8017002c4e941958016070a0c6c00b116105ee3ab87510a39059e30b893482af332c4a54147806600bc7584133905a0822097cfff02373adc3108fd8820b012c96840fd901a45da05fc0ed018603ea050d49501f5027e38a893480f31ea4361808f27fe153203bc5dd0d3e171202aca2b1189002e03b8079087601548c7800a80ef015401a801124f6002e03b807909d6002c04f8cdb05c24eca04fc00b00f2107c4ed8d6680f3002c02a809f00aa01e48c78c5c80f301dc02a844d00aa11445cd8599088e03f448c89171a2e20a411d407780aa01e40828079014201540ca811b00ed028603c8055014201dc05f811b9846046a092c5012469046e62e8055007601dc9ae92fb1a6a32ac0ab811a817f02fc02a803b00ee16640cd819d281e1c149ae86b9063634d462e8d3b08e6133c59d40bf8016015404fcd23089a242a03cc125025e015403b8501020201e404f819522a101e602a80770a021a6c90580bf27fe04049a3803b001601e43c4802510ca014c271890b089e358204fc05500ee140404f81cf0265027e02a80770a021a6c90580bf27fe00ec0f0809f1b5d02fe080803b246a09c40c68195013202fc0a381e0825f01545f780e700162f8c24f8054824b002c02a812517c6127c0928bef01ce0152092c41f00aa00ec005812502ce30c4097890a82cf01540b380e727fe015401d9191001601542cc85950b2e110c13f885f10d22214254800d01de10a4012804f1aa5059e02a803b001635746de812f802249ea092c05509a2138c48a844f1b71002e005812f0822046c439886b024904be005841118b9046e02a844309ba351a005c00b01fb01dc2f08055275a113427e89148017104402a800b099e135408d812f084e03f4226844f1a75002e005812f911221d4443886b082201542cc8125089a114448c8b9b088e345c48b41259102309420c87d11a81002e208805500ee16642ca85972a3612a4253800d001616ac2d483fb10da21d4217811b184613ec62e411b80aa04165ef844d17dd03f602a8077144a07d45cd405581fa015417f80770b3216541a7811b145e04941f384cd020a04bc28f85910e6a059c0bd8beb06b630220b3c5991a360d6c682412f820a01541f2845a820b046c2ca8125069e28bc082811513e50416092811b0b2a0154082844101fa0f941a78a2f0aba0f842cc8b43086611b42498993036a07043b8876909222d848be8a6f099a24a403b8be317f6104c1db8c010c1616b2092c595023616645a1810500aa1dc40da81c10ed2124c2488993046a2d8208dc10505fe01dc35581250eda16640dd81b503821da408d856d088215fc2c282a30db20e040978b3b16aa059c58b8493092205ec4c6874b11da239c3e6884106ce093c8d7890701b50e06151811b0afe0414220834f05fe) (q (ReplayFast.packedGroup 6 0x5244711827d1ffa116422e83eb09fa3fdc079864b13520b647e18fb115be1a742c187090e060724317839b00de09bca6693710c920a4213ecfff1c46133475b81711a1609f445241618c8e0582190c97315062bcc57789cd016e45a43e78336863719bc14641838f46060a053c20f014d07161078e290842388a054c1c52a4e019403580cf045e1dbc05441c580d602a4032822f2a4e083c1ca8e29064238841ad844b1c4e07146f9941b0ff61ffc434919d06350d6e71080bd08b247f47118b6d234a1e746f9433f900a506a190c43f086a03ec711431baa1645dc2a487411c4a2ddc71641c5aa4e02f4010884f00ca308c71682451c1a083c71485e92a4e00e427f8e25038a3884095843f23f902a6a9380cf00ca08bc1078e2b0152266a112c22520110bf617382e903090bc60f99436852b0b8c484428d8c3a00ec30c4175a7fe00e44e5817484ff2c3c89584d3226d094695e8488846311ec407845502861e22105c5df29ae495430c411da27a39f4a28802b227637a4997913b023a291a0bac5df14c2001401d87892a650476300867f1ffe44f43368e7d005601941228f7d0bd2024c2a189f881fb1f143ed817d023902d601a8272812708fc2e782fc808303f405a843f26a213342268b77089600b401780930baa0194117941b0ff61ffc434919d0082391471f8e1b1c86345c96c845f000a391a020c02d01fa02d42258b77089a4d44266843f005e024c2ea804100ca08bca0d87ff233a200c3e287fb10d205d484688eb019e549a0bac5d50a9e1f948d18fc708be19b400290a48127392484790a1214e03cc118404181fa02d42258b77089a4d44266843f005a17540208e451c7e386c7218e3d0a92146460b87fb1172506c96c822f14c2391a020c0fd016a112c5bb844d087e175401680411f8a05d48458537045e298450f404181fa02d42258b77089a4d44266843f005a010417382d900521754079820b04a20d6c80c906304fe024c60a80cf1f26272c3e0427f8f8a200c17842519f8e423429b822f047e2984852420b805a0b640be81132102407428c89ff13e1010601680290baa00e43ea820b10061ffc230919d02ea05f4079908d07b24b6402089bd214903f6355843f089a02d401680fd1c92423c014844b214e05f413f937281fb112c05a85d1089a00b41288e1b1f8e3f04014817d01f909462e882511c8a4234014862905d6082c35a87fb0cda21a485287e508be0012128c2511c7e09ee13d827f8f8a200c452427b82fa00a42798095001a0bac32542518e8217448bb8883118103f63a080fc848300a4118c17d06b502d6857802d089642a42ea8fcd016a08bc11f8a61215902d621f9091089a15dc725402d846202d476e802d08963b5a016cee5046202d476e802d089e37da016c0b51dba00b413d8ead005a3b8c18684131db100b6313802d0ba60f9411880b51dba0904333808f007619dc33c84411db601cc8d18ba7117222fc26688690f8a31bca8593730a8e05c4395851f11c10906008872f04923a4475682510ff621a411880b51dba126422f84410fca3b6a118cee11d5a0904771823f051a3ab41208ee3047e08c46fb8ee1016a3b74772854f087e3b6a120c01100ce090476c82311bee3b8477280b51dba08bc2a78edb087e104476b42419dca3ab41188df71dc202d476e830d0d9608bc2a78eda8463090476b8ee109c609fc7718ead147208c43e88e9084ff090420f8ed6848302d42268edc816b09fc76b8241082a02d476c4241890a090213fc3e504fd0a362328ed684ff106c76b427b845e09ec76b802d1dca3b8c6f484130ffe3b648ce824d18ea3ab496c8eda84f73b9421f844b1db63b841f1806484833b8c2108edc846f11e450a421f889a09ca0d3d31f16e5051689a8743226d04a610f8144813307cc0d3940f013206ac094893c842b00ec33f41e189b231ca0e1c6730ce23a220d8c509007e1a742de858f103105be249832080e3033c0388090827b04f40b3c03b0e5d04f609e87a9147504f604793ff14a21ea433e8653263e028c058813d08f251cc2984147905e139c758413d811e127a097c77f0dc22022053c3931c5101f6996851c80a717e420189430049010e0248482807b00ec047946a807700f41248617008600ec97e893500a601f419f828d07a204aa03ec617007a010c01d92fd0492184c306808f04820f441d985ff092212742044053806e00f201dc03d0076185c04793ff25fa02cc0518daf00a6124403e849d0b0101f601e80b30202524a029c0b3126a4bf404793ff04f6250ca494043807a183430b869909fe00fc97e8043089a09ec02940438c2e00f430986990c1a244c097403d807a059c05383ed0c2e01f411b87ad04f64bfc309860d011e4ffc97e894300a613dc25984b100de17145e08daf025e111c059863903f209840b780428267272ca9389c2814f00f430b807d046e1eb43ca81671a72184c306822f026611742c68457011e128426692fd04de09cca1c80a724320df425992c111ea461c09b81b104120d441df8b7f10aa1f8420d899d04fd04ce30b807d04f6059c306808f27fe4bf44a180a3016200945e083ff27cd01f6489803d0922092c33386170c1a184c69c81670cf21e4c04793ff0b8a188c4e593e7026601f401a8977088614548ca92fd17821cb43dc80b304c2) (ReplayFast.packedGroup 6 0xc9e11b8a09064e0caea9e80fa864f282411b807d004e4ffc1a9898a862b2bfc1078b77198e0c5427b890c862b2bfc1078b7718fa1b8452f88af098508de57f820f16ee4fda03ecaff062a194c03e808f27fe1ea4107802727ee178411b431595fe1ea4107867c859700bc0158e07083237f211bc23722cd01f610786df0f52195403e421f8d7e36ac2cd41e5876a1322097c7a3253604bc0e694f483bb05bc66741b18a661b520d5c1550241069e2c683ee83331c74158838706c905fe4468065034e06640bf83451246150c5858a33027207940898391015a09cc1cb8b1d0e3a027442287e10745069e446943f02fd06660bf888d230651a20bfc88d02fe0d14032417f815a09cc1cb918311bd03d624280ad017d02760a992ca8133318c91b407f884200c203dc35f01f5006e139817f00f614240e584fd003601fc002940f013201940738675088e027407d8333204e431c86690cb21863d8c349802f0361037e4c58030813301fc002844d2a4e03d40ee407b833201ec13980b3257101ee0bf81990a0a13fc03f803900ca016c04c807b0b02071c0eb857080f705fc0cc850500ca016c04c8039281e09cc03d80df01ca1c7c3a48524833301fc002817f099a069c0d58811033106ae03f80fa834f01fc002817f099a03d410f819983962bd486790cb0656286c018802f012616a49ac40f5890a19fc4c5404d907a019a00dc07f000a05fc00d871523ee142427e85030d8a072c0268041089a06ac21f85630332033c0a68dc921a643447e88e4f218a172407a419980fe001400d804d034e1262026c07f000a006c02680fb131621345b9404d803605fc03f80050e2a140c28481cb0d8a13f48fb8039281e4194864814d009a013ca93811f01323722026c07f000a077200dc17f03321414284876100fe001439f84ff0072503c18a801b009e013416587f313ca299453c8a6d07e6430485f874121750c560cc806525a209cca078d2d0e3d0b2e03f885a833301fc0028273108601fc00281990bc205fc28184fd05964bf4a078527062a17da165c07f096903d633680f483bb077486542a388fa1fdc240407f843e01fa0d8c5e90c6501fe0bf940f04e606c416583eb0072111c2288dab08c601fc28784bb09661e2451b407f888e118c3c3803909fe0c9c15180ff130e01fa04ec0e5013a0de2165c2730072111c23182ca836309cc0bf8039281e308c5bb85e10a06111c23181b108024dd4151878706c10a8e62d809d05450d86a078c9d1356316c4da8143062b4a1c4f142e58baa1252165cc7900c109f607d898a846b10f425b41dd883242e20d8c47108fa1a6c34e8a8083331cfc38a86fa832350d49d0417f843e4d24798817f15ea19fc0ee81cb08b202cc4d0417f80d202cc032940f03620fdca4d8039036205fc222940f02be0fdc0f9935103221a3407f80fb03320d820d8c039284d05fea07815f263904862ee828c8237072c1708ab08087013c02140758f120442018c06500ea046c7ff9351006101d603a811b1ffe00c42f0827d1d6e13f47fb80f30a063fe4266822f02423fec2e781411f8605fc4ab82d91f621a740708adf06920b2c1dd8a2d022637220bfc1211ff6173c03a8eb7005e046c7ff803109fa3fdc07985031ff2133499f91bf28b61fec11a8885088e3fbc2a48539095105060a686888243046c7ff803100ea3adc0908fc3029a0504117934916ee13344d48ff701e605fc99f414194c200c2090c20f006301d475b8b9f00620534032824b1f8500c608d8fff173e177403a8eb71fb200c44b881b11f8626a40a087d9024233b40788ff71f6206b45b591f3281a148c18a820b8492082a0d8c9db173d050640092b1045e082c5ae411b9192050403a8eb709da046a0a0c141041e3fec37a806500ea3adc1758af10bb213b4117834903e2200431688cd1fee4d3c69341418072176403a8eb705d600bc27686ab1f86064c37c814d14c2177c17284e10076092425683d480eb01d446481411ff6173c1ec8fff0dea06c47d8945f269e235c40288da836301d47fd83d91ffe1bd47fe81b1119205041f184ff0a0a3fdc7fc868b2356235c40283dd0832388c7f1804f030e2a2404c952687c706c401f928c87b3308c0d8c075173d050603a8b9f02823fdc26983e6828313349b1407580ea3fdc0a084cd09a20f620a0c0751fee0f8c7fc89db1f860ffc0a08fff0d16176437c86b711ae00dc00883e1100a3f649588b6b045e4f120a0c0751fee06c47d884031fb2050427a8fe288070f8c7fc85070bba4d4a0d8c3e31ff2276c7e183ff03624ecc7ec43ff85c60b4416f8fff1f623f3c2ee850712990f8e4ed8fc307fe0f8c03a840305a23ec48ab9187281a2daa201c3e31fb201d4a878ff687ff0f8c7ec80751fee3ffc34589db1f860b8c37c851a87c70f8c1f3cc231ffd0f8e35583e18bbe00fc008840e80eb01d4008952116d50f6634c8fd880f701ec38f43d59a4e3fda1e8c5fd0a790ece84b841b084241d21c9c2db1f710de636a80df01490d9e23a924d0e8a0c7a118c1fb009a019412482310082308c38a83eb126908c60208c230e2a0194a9292d101d6038c0b7853325fa1b541bc85f68417059c4fa40c78462031c105865b08f24fe2118c23104150d6e2ea9076866f17cc1464235846a388a13ec0b30b1a133475b92dd02e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f844618ce515d61f9c4f9428d80ca4c34389804080a7019402e85e122ce124c5e1940700b6102402980e7089603ac6119437087e038c0b48155261a0a0e1d2837884f3164427c852a84ab0b841688ed080fb1c54523807d15e1090e10d883a84832bbc4aa832083eb276c92641ef832a207414141998eee54120acc60f0e021c1c04c81fd0b9a09e2099d2930b4104663ee8388822b52ec08a81191421026638585dd051a02642f885ef04e634b40588bc081331c2c04c870b0bba00ec1ab83c7063606aa08bc0f30481036e2ed835a81af2a1c137401591e2005204ec0d725ba027206bc9e901ae048459182b116aa2c5c4c6813316a212340878ae30782214442081f514ce036c0dc80b7017206645528b3b14ee2c0a06dc3c110b21f340f780da81af2b8c0908b23131a04cc1588b1716aa0f04428884110b21f34626809d03de2d44059824301ae2e5c16e8b4f2626161c0dc80db090a517424540d78486045c1e088531186214442088590f9a1c740b887a103de0e343a5863b05b24c4c1b191c302b215e444c88a310261f1c12a809501ad090e19783c110a6230c428884110aa20cc3f0871d0f4207bc0168301071a1d2c1769185030a15b41578b030e064f3c1a4831714ce08340fa866b04850c0616d92d5262502765a8898d02422c8c1588b1714522b8c04e8b0313d201a41978113005a0d24533848d03e9027604e89e885632d440908b23131a04cc1588aa515c602dc24687a128a627a2158c98d024204cc0f4d29901bd0486298895300d226344f4812116a228a45718113046e00b467c831d14ce2c0c955929f041a2a94483848d124104e603489a10059035e05b80d6813b054c19781e9071604e41588301077e1d943b391a901390dfe5de89fc86f30dfc00d43659c023c9449d8ea286c3013c40441218dc62e2a03bc0770e0e04821a9d48125f9051e41781471fb50d3e2408443090509c6453827112a10cee01b928c85831704160826886371d4418d433982a61c74005432b93960d3a193c11d00610c96030804309310c562ea8a9086234bf43bb86ed29150b4e0478ac682c725148c3406382c60b8c03142cb92fe2bc2164c62b1842074c45c42a3804227aa0cdc26d033609ba14ac9f306462c1a04cc5ad01310a3e40588f883eb0ce40fa409d870a0272091c4850655004e009812283071b140c14287807226f211bc17f27b108962c58772843f295c188414b829614720fac1ed0785078e0fe855880c7061403182d302c5075e24e80370c8907360bf93f4838b17642ea913c835b13ac01641a9839a0a3a0c4ca9f0649037e24c80de82db075c143416b9a261704308415184ea508a09dc84910f904ce5a882a71645044659482a716b1032e1be8272818f358c78284ed21e501f614a857c806700cc0158e5480eb146425540278866120a011d217017e47da00fd3f70cb6197c23c400380fa009c06380110186000c00f804f0545000e013807d018e030c03a80230006009c2e3812a80eb009c001807d018e019498680c30022043c15191f10b6a032c2b593df293603b441b81e31a9214ac088870f198e1e5403a856d06322c4c516827306fa0efc42c87eb0056062203ac0271a920044047850b023e09cc1be8319021e2c4c51683bf10aa21643f087eb026605ac03a8dc9027605420b5c02b0312070c502413380560712088cc230a0e1172065c027000601f406380c300220a8c38a943523ee308c283850106be047c0658637010e48fa065c07d0006009c06380110e2a140406182a3235e239429e40c7818e49ec9ff848105461e1c3bc87810cae196c32f89db019609e40fa40cb93b64fe493d8480818f032c03040bf8c1e0e7a03ec003004e01f4061806903e61ae203ec003004e509a03ac02b1ced001e46782248007001c57f8003004e00bc015802d00ea00449b38a61000a177c9ff8df30076092434384ad00fa031c21a8433126625a203ec00508be2984117801127fe177c21f8e091bfe1754314842b10f2201410292e505fe0b4400d821f059237d203ac007005e00ac57f80030e2a381c5bb93511c06140c7028075087e38246ff85492a1621a445c92d91be501d6017802b1c0e10845044007800e2bfc107802700ea01f40bf806500b602fc8d6840907de2f0ca0385b914d626d405582ce817f2bfc10782ca80fb2bfc1079527059501d603a8aff041e009c03e93ff13961e24a93811127ee196c32f847926a101f62498075800e01f457f820f004e282403a935107de4fdc2d785b704fa02fc1af832b086a47c462d937480eb09f410780750a064fdc05f844506bd02fe9ff813280eb143c2f087090e061afc22c843500ea4ffc4e58dab0352009203ac67504e609bca648dab0fad001e2b581ad093601f457f820f0632009c11b8b77062a001c032804f0696018403a8a09017e09f40f9816b124e0c120b5c42126dd01d622580eb01c65324084816a800f0c5457f820f046e2ddc663807d004e001c4ae86e1038e075c28e80650f560c9c2258075279e532416787b0800f0c5457f820f046e2ddc663807d004e001c28e87ab064e112c03a80eb01c6019408494c900b605ae36a82f1059d001e3bb831515fe08dc03e8027064e001c03ac9cb27fe01d424c40078ad603ac071806500b6042419d842502da001c0b58c57281d) (ReplayFast.packedGroup 6 0x9438a80150042023c02b853d29a208c202bc02500a2004438a943880a7023c3d7948a804b0054225843f00ca01740fe805b0aca0084249805101ce038c07584850022023c0bf8675004a4b740af88ab286e1e7c1be810f098a14cc09b89ed198e4fdc1a480570446052c1f887952402022413b805315f62b4c54e8b21165a2c44328813b1b45014e18c81ed0fc60e8a012c17f00a20054225802101c603ac3c5846b16620fa2010c0150896019402e81fd00b60094010817f00a2124c07380e301d6014c28781b10152020c4f68057891e0d2436e4053a2ce24d48d6848f0a6100960328051002a10fc22581fd00b6017407180eb002204240129167126a16cc6638568804b039c03280150896014401080eb03fa038c08486d5015219d40bf805b00ba00441f584ff05e2009410f82ce804b05fc59e4021802a01440088021013e13fc0c94021802214f40b78015089607f4028806500b6017438a92fd013e07643f992fd29b217dc2dc82670459005600880eb01c6039c032805d00b601440298015004a015c408802100a200442e58065045e033c0b8941901ce00444b340218882039c0718169004201ac02880110b96124c032822f01d6023c067878b15fe02948c1858b0b0a1d640f28107010a02443b18a39107624e410e40a581c603ac3c5806b00a200442e58065045e039c06782cf02fe4c1405289670ede031a052caff010a024405580a5147237ea055ce4b1cb60bfc15a40a5947238ec4158e58810b2bfc46e405781ce09cc0fe802504c6332c03280510022178c2498bc301d6038c073805d00b6014c010844102d21d5429180850dd210242dd80570702023c3ac816f02fe2b2c3788c571376163447883e913ad0216032805100ba0044663893516624a540954025802a039c01291eb04e5009607580e303fa019402e805b004a042424980850eee029462d8bc2814b03ac071806500ba016c02881fd004a06c40848b3101550216032805b09261bac0e6801101d6038c073805d00a2014c0fe8025021206c40428261014a144c2c69240814b073407580e303fa019402e805b004a042405281b1002a0144008808f11e22fc449c894a8157019402e81fd01d6038c02d8025021201440d888f1014a2fc4571408580a2124c00880eb01c6039c032805d00b6014c2f1801503fa00940d880a50212110414c8085125e09a418994c703460e7423b8590810b023c2dd85c10fda2d8c0b2826903460e743c98590802b019402880110bc6124c0fe805b00ba038c075827504b6057401281b1014a042495d8b63010a1aa43c387930029021602880e300221dfc3c082910cea1c4497e4053892607f422d811f138e1ca42ad86a10bc60572028c06500b6017407380e301d6040c02980ab0d9e05544f180cb02f607ec03681910926116c043808523ae05e4028419180da05ec33a81fb0196040c029806500b6017407380e301d64fd43ba811f8926116c04389c7004a042408f417b81ce09bc05580cb02061b3c029806500b6017407380eb03fa05eca1b8abd12dd05ee07180eb0f1607f4008853d02fe02ac1a8810313c6019402d805d01ce09cc1678179039e009449781091695032e0c8810301561b3c2c680cb00ca017407380110a7a05fc1a883a5059e53240bd4191820602ac367858d01960554032805d01ce038c07581fb032219d408180ab02aa124c36784f927ea1ddc1a94191874a0b3c0bc897d00a105ee4be8db50f3d032e07380cb020602ac0aa849327ce014c25c40ab80ca017407180eb01561ae4081892500da07f4986805300b608bc0738011019e05ec1a487310daa01ac3aa81492786102c4b382210ede128a0bdc10301562f64492806d00ca4c34029805b045e039c008808f019e124c9f38967151650640b8819101961d341b88179045a19943c7853c8157019402e806d03fa00440bd86c70d7e486423c805b01ce18c4055849327ce4c34081805304c206461d289d082f707740c8849300ca4c340088bc302f609920c8c06d03fa040c029806501ce050c36a808703c617f40c8848e83c700440f1853c83bb078c0818053002207720f1c06d03fa019402d805d01ce004433a822304e6078c1cd938b0c6202aa0f1c0e70206014c032806d063219d4008822304e60df402e805b03c646f43cf813703fa4c3435580e301d61e2c16780251b5e0424286857f05610886081892500a6004424993e707d2252a10ecfdf0ede38720c8c4f908b505ee1a482210321040e032805d02061b1493686bd0d86038c073821d15da09ca081c17b0cea040c8c18351197e20443ab875106c253620bdc9350d921b0407180eb25ba1e2c03280e70022023c249858b043a09cc137824d158a2acc020831102f50a364e080408113023ca67405385ba019402e85e122ce039c029808903c609ba044c06500ba178424980e700a619d40bf843f011e2b7c36683510f5e170c34b884b29fe022412d87e880a70b7402980650bc2124c5bb801117120a342fb8c1b13c50a36032805d00b6112c6118011171220445bb843f0aca1aac14692fc85bb014c032805d0bc22ddc21f844b18461aac02d80e70b7216fc2fb856502aa09cc146c065261a0174073805b01d650dc21f80e306fa0e944be81690f3e36d409b828d06320ac636d8a2d16260dfc1d4885510a6)) (q (ReplayFast.packedGroup 6 0x19402e8229015a00441f28273012201540bf824504de18fc22e80d7010e2c7c3e1861123d625941a8878f1472133497c821a80ab004400a80ad012209cc032805d0452016c1f2853d1712015402c929b0bfa52541378c67015a00540478a870c7e1174218875b1796147c13c87af099a47cca4584a4812300545ad40559712005405683e516b6016494d85fd292a02440eb805523322a1c11685e30512026c08089b48123086c51c408d833e09ca044c66311510216034802d022a04fa041c66324bd01f6516837f1b9215cc29c8b568067111488a4001800200944648032807f4b640184033984600cc2af8c2307c100ce611803f0a0a133427f801b13b6503c019913b064e34b412984192a424402019c033010601f40e282e92601020e2e786f505d22cd203ed13b2266550c896403f807e24d46ec81311d8614c2019c2970289000601288c9000200cc6778c2307c21c52019cc23007e00cc041808509fe4bf48c386f300f902160198c23013d020e12289968067177c19b40019192009401980011ef2308c7be86f5007e020c1958f7b1bb2076c0bf8f7713da1d042b589310de63d42041c03318460212000c08301121bd46ec8c230b9e00fc01881db04fe0004336809103fe0cec97d8a8902e2202c4b78e7b00d600ac44b88030f8a0234195409189820b6c82640018bd2182404988b3116e00040158807100a085c638820505de0b6c3798f8b04d638c2044cc23006601b41934083806644e4611913b010609ac73c83dd10022334044904b056e076c8994089a27644e473c802b07ba20044668dd9225a134c34580890ffe46743fd880701fe0cec2a88505058e284c177854f1176444c2d393912715022656c91ab209644cc282833a810b1c541268996810709bc036c17300af02b44bb40538cda00c2019c011065500960188033004a0c32028c03708d100960198053004a01060df93f0804b00cc02980250062010418c8051061a00eca0681df25560112028c03300620c34020831900a60094018803b03be014402b832b16c9015e01880250082014c01d879b05c60b8416f82d121ca3bf48598da5205d0106029906f04960102028c31900a1014e33f80311b36015c02990e100da00c48718033019a096412d825d008208bc72a827504e6225c15587fb0ffe0ee44038825233a0ab41228f69257e17a410982c3075a0bbc62b8643152623ba036c0530066438402b8e55019201041178275006241bc2ce82ab21c6251c1724061825e062202bc033004a127a029c0572166014c018802500c23bf4173895880c3015c13990b300a600c401280b312b200dc16b92fb205d015e0298033004a00c402b845d08ae09bc2fa938b0aa20dc4817895905b20b441858efd20de1e3c52a4057a1c6010402b824504d63e64870803105923da202bd0e304d63e6431580311b360104117803320de013c456803505c20b4477e8903205d014e0188d9b008200cc029824526fe41bc51e8dbb00ae09b41cb8aef05c60b8416890e51dfa2d0481740578066013c03090b3016a34b416f812d057e1e0a029c041077200c46cd90e3045e43847b480531f32015c030c95b164d015e019804f004a02d403040539ad6074c410405185260f341e58199063d0106019830d006100ce0328215008201448378033004a00c44ac833503be0b8417182d11dfa439481780370bba12b48ab4041808241bc028c24b0669010619a83190066436c01881df1ed217ac0238041079a0f2c0cc8366808301040ef8f69063236ec1178025006201441958efc80a30b840178a8f036e0a7c4b9403380ca08bc019827521b60094028906f108600d44e58041049203147b4826b157242cc40387fb25c901464ed83348067395401988c921c609d486d83dd0ff6201c55c86751ed100ce018906f047a00cc13a90db066a019402082070ff6201c55c82491ed101062ea90e2804b004419a801100a2014c01294350082071c0288053004a0044032824d26fe1b5c02c80e506be09bc06b85512711014e02080e5006600c4032822f002243846f487ff104a033c13a8b3321c50096008806500a2093494d906f008203940198031045e43846f48801107e07cc02e8025011e4dfc177919925f64fac1988efd0c060a74170834080a30104072803300620194117801121c237a43ff8825038e0094067826f0cea438c22b80d71b36021c7b48b330bd209d419a80930c221bc44b28350808302b400890e100ca016c04780311caa4f7ca4d827323c203b444b868d017a0cd42048059176216e42fc853d07fa09bc87187d7265e1bc44bc402580ca00c498680111b360b4a010c0c3046900560368015004203ac03281fd01c6042436a844b00a2039c00880250082014c6639449059d014e0fe80150042010403280eb01c6042436a8025087e039c0b48755010601741418cb91a92014c02b84cb02920d44146405789664bf2029cbf722cd0106225806500b6017407380eb1bb250da012c015087e01940fe80eb01c6008408486d501ce05a4028817f260a36ec6a488fb00c60822010c05101c603ac00880250e2a00846dd878b166224d2010c0510022009438a801501c603ac01092dd08961e2c2358b31067a0102010c0510022009438a801500ca07f407180eb0042058412d81b100a60102010c0510022) (q (ReplayFast.packedGroup 6 0x2b4032826f010e016c117800300d61a143a0802b005e1c9c6f980511c3101ae03280ad0112532413780870daa03bc31b824504e608bc02a8015293600cc00180cf1e92389c20b802b07ba1dbc1728fe7001f1fec004800f0de22c7c03581768113019411780ad004200cc0018011019e022454a80971f963f2470d8fcd0cd600ac5f286851f8211147e340978042000c0568065045e00cc04b809f1c5a404c33586fd05c9027e04b802100062a540448065045e02b401980cf05c61bdc10288010ffe1ff4466919d0f6a027c715941917ca3fcc222900b02fa078475e8dd92009027e335934a812f00840018011152a0224032822f015a033c80790111c520b8ca0c91c517ca20043ff8ff1119a4674222900924061d0445d8dd90b5645648014021815a02240198015007203ec06185e116ee308c9a88097002201945c493df293614f402d8021086a10cc36a89b5071e4a6c652409780660054032824504de53249ef949b0112308c5bb825701f6025c03792bf0c6e184408686d4813727b41a881af25f9022600180110111025e22b825708b1022600a8b9e81070224139844d216a020c044d0cb00360d72041c44f13b24342033c08f00ce00ec98f8b730106023c033803b009a19fc4dc81570a81020e04780670076093433f8521011e019c01d804d176e333a00cc5e103390006000808902ce020c00083e5003200c41398457006609bc4ad89368033000400c84111cb900660008089012e390413a8019000217c49f8801108fe198c21980771cfa13a417186910569025e0188001061a092c04440838002020c73e80971c8202640444097800200c411e80918a7e28e2041c0831c820b8c00084e92765022620f8e788107000420f89db1cf1000672a80011c0202240a68e41041e020ca164089811239f472a80910dea1be473c820f1c81024673d80011c02022473e88c903e2200c3ed8a7509da33140788e31001a200446687fb10d20e9c73a8e550b4a1d0473b844509ee39a42168944811339540008e010112026472082e1012e02442669348812f03cc73a8b771ca902464648329029a390404c80899cf2395404184191cb9020ea9380030061002e05b818d0016207c17b88e280f7179c2f48f6680e3046c16f82e7005901862ec831480b33c3c16c9038803f0dcc7924003819e023c00a800304ea496c01980ad002248e4032827300ba016c11780fb06fa4afc33182b9235e11fc95e87f50106022433a8289049e108c4938059003e11742b6807107660a8403081430cb901c6855807102b60a5202cc2a910461ff459781c32156278457d802b063a080a00fc0030066005407d8065257e19d4044801124b6007c02c4071a15627741918af680b3005402c90ab142e0c8c4cf4059811e28c200fc003002a00cc05680fb08fe1114331892700ca01748d792bf051219d404487f5257a0ae491c8011003e42ac46789c1052a47c40a181a92605007e0018015006603ec032805d235e4afc14486750fea0044169814306f5000e056827300b21bc40198015015a019402d805d2936004404794c900e219d413780fb2a5e030c001807b099a024400f953d06be26ac8f88435086626b40a187d70c221c2404b84450842106c6cd903121e20b6c577409780660044210807d20aa2b648a4401fa992007a048d1df106208e44c3407b815a00cc02a94c9002a019407d80c32a5e4f7c03d91df1062494c4c382cf0aaa12fc36a407b802a02b4008803300b2532407d952f00d201ec4d680d106bd01ee05680152a5e00cc008808f0b2219741db9351000e4aca038c033011e09f402c8015015a526c032801100e201ec1af84350866093430886d726fd01ee8f888c680e30054a1a953c80b301ec0388059002a02b403280bb00aa00cc0088091066a03ec21a843307a24dd412686110685024600a801100ca00cca4d808f049a09bc9c5863707360da49f5813907d628849bf812280f7005403280bb00f600ca038c015015a019405d8055293619d41378033002a023c035938b06be09f2035c06b0065016600a80ad00ca02ec46480550066526c00886730ce2121c02c8675038609bc5ea9125271601ae1b4835112ca048a02cc015002242ac386805583ee03d40194053802a347201fc21b153100ce0568011002a015401288c90002033c01f8e7b22723c9c65d85cf02fa2f940199134807f004400a8055004a23240678053088a00fc73c8097222500fe00a8055004a014c2228001141223246f487ff233a016401f8e6880b3005402a88c9000200945048de90ffe467441288030f8a17240298445011e033c5f28cbb00e21dbc78a817103fa01ac018806527be526c3368b3318421b5413a86230c22043427b89a080a7004400a805511920004067845900b2014c73b8f2312760f743b78fa30ff61ffc006806b0c6e209c412919d00622ccc61082750b5618449c5904906b20b6415e4053802a015400088c9004a004402c84591412033c6f487ff104a014c1b281fd0c6e021c018806527be526c3368b330daa1a1413a811d0c221e5a029c01500aa00044648025002201645048de90ffa1ed43ff919d10061f142e48039019e23ac02986410d0a169c3118e7d299201bc3048b770bc21bc44da92fc80a700540294059802a033c73c913301f23c9202ac8c9002a) (ReplayFast.packedGroup 6 0x960018055003b00f4012802d099a41dc03380dd04fa3ef43e8836d257e3d5c5c68f8f008200d41358d4501a2418400e85ed017619ec06090788083011c7de403d81b641dc03380a91f7a1f441b6809f1eae117c95f803d1c7609bc9f187fb100e21a43f2906d135a18dc220846d08625334839906b140a4ab4078403d8fa2019c04f92bf1eae0db47de802d099a41dc01a918f089e02cc221906b20e641b407d88150bda196c05d8f8f01821bc41359079149626ca016c02d20ee3ef43e88065007a028c0598041004a19c409c4041806a463c29880f5126900b606d90771c7600b47de827304de1f44032836d007a4f8c3fd87ff10d246740208671004a027c029893520da183c2e6846f00ed01060328fbd0bba41dc5a89409065a468c30785cd20da02a408780770112011c55a8441097a23da016d0791c76036c83b8fbd04e61f44032836d007a01049f187fb0ffe21a48ce80790ce20094029810f20da00b4220827b20e501e671d80db27c61ffc8ce826f04e63ef483b8b512346190c83686af12b602d2023d077004a2bf4338806a80830fd41248f57045e09d4020906b008e17ac55c81b7100e00bc01587fb005a38ec10280b306061a8a02ac0031f7a0ecc83a90770cda08fc41a8055005a00bca0d87fb10061ffc3d987c5233a308496c932f0b4e41b43788443088238ec839817d012a00240338a73049a31d4835809f08be0fec28b92fc80070014001406988a2112c00040438022010c0348b3f0a6101a64ed8068808701a496e80110f46060c2c58a6b1492010c3ae8cb30e421c8c061834d00f20fb41f582470a96032c96389010226143c34780e280f3004496e8225006e2c92034c0110f46519454285308023021435e86c30f4601e43c38781015606ec0e08011286a03e40a7809f08a5004604280790d7a1b0c0e081bb00221b1496e8069046e02f458d8146817b1b0c36283ee80f31b0c36283ef25ba1b1405e807900d20044042878f01ba29f41ba40bd8d8a02fc032407981ca01e436186c523ee03f41f783350d861af43628ae5017a021404f8433021903f63d1878527ce47c407e4085810a1d6c36292dd00d2072c00892dd02290216008853f139a04241c5808513c214fc0084109a5ba1b141bb40858d7a1b0c04287870eb61b1496e81f515ca0d2c08488c9140104261c280850eb607d448786bd0d861e1c3628ae50696042429d810b11922962085c96b24760e62084c0850eb607d435e86c30f0e1b14572834b11921032042c75b0e9e1e3c04287a30799021696e86c50e9e1e8c3c7879104ca0212008c1090f46042c36280110f22001c084810b0f1e4b74362808482171b1435e86c303820272084c6c515c61d44362801125ba0422008c011020504265918a2900d2042c4f440ff91de023a07ec6c3021103e60028716802f005c07f401d8b6203e2009c01d002502ee05d8064805300a407e407d822201f2011c781004503e62e080f882370ebc17c82fb03dd044e28581870a1d043e147801481eb1b840564031a39a00c475d404382ce2b32013c0dd29c9001653080050bbe083c9a48021050e03d4024860f004e1afc021843f27f21202021c0f52692008414380490bbe0014530860f004e1afc10793f90085009e04480ab004d03d60738049061e03d202ec9e1054e0172086d35108b500c61008030809b0b5c762400380060132084cc2b0265041e0018240813b000c04e4077985601da082c00303d1040e00181208203000c19540ff98560a8a07dc0030649037e00180de817f30ac05f40239856008a07ccc2b047503d6001817481e3000c1aa40ef80060412076c0030d2903ae001827081cf000c9ea40e58006210a071cc2b10950116001804481bb000c4e540d7800626da068cc2b1385033e61586e6819b000c95c40cb98561e32063cc2b0ef9030e6158860818330ac23c40bd98564a9a05ac00312b102b66159472815730ac6d540a980064652052cc2b23ad02866158db4813f000c24c4097800607e2047c00312e5022661585c480fb000c4c7406b8006265202ec0031281016e12a87ee80ab000c1de4051822600ce1458411083e3c3a010c0032a4d005600192d08023062c620803b155200ec09e87a50d0634e410a844d1762252a007c35100cd001e06089e915f20c745674003802a001c0018404800f001c03280ad0112532400786d504e6005422c81db048a016ca4d93df006603ec05080c3146e4afc1af865b0c220ff408684f70e71003e056808904de00cc001801504be02a412880fa800f02b41378637010e111400780070112005422280ad29620194a64802104de021c36a8637063209cc02a949b27be00cc0018011073a15440868bf9093603ec2188304802300840568065011209bc122805504d200441414007804202b4032808904de09141398055002a001c1158268802332cc68c4007815a09cc032805b299203740198011000e01741ce839b263601a41f589b500f9003e2228065045e02b401080030022003c80790111c52304c804400f80ca02b404494c9004209bc04386d501de18dc1228273045e015400a949b0066000c06780511e9e38b4809841700560f743b782e5001e3fb2028c021015a0194137808700062a54117805b011e033c0358e2b201650640be8ebd00a20e4c577406b8042)))) (q (q (ReplayFast.packedGroup 6 0x19402a846729ca0dac03c8345005a340203cc0dd00aa539407080a900ca01e401a80e5014206ac3e8861500e901e606e8d0100ab040406e8065001601e44ed807b0116021c02b826b0092013c0098055012302ec047c335069e014a045c3452a05021e080807900f60374184867501520d44137830706d20b5416685bb05824afc9f3852f0a2232ba03dc10100f20374032856b069652fc163836904de00b602b80b3005901e600582ff00c723240318024806f0b7c01b406987620f1200ec8c900ca092c002801d00c706b451c404d809a0b9c1fc404d809a072a023c69b0509010e06780e280830f9401994e500160b642089038806f0b840e5402380c6002a007c2c50017003c18c8023008e010c56e800f006e023c4e6806500162bc4165929f03662a0a005c037001e0c6451e8af30f3201a45088047011e4c1414987ab03920e5c564871d02a6010455f800b150646bc127926f108e1fac04f8ae3152e51945384041806e023c94f83d3185a2a0c02082af041a193c3d3926680d308640074047811e07ac4e64043811e02e401b864d08be003c18c80691592011c6dd8a11147a2bcc08c879900f22afc94f804280f31c740a983ab00f20bec17a8195293101e638e83ab031a027442482f324cd011e047803708be2934152804680d3117c93880438082011a007c065001e01a4021807880d300dc03d808f00d22b4c3d088cb01b250ec98b808b15ba06e40de80b71506021c95f809714ee2b241068273049e2afc1be82b280d3003c021c34b0411008e01189cc801f082400780cd020227341e78022801f0824012841f001e01a403d89cd00ca008c29c87ab15ce1b84a3287172632177435f815904921a94020809280470194117802304ca0244012402380ca01e401180951505008e047803700f62b4c03c854315e2010c03281eb0c9e21745ca87c90f96083440b8857261e0a0492181c7049e0df406983831b52008c973409f86b21cd4508811902a61f4a04ec1e7067101ce26682852786090a004c00900e5002e32780b7053e0ebc08d800a8137013c02b406780ce389204bd1af008d025653b80468013002458d40938012041a046c009298102260048102810f00240824085801229ca040c00901d901f600480ea808b0024022407b8012035a03cc00901fd01de00485ac80eb00240ea407380122b02035c009299d0176004806a806f00245774017819a02cc1398197031e066c00b81270a0e142422d8087018d005e01b80b3002d00de96e86cf0e06019401b91e526ba27bc0348009065a002403e853500b901a6004809c802f023461180090a62037c3a9801680cf001471480f300ce389c26d803b0b9223240a08e1b0042029a033c0090a0600ec26a8b5100d219ac0028e2880ab268c4ed882c80a7002404f40478012037a020c00915c2023a01fc00927d500ee01d8fdf007e00847f5403f80763f7c0028419201d00ee01d803f20260104268935f2009010600480471f9600fc80980410bba28e41198aab1e9900fe01f8fcb008f276c020c41f201d00fe01f8f4d09d21ac201fc41f00ca0924807403d81ee0aec3fd403b9d7a019401d900f007a0084074403d9d7a019401d900f083e3f7a01dc22f049600147e58fdf09d619a200ac03305b229fc818400f835a0092004c065001204f497e800900764c7c10a80350152463c056400980124cc432c803b092e4c7c39e803d00ce091447e813503a2072404080a5002a003c0d2816d0b0e058c97e403d801200ec24b8cd302f10026033800904e60914137932b0076150404d400980120854665803b263e019c05480dd069205ac69c93fd01ce252a004c26f04e6194c00480a901ce536c49994cd06de00b604b863c80131de401d932d036a194c32b8009045e199c016896312560b9405486f116a500b6139877900764cb40da821502022bfc32a9393199600243338d390de2024c20f807a801b383c16c8df08013019c01d80090e6600b401d8667045e00f40068c11228e01cc0158009007e168c0308c231e7205f49b983d70f7e0b64173886920b6020c11380e10792450a01fc02d0076199c117803d001a30448a38537030205f404181011e71003601e802b005a002401d822f0cce085421f9121224a1a141ee86ff224e1fec40187ff0b56308c44287c5233a3c6c321817d0e6a02541e4800d26a2008488d84cd00ea43d201ec03b072a3a24004822f0cce19fc21f8e6f04e6468c08088c1067e381a016c0090076112c33f4009801200ec1178667042a02cc2218a8b005a43bc86f91a311822014066941b1e0500b60048215089e02cc058803b045e00b48a38a3909e213bc26b8f39229a04948a1402d80762a2c00482150886113c333802d2342468c32191211f3e1d1c1358082805b08bc2c988c0801300ec1178667001200b48778e591822437a016c00908ae116c248803b04e6040401684cd007e1d6c49293e709d600ca016c22f1471002601d822f0cce19fc220802d007a09bc31b8087048a2a2c139810115fe010472c90ed1ed63c0c1ee86ff02fa200c2d394190f8a025400481b704ea0a6c4998611134a2b4a020c22f00823ccc2758a38808308bc232403d807619fc2208fdd201208bc139810127d228e2016c03b0cfe11048a390ef045e09cc0808a3909e23ce200bc01727b9) (q (ReplayFast.packedGroup 5 0x37fc2f483db0d26084431493208033382476889851e3a3cbc01e8896800300740038009000600440098005001600c40008e07003e035402e4001800e001400480030022004c00e8023000200ac00c88968003108400040239e4e108479c401d800e00240018011002600e493684cd04ae2ddc002800b11920b6400e843f00461754a0d80251c6a41443ef8117208100963ff919d10064cbc96c8e2f207e150c01440239c6e414c4c281172085007600582d9005e001c00480030022004c12b8005119200542ea941b10061f1400c8e350fbe007c06a88ea80331ffc8ce85d5000e00240018011002600e412b85e1119219b49978c2100de02143788623048a010c1a888c9077205444994015a0b61084826401384ae001400588c9007630d400a8df31d72153c0098eb4802b00e493684cd04ae2ddc00582d900ce3ecc7da81171f5e004e21f807e802300642b580268013000c003800500162324030800926de2fe4557866d010a0914008818505b63a3c0098df504d60b241ef4013801623249f182e50ffe1ab4649401185d620e2004c00700121144223802113fe1fe428785308013001c00180dd0152039c02580491a2616cc35383ef0a1e069c2c5857f015e073a001c003000f002c4648065020200b4011800713b6002411b801100ae09ac1d08049009e004c36784cd147202445b34011800e002411b867513b6008c05483a102aa278c49992bf27ce014c19a4009800e19d44ed802d015200441a88009006a015c0718049009e1e1c0474009800e19d40168351197e276c01181011192002c00e801516e251c4004808108b9005600a80c9011900764ed860700150046003867513b6008c016810101ba002c008803500ae02cc13580c5009e181c03e805100d5004600589db1516232457f82070c0e00442b586f10cea037400e8a39099a2494012932f008214fc0278409257e01aa012c41f140d00764b6932f134d001e011802d0202037400588c9000e039402b80770e02012c027801d0a5a0b44170807314723b12003c00b020200b400383a10772015402d85d5004602a4464806515fe09bc103802500ee278c03489330cda0542012c6f1265e01a42e681590186011c0444007820200b402a8065000e015c1358013025201140314007820200b402a800b00b6008c137800700ee01a4336803f083e009203bc0770355001e032800b002201ec03c861502b21b4c031869b050a001a03cc8c90de2002c02d85d515fe081c03c805480f71bc4005805b0baa232457f820700aa4abc1248079a65e01a202ac00b068e0b441708eaa804700b4080800b0046276c3dd402d81ba) (ReplayFast.packedGroup 3 0x1e00082728007000400582fd1192006c2cf800f034229040e582eb13b6020c20e8aad219d000608080070002000c226800900220014005800d003e10540108058801b232400580070012000c0088001089a003400280130062008c042824504d6108475182c91d2d004e2e788c90016001c004800300220004226800d088e001416c941b002a1ffc336919d04d6468c8d08f88801b001403f8c348003001c0018009002200e4002800b119249b45bb8257099a004c00e8001087e00347038f390fbe153c78d400d8016232400c866d010a0914006889705ca30443fd8ec91e2e221499b400d8b9e37d40068e031c0a))) (q (ReplayFast.packedGroup 2 0x1a006c5dd041601d2002c00b0002003400d82e700122ddc01c800524da095c2668273089a111c018800f1e5a3ce47998f1b0e8e2e742a4805e801f002c000801b05ce108420c80211e1500360048007001a003c04c809b0065003e00480990002002c173809b0e990036000800b006e018a004c0031312) (q (ReplayFast.packedGroup 1 0x1a000c001001600140018071013230ec0038009009a11342108332801300040058005000601c404c841f18750016004800522ae005c077800d01ca) (ReplayFast.packedGroup 0 0x100da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35103 : (runProg 6 (evenMask 217) (s35103,get4 s35103 0) p35103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [40, 53] [30] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h48 h68 h76 h82 h86 h88 h90 h100 h102 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35103 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R Z7553 u88 88),(R u1 Z3 1)⟩,⟨(R u18 Z878 18),(R (R Z5069 u48 48) u112 112),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1810,Z6159,Z1810,Z1810⟩,⟨Z2647,Z6894,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3692,Z7656,(R u65 Z232 65)⟩,⟨Z1153,(R Z5424 u90 90),Z1153,Z1153⟩,⟨Z2028,(R Z6372 u88 88),Z2028,Z2028⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7025 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4036 u48 48) u112 112),Z7781,(R u65 Z441 65)⟩,⟨Z1364,(R (R Z5628 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2172,Z6500,Z2172,Z2172⟩,⟨Z3099,Z7133,Z3099,Z3099⟩⟩,⟨⟨Z691,Z4852,Z691,Z691⟩,⟨Z1503,Z6050,Z1503,Z1503⟩,⟨Z2380,Z6615,Z2380,Z2380⟩,⟨(R u127 Z3254 127),(R Z7386 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R Z7576 u118 118),(R u65 Z28 65)⟩,⟨Z952,(R (R Z5144 u48 48) u112 112),Z952,Z952⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6250,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2699 u100 100),(R Z6951 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u102 Z282 102),Z3747,(R Z7676 u118 118),(R u102 Z282 102)⟩,⟨Z1199,Z5462,Z1199,Z1199⟩,⟨Z2096,Z6402,Z2096,Z2096⟩,⟨(R u113 Z2953 113),Z7070,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z483,(R (R Z4636 u48 48) u112 112),Z7812,Z483⟩,⟨Z1399,(R (R Z5728 u48 48) u112 112),Z1399,Z1399⟩,⟨Z2229,Z6534,Z2229,Z2229⟩,⟨(R u127 Z3151 127),Z7152,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z717,(R Z4918 u76 76),Z717,Z717⟩,⟨(R u86 Z1541 86),Z6078,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2509 49),Z6638,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z7468,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7609,Z88⟩,⟨(R u18 Z985 18),Z5215,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u102 Z1952 102),(R Z6288 u118 118),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6975,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3817,Z7704,(R u79 Z334 79)⟩,⟨Z1274,(R Z5518 u90 90),Z1274,Z1274⟩,⟨Z2125,Z6438,Z2125,Z2125⟩,⟨Z2997,Z7095,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4747 u48 48) u76 76) u112 112),Z7839,(R u79 Z550 79)⟩,⟨Z1416,Z5826,Z1416,Z1416⟩,⟨(R u44 Z2258 44),Z6559,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3194,(R Z7308 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4966 u76 76) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1630,Z6108,Z1630,Z1630⟩,⟨(R u113 Z2534 113),(R Z6665 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z7504 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3635,Z7633,(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R u86 Z1058 86),Z5266,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1978,Z6335,Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z7005,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z383,Z3864,Z7751,Z383⟩,⟨(R u18 Z1302 18),(R Z5567 u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2146,Z6463,Z2146,Z2146⟩,⟨(R u127 Z3050 127),Z7114,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4800,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1467,(R (R Z5863 u48 48) u112 112),Z1467,Z1467⟩,⟨Z2341,Z6587,Z2341,Z2341⟩,⟨(R Z3228 u118 118),Z7340,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6132,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6703 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R Z7530 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R Z7561 u88 88),(R u1 Z8 1)⟩,⟨(R u18 (R Z888 u17 17) 18),Z5100,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1814 u100 100),(R Z6163 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2669,(R Z6899 u118 118),Z2669,Z2669⟩⟩,⟨⟨Z244,Z3701,Z7660,Z244⟩,⟨Z1168,Z5432,Z1168,Z1168⟩,⟨(R u36 Z2037 36),(R Z6378 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2917 49),(R Z7034 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4210,(R Z7792 u118 118),(R u65 Z450 65)⟩,⟨Z1371,(R (R Z5647 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2182,Z6508,Z2182,Z2182⟩,⟨Z3110,Z7137,Z3110,Z3110⟩⟩,⟨⟨Z696,Z4857,Z696,Z696⟩,⟨Z1510,Z6058,Z1510,Z1510⟩,⟨Z2384,Z6620,Z2384,Z2384⟩,⟨(R u127 Z3258 127),Z7415,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,Z7585,(R u1 Z40 1)⟩,⟨Z966,(R (R Z5174 u48 48) u112 112),Z966,Z966⟩,⟨(R Z1893 u38 38),Z6258,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6956 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3765,Z7684,(R u86 Z287 86)⟩,⟨(R Z1203 u22 22),(R (R Z5495 u48 48) u112 112),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2105,Z6410,Z2105,Z2105⟩,⟨Z2961,Z7081,Z2961,Z2961⟩⟩,⟨⟨Z503,(R (R Z4694 u48 48) u112 112),(R Z7817 u118 118),Z503⟩,⟨Z1403,(R (R Z5739 u48 48) u112 112),Z1403,Z1403⟩,⟨(R Z2237 u108 108),Z6539,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),Z7157,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z721,(R Z4926 u76 76),Z721,Z721⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6087,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z6643,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),(R Z7489 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,Z7614,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5224 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1959 102),(R Z6294 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2806,(R Z6980 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3831,Z7714,(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z5528 u48 48) u90 90) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2134,Z6445,Z2134,Z2134⟩,⟨Z3008,Z7099,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z557 79),Z4753,Z7850,(R u79 Z557 79)⟩,⟨Z1429,(R (R Z5834 u48 48) u112 112),Z1429,Z1429⟩,⟨Z2300,(R Z6564 u118 118),Z2300,Z2300⟩,⟨Z3199,(R Z7316 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4972 u76 76) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1648,(R Z6116 u88 88),Z1648,Z1648⟩,⟨(R u49 Z2542 49),Z6670,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,(R Z7509 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3642,Z7642,(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1075,Z5295,Z1075,Z1075⟩,⟨Z2001,(R Z6350 u88 88),Z2001,Z2001⟩,⟨Z2860,Z7009,Z2860,Z2860⟩⟩,⟨⟨Z394,Z3874,(R Z7757 u118 118),Z394⟩,⟨(R u18 Z1306 18),(R Z5574 u90 90),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u44 Z2150 44),Z6470,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3061 127),Z7118,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4809 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1478,(R (R Z5870 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2345,Z6592,Z2345,Z2345⟩,⟨(R u63 Z3235 63),Z7355,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5038 u48 48) u76 76) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1737 u38 38),Z6138,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2598 49),Z6708,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R Z7536 u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3510,(R Z7565 u88 88),(R (R u1 Z18 1) u17 17)⟩,⟨Z935,(R (R (R Z5111 u48 48) u90 90) u112 112),Z935,Z935⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6168,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2684,Z6920,Z2684,Z2684⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3726,Z7666,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5450 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2059 102),(R Z6390 u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2930 49),Z7056,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z460,(R (R Z4354 u48 48) u112 112),Z7799,Z460⟩,⟨Z1389,(R (R Z5659 u48 48) u112 112),Z1389,Z1389⟩,⟨(R Z2186 u108 108),Z6519,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3119,(R Z7143 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z704,Z4891,Z704,Z704⟩,⟨Z1519,Z6064,Z1519,Z1519⟩,⟨(R Z2397 u112 112),Z6625,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3262 127),Z7425,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,Z7594,(R u1 Z44 1)⟩,⟨(R u18 Z971 18),(R (R Z5187 u48 48) u112 112),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u102 Z1899 102),Z6267,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2739 113),Z6964,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3774,Z7688,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1236,(R (R Z5504 u48 48) u112 112),Z1236,Z1236⟩,⟨Z2110,Z6416,Z2110,Z2110⟩,⟨Z2986,(R Z7085 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4714 u48 48) u112 112),Z7822,(R (R Z509 u76 76) u90 90)⟩,⟨Z1407,(R (R Z5748 u48 48) u112 112),Z1407,Z1407⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6544,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3166 127),Z7162,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4935 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6092,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6648 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7494 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,Z7620,(R u65 Z126 65)⟩,⟨Z1038,Z5236,Z1038,Z1038⟩,⟨(R u102 Z1968 102),Z6306,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2826 63),Z6991,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z356,Z3845,Z7727,Z356⟩,⟨(R u18 Z1290 18),(R Z5536 u90 90),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 Z2138 44),Z6452,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3015 u90 90),(R Z7105 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z586 u4 4),Z4765,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5847 u48 48) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2326,Z6570,Z2326,Z2326⟩,⟨Z3210,Z7325,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4977 u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1656 u88 88),Z6122,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2546 49),Z6691,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3403,(R Z7518 u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3661,Z7646,(R u1 Z200 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5304,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2009,(R Z6358 u88 88),Z2009,Z2009⟩,⟨Z2875,(R Z7014 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z414 1),Z3880,Z7767,(R u1 Z414 1)⟩,⟨Z1343,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1343,Z1343⟩,⟨Z2154,(R Z6486 u118 118),Z2154,Z2154⟩,⟨Z3071,Z7122,Z3071,Z3071⟩⟩,⟨⟨Z671,(R Z4815 u90 90),Z671,Z671⟩,⟨Z1482,Z5938,Z1482,Z1482⟩,⟨Z2355,Z6599,Z2355,Z2355⟩,⟨(R u63 Z3244 63),Z7369,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z784 u48 48),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1765,Z6144,Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z6885,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3462,(R Z7543 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,Z7570,(R u65 Z22 65)⟩,⟨Z948,Z5127,Z948,Z948⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6242,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2694 u100 100),(R Z6946 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z275,Z3742,(R Z7671 u118 118),Z275⟩,⟨Z1189,Z5457,Z1189,Z1189⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z6396 u88 88) u118 118),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2943 113),Z7064,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z475,(R (R Z4498 u48 48) u112 112),Z7804,Z475⟩,⟨Z1394,(R (R Z5694 u48 48) u112 112),Z1394,Z1394⟩,⟨(R u44 Z2191 44),(R Z6526 u118 118),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3123 u108 108),Z7148,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z710,(R (R Z4900 u48 48) u112 112),Z710,Z710⟩,⟨Z1530,Z6071,Z1530,Z1530⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6629,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z7446,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3575,Z7602,(R u68 (R u65 Z65 65) 68)⟩,⟨Z977,(R Z5208 u90 90),Z977,Z977⟩,⟨(R u102 Z1906 102),Z6282,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2750 u118 118),Z6970,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,Z7698,(R u15 Z309 15)⟩,⟨(R Z1257 u17 17),(R Z5510 u90 90),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2116,Z6423,Z2116,Z2116⟩,⟨Z2990,(R Z7091 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4737 u76 76) u90 90),(R Z7830 u118 118),(R u15 Z518 15)⟩,⟨Z1411,Z5818,Z1411,Z1411⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6554,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3185,(R Z7170 u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z732 15),(R Z4958 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,Z6098,Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6659,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R (R Z7499 u88 88) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7629,(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),(R (R Z5254 u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6314,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u127 Z2841 127),Z6998,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z376 u4 4),Z3854,Z7731,(R Z376 u4 4)⟩,⟨(R u18 Z1296 18),(R Z5541 u90 90),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2142,Z6458,Z2142,Z2142⟩,⟨(R u63 Z3036 63),Z7109,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4773,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1447,(R (R Z5857 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2331,Z6575,Z2331,Z2331⟩,⟨Z3219,Z7334,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z752 79),(R Z4988 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6127,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6696 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3417,(R Z7524 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3670,Z7651,(R u65 Z221 65)⟩,⟨Z1135,Z5312,Z1135,Z1135⟩,⟨Z2022,(R Z6364 u88 88),Z2022,Z2022⟩,⟨Z2902,Z7019,Z2902,Z2902⟩⟩,⟨⟨Z429,Z3884,Z7776,Z429⟩,⟨Z1350,Z5601,Z1350,Z1350⟩,⟨Z2168,Z6492,Z2168,Z2168⟩,⟨(R u44 Z3087 44),Z7127,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z686,Z4827,Z686,Z686⟩,⟨Z1497,Z6040,Z1497,Z1497⟩,⟨(R (R Z2370 u38 38) u48 48),Z6604,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3250 127),Z7380,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5051 u48 48) u76 76) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1783,Z6154,Z1783,Z1783⟩,⟨(R u113 Z2634 113),Z6890,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3472,(R Z7548 u88 88),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R Z7554 u88 88),(R u1 Z4 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z5091,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1811,Z6160,Z1811,Z1811⟩,⟨(R u36 Z2664 36),Z6895,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3694,Z7657,(R u65 Z237 65)⟩,⟨Z1154,(R (R (R Z5427 u48 48) u90 90) u112 112),Z1154,Z1154⟩,⟨Z2029,(R Z6374 u88 88),Z2029,Z2029⟩,⟨(R Z2910 u88 88),Z7026,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4106 u48 48) u76 76) u112 112),Z7783,(R u65 Z446 65)⟩,⟨Z1366,(R (R Z5634 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2179,Z6502,Z2179,Z2179⟩,⟨Z3101,Z7134,Z3101,Z3101⟩⟩,⟨⟨Z692,Z4853,Z692,Z692⟩,⟨Z1504,Z6052,Z1504,Z1504⟩,⟨Z2381,Z6616,Z2381,Z2381⟩,⟨(R u127 Z3255 127),Z7394,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7577,(R u65 Z31 65)⟩,⟨Z961,Z5145,Z961,Z961⟩,⟨Z1871,Z6254,Z1871,Z1871⟩,⟨Z2700,(R Z6952 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3749,Z7677,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1200,(R (R Z5484 u48 48) u112 112),Z1200,Z1200⟩,⟨Z2099,Z6404,Z2099,Z2099⟩,⟨(R u113 Z2955 113),Z7075,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z484,(R (R Z4658 u48 48) u112 112),Z7814,Z484⟩,⟨Z1400,(R (R Z5734 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2230,Z6535,Z2230,Z2230⟩,⟨(R u127 Z3152 127),Z7154,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z718,(R Z4922 u76 76),Z718,Z718⟩,⟨(R u86 Z1546 86),Z6079,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2510 49),Z6639,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),Z7470,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R Z7610 u118 118),(R u1 Z101 1)⟩,⟨(R Z995 u4 4),(R (R Z5218 u48 48) u112 112),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R u102 Z1954 102),Z6290,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6976,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3823,Z7705,(R u79 Z335 79)⟩,⟨Z1277,(R Z5519 u90 90),Z1277,Z1277⟩,⟨Z2130,Z6440,Z2130,Z2130⟩,⟨Z3002,Z7096,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z551 79),(R Z4748 u76 76),(R Z7840 u118 118),(R u79 Z551 79)⟩,⟨Z1420,(R (R Z5828 u48 48) u112 112),Z1420,Z1420⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6560,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3195,(R Z7310 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4967 u76 76) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1631,Z6110,Z1631,Z1631⟩,⟨(R u113 Z2538 113),(R Z6666 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3376,(R Z7505 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3637,Z7635,(R (R u68 Z190 68) u100 100)⟩,⟨(R u86 Z1059 86),(R (R Z5288 u48 48) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1983,Z6336,Z1983,Z1983⟩,⟨(R u127 Z2852 127),Z7006,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u68 Z386 68),Z3866,(R Z7752 u118 118),(R u68 Z386 68)⟩,⟨(R u18 Z1303 18),(R (R (R Z5568 u48 48) u90 90) u112 112),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u44 Z2147 44),Z6464,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3051 127),Z7115,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4802,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1469,(R (R Z5864 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2342,Z6588,Z2342,Z2342⟩,⟨(R Z3229 u118 118),Z7346,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z758,(R Z5009 u76 76),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6135,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6704 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3437,(R Z7532 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R (R Z7562 u88 88) u118 118),(R u1 Z9 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z5103 u90 90),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z1815 u100 100),(R Z6164 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2678,Z6900,Z2678,Z2678⟩⟩,⟨⟨Z247,Z3703,Z7661,Z247⟩,⟨(R Z1176 u88 88),(R (R Z5439 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2040,(R Z6380 u88 88),Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R Z7036 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4238 u48 48) u112 112),Z7793,(R u65 Z452 65)⟩,⟨Z1375,(R (R Z5648 u48 48) u112 112),Z1375,Z1375⟩,⟨(R Z2183 u108 108),Z6510,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3112,Z7138,Z3112,Z3112⟩⟩,⟨⟨Z697,(R (R Z4879 u48 48) u112 112),Z697,Z697⟩,⟨Z1512,Z6060,Z1512,Z1512⟩,⟨(R u102 Z2391 102),(R Z6622 u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3259 127),Z7416,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3559,Z7587,(R u18 (R u1 Z41 1) 18)⟩,⟨Z967,Z5175,Z967,Z967⟩,⟨(R Z1894 u38 38),Z6260,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z6957 u88 88) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3769,(R Z7685 u118 118),(R u102 Z288 102)⟩,⟨(R Z1204 u22 22),Z5496,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2107,Z6411,Z2107,Z2107⟩,⟨Z2965,(R Z7082 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4696 u48 48) u112 112),Z7819,(R (R Z506 u76 76) u90 90)⟩,⟨Z1404,Z5740,Z1404,Z1404⟩,⟨(R Z2238 u108 108),Z6540,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),Z7159,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z722,(R Z4930 u76 76),Z722,Z722⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6088,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z6644,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),(R Z7491 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3601,Z7615,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5228 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1961 102),Z6298,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u63 Z2811 63),Z6981,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,Z7715,(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),(R Z5529 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2135,Z6446,Z2135,Z2135⟩,⟨Z3012,Z7100,Z3012,Z3012⟩⟩,⟨⟨(R Z562 u76 76),(R Z4754 u90 90),(R Z7851 u118 118),(R Z562 u76 76)⟩,⟨Z1438,Z5836,Z1438,Z1438⟩,⟨Z2318,Z6566,Z2318,Z2318⟩,⟨Z3200,(R Z7317 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4973 u76 76) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1653 u88 88),Z6118,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2543 49),Z6671,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R (R Z7510 u88 88) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z194,Z3644,Z7643,Z194⟩,⟨(R u86 Z1110 86),(R (R Z5299 u48 48) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2002,(R Z6352 u88 88),Z2002,Z2002⟩,⟨Z2871,Z7010,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z397 68),Z3875,Z7758,(R u68 Z397 68)⟩,⟨(R u18 Z1308 18),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u44 Z2151 44),Z6472,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3062 127),Z7119,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4810,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1479,(R (R Z5871 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2347,(R Z6594 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z7359,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z5039 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1755 102),Z6139,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2610 49),(R Z6710 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R (R Z7537 u88 88) u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R (R Z7566 u88 88) u118 118),(R u65 Z19 65)⟩,⟨(R Z939 u17 17),(R Z5112 u90 90),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u36 Z1821 36),Z6234,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2686,Z6926,Z2686,Z2686⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3735,Z7667,(R (R Z271 u22 22) u38 38)⟩,⟨Z1181,Z5451,Z1181,Z1181⟩,⟨(R u102 Z2060 102),(R Z6391 u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2932 49),Z7057,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z471,(R (R Z4356 u48 48) u112 112),Z7800,Z471⟩,⟨Z1390,Z5662,Z1390,Z1390⟩,⟨Z2187,Z6520,Z2187,Z2187⟩,⟨(R Z3120 u108 108),Z7144,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z707,(R (R Z4894 u48 48) u112 112),Z707,Z707⟩,⟨(R Z1522 u22 22),Z6067,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2401,Z6626,Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z7426,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3566,(R Z7595 u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z972 18),(R (R Z5188 u48 48) u112 112),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u102 Z1900 102),Z6270,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2743 113),Z6967,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3793,Z7690,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1241,(R (R Z5505 u48 48) u112 112),Z1241,Z1241⟩,⟨Z2112,Z6418,Z2112,Z2112⟩,⟨Z2987,(R Z7086 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4716 u48 48) u112 112),Z7827,(R Z510 u90 90)⟩,⟨Z1408,(R (R Z5749 u48 48) u112 112),Z1408,Z1408⟩,⟨(R u44 Z2245 44),Z6546,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3175,Z7167,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4952 u76 76) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6094 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6650,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R Z7495 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R Z7621 u118 118),(R u65 Z127 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5240,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6310,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z2834 127),Z6992,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z367,Z3847,(R Z7728 u118 118),Z367⟩,⟨Z1291,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1291,Z1291⟩,⟨(R u44 Z2139 44),Z6454,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3016 u90 90),Z7106,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4767,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5848 u48 48) u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2327,Z6571,Z2327,Z2327⟩,⟨Z3213,Z7331,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z749 79),(R Z4980 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1657 u88 88),Z6123,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2547 49),Z6692,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3405,(R Z7519 u88 88),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3663,Z7648,(R u1 Z201 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z5307 u48 48) u112 112),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2010,(R Z6360 u88 88),Z2010,Z2010⟩,⟨Z2878,Z7015,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R Z7768 u118 118),(R u1 Z415 1)⟩,⟨Z1344,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1344,Z1344⟩,⟨Z2155,(R Z6488 u118 118),Z2155,Z2155⟩,⟨Z3080,Z7124,Z3080,Z3080⟩⟩,⟨⟨Z676,(R (R (R Z4822 u48 48) u90 90) u112 112),Z676,Z676⟩,⟨Z1490,Z6030,Z1490,Z1490⟩,⟨Z2358,Z6600,Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z7376,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1770 36),Z6146,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2624 113),(R Z6887 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3463,(R (R Z7544 u88 88) u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z7571,(R u65 Z24 65)⟩,⟨Z949,(R (R Z5134 u48 48) u112 112),Z949,Z949⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6244,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R Z2696 u100 100),(R Z6947 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u86 Z276 86),Z3743,Z7672,(R u86 Z276 86)⟩,⟨Z1190,Z5458,Z1190,Z1190⟩,⟨Z2083,(R Z6398 u88 88),Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R Z7066 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z478,(R (R Z4538 u48 48) u112 112),Z7805,Z478⟩,⟨Z1395,(R (R Z5702 u48 48) u112 112),Z1395,Z1395⟩,⟨(R u44 Z2197 44),(R Z6527 u118 118),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3127 63),Z7149,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z714,Z4901,Z714,Z714⟩,⟨(R u86 Z1534 86),Z6075,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6630,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z7460,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z7604,(R u65 Z66 65)⟩,⟨Z979,Z5209,Z979,Z979⟩,⟨Z1911,Z6284,Z1911,Z1911⟩,⟨Z2755,Z6972,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z320 15),Z3813,Z7701,(R u15 Z320 15)⟩,⟨(R Z1259 u17 17),(R Z5514 u90 90),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2119,Z6428,Z2119,Z2119⟩,⟨Z2991,(R Z7092 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z519 15),(R Z4738 u76 76),Z7831,(R u15 Z519 15)⟩,⟨Z1412,(R (R Z5819 u48 48) u112 112),Z1412,Z1412⟩,⟨(R u44 Z2252 44),Z6555,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3188,Z7171,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1623,Z6099,Z1623,Z1623⟩,⟨(R u113 Z2531 113),Z6660,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7500 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3619,(R Z7630 u118 118),(R u68 Z173 68)⟩,⟨(R u86 Z1052 86),Z5261,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6316,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2846 127),Z7000,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z378 u4 4),Z3858,Z7734,(R Z378 u4 4)⟩,⟨(R u18 Z1297 18),(R Z5561 u90 90),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2143,Z6459,Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z7110,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4780 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,(R (R Z5858 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2338,Z6576,Z2338,Z2338⟩,⟨Z3222,Z7335,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z753 79),(R Z4989 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6128,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6699,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3418,(R Z7527 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3686,Z7652,(R u65 Z225 65)⟩,⟨Z1136,(R Z5418 u90 90),Z1136,Z1136⟩,⟨Z2024,(R Z6366 u88 88),Z2024,Z2024⟩,⟨(R Z2906 u118 118),(R Z7020 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,Z7778,(R u65 Z434 65)⟩,⟨Z1351,(R (R Z5604 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2169,Z6494,Z2169,Z2169⟩,⟨Z3089,Z7128,Z3089,Z3089⟩⟩,⟨⟨Z688,Z4835,Z688,Z688⟩,⟨Z1499,Z6042,Z1499,Z1499⟩,⟨(R (R Z2372 u38 38) u48 48),Z6607,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3251 127),(R Z7381 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,Z6155,Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6891,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R Z7549 u88 88),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R (R Z7555 u88 88) u118 118),(R u1 Z5 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z5098 u48 48) u112 112),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R Z1812 u100 100),(R Z6161 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2666 36),Z6897,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3697,(R Z7658 u118 118),(R u65 Z238 65)⟩,⟨Z1155,(R Z5428 u90 90),Z1155,Z1155⟩,⟨Z2030,(R Z6375 u88 88),Z2030,Z2030⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7032 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7785 u118 118),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z5639 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2180,Z6503,Z2180,Z2180⟩,⟨Z3106,(R Z7135 u118 118),Z3106,Z3106⟩⟩,⟨⟨Z694,(R (R Z4855 u48 48) u112 112),Z694,Z694⟩,⟨Z1506,Z6054,Z1506,Z1506⟩,⟨(R u102 Z2382 102),Z6618,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3256 127),(R Z7401 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,Z7578,(R u65 Z34 65)⟩,⟨Z964,Z5147,Z964,Z964⟩,⟨Z1885,Z6255,Z1885,Z1885⟩,⟨(R u49 Z2701 49),(R Z6953 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z284,Z3756,Z7682,Z284⟩,⟨Z1201,(R (R Z5490 u48 48) u112 112),Z1201,Z1201⟩,⟨Z2102,Z6406,Z2102,Z2102⟩,⟨(R u113 Z2956 113),Z7078,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z485,(R (R Z4678 u48 48) u112 112),(R Z7815 u118 118),Z485⟩,⟨Z1401,Z5735,Z1401,Z1401⟩,⟨Z2235,Z6536,Z2235,Z2235⟩,⟨(R u127 Z3153 127),Z7155,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z719,(R (R Z4923 u76 76) u90 90),Z719,Z719⟩,⟨(R Z1549 u90 90),Z6080,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2511 49),Z6640,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z7472 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3593,Z7611,(R u1 Z103 1)⟩,⟨(R u68 Z1004 68),Z5219,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1955 102),Z6291,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6978,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,Z7708,(R u79 Z340 79)⟩,⟨Z1280,(R Z5521 u90 90),Z1280,Z1280⟩,⟨Z2131,(R Z6442 u118 118),Z2131,Z2131⟩,⟨Z3003,Z7097,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z555 79),(R Z4749 u76 76),(R Z7842 u118 118),(R u79 Z555 79)⟩,⟨Z1425,(R (R Z5832 u48 48) u112 112),Z1425,Z1425⟩,⟨(R (R u44 Z2265 44) u48 48),(R Z6562 u118 118),(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨Z3196,(R Z7311 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4968 u76 76) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1644,(R Z6114 u88 88),Z1644,Z1644⟩,⟨(R u113 Z2540 113),(R Z6667 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,(R Z7506 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3639,Z7636,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1064,Z5290,Z1064,Z1064⟩,⟨Z1989,Z6338,Z1989,Z1989⟩,⟨Z2855,(R Z7007 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u68 Z390 68),Z3868,Z7753,(R u68 Z390 68)⟩,⟨Z1304,(R Z5569 u90 90),Z1304,Z1304⟩,⟨(R u44 Z2148 44),Z6467,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3056 127),(R Z7116 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4806,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1470,(R (R Z5865 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2343,Z6590,Z2343,Z2343⟩,⟨(R u63 Z3232 63),Z7350,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z5010 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,Z6136,Z1712,Z1712⟩,⟨Z2594,Z6706,Z2594,Z2594⟩,⟨Z3451,(R Z7533 u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R Z7563 u88 88),(R u1 Z12 1)⟩,⟨Z917,(R Z5104 u90 90),Z917,Z917⟩,⟨Z1817,Z6166,Z1817,Z1817⟩,⟨Z2680,(R Z6918 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R Z268 u22 22),Z3704,Z7663,(R Z268 u22 22)⟩,⟨(R Z1177 u88 88),Z5440,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2049 36),(R Z6386 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2921 49),(R Z7054 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z4242,(R Z7796 u118 118),Z455⟩,⟨Z1381,(R (R Z5649 u48 48) u112 112),Z1381,Z1381⟩,⟨(R Z2184 u108 108),Z6512,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3115,Z7141,Z3115,Z3115⟩⟩,⟨⟨Z702,(R (R Z4885 u48 48) u112 112),Z702,Z702⟩,⟨Z1513,Z6062,Z1513,Z1513⟩,⟨(R u102 Z2392 102),(R Z6623 u118 118),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3260 127),Z7422,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,Z7588,(R u1 Z42 1)⟩,⟨Z969,(R (R Z5179 u48 48) u112 112),Z969,Z969⟩,⟨(R Z1896 u38 38),Z6262,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6958 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3771,Z7686,(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1205 u22 22),(R (R Z5499 u48 48) u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2108,Z6412,Z2108,Z2108⟩,⟨Z2978,(R Z7083 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4710 u48 48) u112 112),Z7820,(R Z507 u76 76)⟩,⟨Z1405,(R (R Z5743 u48 48) u112 112),Z1405,Z1405⟩,⟨(R Z2240 u108 108),Z6542,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),Z7160,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z723,(R (R (R Z4933 u48 48) u76 76) u112 112),Z723,Z723⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6090,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6646 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3299 127),(R Z7492 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3602,(R Z7616 u118 118),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5231 u48 48) u90 90) u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1963 102),Z6300,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2814 63),Z6985,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3835,(R Z7716 u118 118),(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),(R Z5531 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2136,Z6447,Z2136,Z2136⟩,⟨(R Z3013 u90 90),Z7101,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u44 Z581 44),Z4757,(R Z7852 u118 118),(R u44 Z581 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5839 u48 48) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2319,Z6567,Z2319,Z2319⟩,⟨Z3203,(R (R Z7318 u88 88) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1654 u88 88),Z6119,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2544 49),Z6672,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R Z7511 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3645,Z7644,(R u1 Z195 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5301,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2004,(R Z6354 u88 88),Z2004,Z2004⟩,⟨Z2872,Z7012,Z2872,Z2872⟩⟩,⟨⟨(R Z403 u88 88),Z3878,Z7763,(R Z403 u88 88)⟩,⟨Z1311,(R Z5578 u90 90),Z1311,Z1311⟩,⟨(R u44 Z2152 44),Z6482,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3063 127),Z7120,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4811,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1480,Z5883,Z1480,Z1480⟩,⟨Z2348,(R Z6595 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3239 63),Z7363,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z5040 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1756 102),Z6140,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2621 113),(R Z6711 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,(R Z7538 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z7567,(R u65 Z20 65)⟩,⟨(R Z940 u17 17),(R Z5114 u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6238 u88 88),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2688,Z6928,Z2688,Z2688⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3737,Z7669,(R (R Z272 u22 22) u38 38)⟩,⟨Z1187,Z5452,Z1187,Z1187⟩,⟨Z2066,(R (R Z6394 u88 88) u118 118),Z2066,Z2066⟩,⟨Z2935,Z7060,Z2935,Z2935⟩⟩,⟨⟨Z472,(R (R (R Z4406 u48 48) u90 90) u112 112),(R Z7801 u118 118),Z472⟩,⟨Z1392,(R (R Z5683 u48 48) u112 112),Z1392,Z1392⟩,⟨(R Z2188 u108 108),Z6523,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3121 u108 108),Z7145,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z708,(R (R Z4898 u48 48) u112 112),Z708,Z708⟩,⟨(R Z1525 u22 22),Z6068,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6627,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,Z7427,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3572,Z7596,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u18 Z974 18),(R (R Z5189 u48 48) u112 112),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u102 Z1901 102),Z6272,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2744 113),Z6968,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3794,Z7694,Z300⟩,⟨Z1248,Z5506,Z1248,Z1248⟩,⟨Z2113,Z6420,Z2113,Z2113⟩,⟨Z2988,(R Z7087 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4733 u76 76),(R Z7828 u118 118),(R (R Z511 u76 76) u90 90)⟩,⟨Z1409,Z5750,Z1409,Z1409⟩,⟨(R u44 Z2246 44),Z6547,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3177,(R Z7168 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),(R Z4953 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6095 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6651,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7497 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,Z7627,(R u65 Z128 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5243 u48 48) u112 112),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u102 Z1972 102),Z6311,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z2837 127),Z6994,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z369,Z3848,Z7729,Z369⟩,⟨Z1292,(R Z5539 u90 90),Z1292,Z1292⟩,⟨(R u44 Z2140 44),Z6455,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3017 u90 90),Z7107,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4769,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1445 u76 76),(R (R Z5849 u48 48) u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2328,Z6572,Z2328,Z2328⟩,⟨Z3215,Z7332,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z750 79),(R Z4984 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6124,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6694 u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3412,(R (R Z7520 u88 88) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3665,Z7649,(R u1 Z211 1)⟩,⟨Z1129,(R (R Z5308 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2015,(R Z6362 u88 88),Z2015,Z2015⟩,⟨Z2884,Z7016,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z424 1),Z3882,Z7773,(R u1 Z424 1)⟩,⟨Z1345,(R Z5585 u90 90),Z1345,Z1345⟩,⟨Z2156,Z6490,Z2156,Z2156⟩,⟨(R u44 Z3085 44),Z7125,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z680,(R Z4823 u90 90),Z680,Z680⟩,⟨Z1493,Z6031,Z1493,Z1493⟩,⟨Z2367,Z6602,Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z7377,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z5049 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1771 36),Z6147,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2632 113),Z6888,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R Z7545 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7574,(R u65 Z25 65)⟩,⟨Z950,Z5135,Z950,Z950⟩,⟨(R u36 Z1830 36),Z6246,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2697 u100 100),(R Z6949 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u102 Z277 102),Z3745,Z7674,(R u102 Z277 102)⟩,⟨Z1191,(R (R Z5460 u48 48) u112 112),Z1191,Z1191⟩,⟨Z2084,(R Z6399 u88 88),Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z7067,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z481,Z4542,(R Z7806 u118 118),Z481⟩,⟨Z1397,(R (R Z5703 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2203,Z6530,Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R Z7150 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,(R Z4913 u76 76),Z715,Z715⟩,⟨(R u86 Z1535 86),Z6076,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6631,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z7461,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,Z7605,(R u65 Z68 65)⟩,⟨(R u18 Z981 18),Z5210,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1923,(R Z6286 u118 118),Z1923,Z1923⟩,⟨(R Z2774 u38 38),Z6973,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3814,Z7702,(R u79 Z328 79)⟩,⟨(R Z1260 u17 17),(R Z5515 u90 90),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2121,Z6435,Z2121,Z2121⟩,⟨Z2992,(R (R Z7093 u88 88) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z525 15),(R Z4739 u76 76),(R Z7832 u118 118),(R u15 Z525 15)⟩,⟨Z1413,Z5821,Z1413,Z1413⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6556,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3189,(R Z7172 u118 118),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z735 15),(R Z4963 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1625,Z6100,Z1625,Z1625⟩,⟨(R u113 Z2532 113),Z6663,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R Z7502 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3620,Z7631,(R u68 Z179 68)⟩,⟨(R u86 Z1053 86),(R (R Z5264 u48 48) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6323,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u127 Z2847 127),Z7002,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z379 u4 4),Z3860,Z7738,(R Z379 u4 4)⟩,⟨Z1298,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1298,Z1298⟩,⟨Z2144,Z6460,Z2144,Z2144⟩,⟨(R u127 Z3045 127),Z7111,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4781,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1464,(R (R Z5859 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2339,Z6579,Z2339,Z2339⟩,⟨(R Z3224 u118 118),Z7336,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6130,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z6700,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,(R Z7528 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3688,Z7653,(R u65 Z226 65)⟩,⟨Z1141,(R Z5419 u90 90),Z1141,Z1141⟩,⟨Z2025,(R Z6368 u88 88),Z2025,Z2025⟩,⟨(R (R Z2907 u88 88) u118 118),Z7021,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,Z7779,(R u65 Z437 65)⟩,⟨Z1355,Z5605,Z1355,Z1355⟩,⟨Z2170,Z6495,Z2170,Z2170⟩,⟨(R u44 Z3091 44),Z7130,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z689,Z4836,Z689,Z689⟩,⟨Z1500,(R Z6046 u88 88),Z1500,Z1500⟩,⟨(R Z2373 u38 38),Z6608,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3252 127),Z7382,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z6156,Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6892,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,(R (R Z7550 u88 88) u118 118),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R Z7556 u88 88),(R u1 Z7 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z5099,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1813 u100 100),(R Z6162 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2667 36),Z6898,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3699,Z7659,(R u65 Z239 65)⟩,⟨Z1167,(R Z5430 u90 90),Z1167,Z1167⟩,⟨(R u36 Z2036 36),(R Z6376 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2912,Z7033,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z4194,Z7786,(R u65 Z449 65)⟩,⟨Z1370,(R (R Z5643 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2181,Z6507,Z2181,Z2181⟩,⟨Z3108,Z7136,Z3108,Z3108⟩⟩,⟨⟨Z695,Z4856,Z695,Z695⟩,⟨Z1507,Z6056,Z1507,Z1507⟩,⟨(R u102 Z2383 102),Z6619,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3257 127),(R Z7404 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3553,Z7581,Z35⟩,⟨Z965,(R (R Z5168 u48 48) u112 112),Z965,Z965⟩,⟨(R Z1892 u38 38),Z6256,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6955 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3763,(R Z7683 u118 118),(R u86 Z285 86)⟩,⟨Z1202,Z5491,Z1202,Z1202⟩,⟨Z2104,Z6408,Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R Z7080 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z492,(R (R Z4680 u48 48) u112 112),Z7816,Z492⟩,⟨Z1402,Z5736,Z1402,Z1402⟩,⟨(R Z2236 u108 108),Z6538,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7156 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z720,(R Z4924 u76 76),Z720,Z720⟩,⟨Z1553,Z6086,Z1553,Z1553⟩,⟨(R u49 Z2514 49),Z6642,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),Z7473,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,Z7612,(R u1 Z104 1)⟩,⟨Z1005,(R Z5222 u90 90),Z1005,Z1005⟩,⟨(R u102 Z1957 102),Z6292,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6979,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7712,(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),(R Z5525 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2133,(R Z6444 u118 118),Z2133,Z2133⟩,⟨Z3005,Z7098,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z556 79),(R Z4750 u76 76),(R Z7849 u118 118),(R u79 Z556 79)⟩,⟨Z1427,(R (R Z5833 u48 48) u112 112),Z1427,Z1427⟩,⟨Z2295,(R Z6563 u118 118),Z2295,Z2295⟩,⟨Z3197,(R Z7313 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4971 u76 76) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1645,(R Z6115 u88 88),Z1645,Z1645⟩,⟨Z2541,(R Z6668 u118 118),Z2541,Z2541⟩,⟨Z3380,(R Z7508 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3641,Z7640,(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1065,(R (R Z5294 u48 48) u112 112),Z1065,Z1065⟩,⟨Z1990,Z6348,Z1990,Z1990⟩,⟨Z2859,Z7008,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z392 68),Z3873,Z7755,(R u68 Z392 68)⟩,⟨(R u18 Z1305 18),(R (R (R Z5573 u48 48) u90 90) u112 112),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u44 Z2149 44),Z6468,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3057 127),Z7117,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4807,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1471,(R (R Z5869 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2344,Z6591,Z2344,Z2344⟩,⟨(R u63 Z3233 63),Z7353,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1726 36),Z6137,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2597 49),Z6707,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,(R Z7535 u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,(R (R Z7564 u88 88) u118 118),(R u1 Z14 1)⟩,⟨Z922,(R Z5108 u90 90),Z922,Z922⟩,⟨(R u36 Z1819 36),Z6167,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2682,Z6919,Z2682,Z2682⟩⟩,⟨⟨(R Z269 u38 38),Z3706,(R Z7665 u118 118),(R Z269 u38 38)⟩,⟨(R Z1179 u88 88),Z5441,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6388 u88 88),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u49 Z2927 49),Z7055,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z4327,Z7797,Z459⟩,⟨Z1388,Z5650,Z1388,Z1388⟩,⟨(R Z2185 u108 108),Z6518,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3118 u108 108),Z7142,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z703,(R (R Z4890 u48 48) u112 112),Z703,Z703⟩,⟨Z1516,Z6063,Z1516,Z1516⟩,⟨(R u102 Z2394 102),(R Z6624 u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3261 127),Z7424,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3563,Z7590,(R u18 (R u1 Z43 1) 18)⟩,⟨Z970,(R (R Z5183 u48 48) u112 112),Z970,Z970⟩,⟨Z1897,Z6264,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6963,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3773,(R Z7687 u118 118),(R u102 Z291 102)⟩,⟨Z1235,(R (R Z5503 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2109,Z6414,Z2109,Z2109⟩,⟨Z2984,(R Z7084 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4712 u48 48) u112 112),(R Z7821 u118 118),(R (R Z508 u76 76) u90 90)⟩,⟨Z1406,(R (R Z5747 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2241,Z6543,Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R Z7161 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4934 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6091,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6647 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u112 112),(R Z7493 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,Z7617,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z5232 u90 90),Z1023,Z1023⟩,⟨(R u102 Z1965 102),Z6302,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2815 63),Z6988,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3842,Z7717,Z353⟩,⟨Z1287,(R Z5535 u90 90),Z1287,Z1287⟩,⟨(R u44 Z2137 44),Z6448,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3014 u90 90),Z7104,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4764 u48 48) u112 112),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1442 u90 90),(R (R Z5843 u48 48) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2321,Z6568,Z2321,Z2321⟩,⟨Z3209,(R Z7319 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4976 u76 76) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1655,Z6120,Z1655,Z1655⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6690,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3399,(R Z7515 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3651,Z7645,(R u1 Z199 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z5303 u48 48) u112 112),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2006,(R Z6356 u88 88),Z2006,Z2006⟩,⟨Z2874,Z7013,Z2874,Z2874⟩⟩,⟨⟨Z406,Z3879,(R Z7766 u118 118),Z406⟩,⟨Z1341,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1341,Z1341⟩,⟨Z2153,Z6484,Z2153,Z2153⟩,⟨Z3068,Z7121,Z3068,Z3068⟩⟩,⟨⟨Z669,(R Z4813 u90 90),Z669,Z669⟩,⟨Z1481,Z5915,Z1481,Z1481⟩,⟨Z2354,(R Z6596 u118 118),Z2354,Z2354⟩,⟨(R u63 Z3242 63),Z7367,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z5041 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1762 u100 100),Z6143,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2622 113),(R Z6712 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,(R Z7539 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7568,(R u65 Z21 65)⟩,⟨(R Z941 u17 17),(R (R Z5123 u48 48) u112 112),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u36 Z1824 36),(R Z6240 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2691,Z6934,Z2691,Z2691⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3739,Z7670,(R (R Z273 u22 22) u38 38)⟩,⟨Z1188,Z5453,Z1188,Z1188⟩,⟨(R u102 Z2072 102),(R (R Z6395 u88 88) u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2940 113),Z7061,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z473,(R (R Z4454 u48 48) u112 112),Z7802,Z473⟩,⟨Z1393,(R (R Z5689 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,⟨(R Z3122 u108 108),Z7146,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z709,(R (R Z4899 u48 48) u112 112),Z709,Z709⟩,⟨(R u86 Z1528 86),Z6070,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6628,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z7433,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3574,Z7598,(R u68 (R u65 Z63 65) 68)⟩,⟨Z975,Z5191,Z975,Z975⟩,⟨(R u102 Z1905 102),Z6280,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2745 113),(R Z6969 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,Z7696,(R u15 Z308 15)⟩,⟨(R Z1256 u17 17),Z5508,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2115,Z6422,Z2115,Z2115⟩,⟨Z2989,(R Z7088 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z512,(R Z4736 u76 76),Z7829,Z512⟩,⟨Z1410,Z5817,Z1410,Z1410⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6548,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3183,Z7169,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z731 15),(R Z4955 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6096 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6652,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3322,(R Z7498 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R Z7628 u118 118),(R u65 Z129 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5245,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6312,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u127 Z2840 127),Z6995,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z374 u4 4),Z3849,(R Z7730 u118 118),(R Z374 u4 4)⟩,⟨(R u18 Z1293 18),(R Z5540 u90 90),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2141,Z6456,Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z7108,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4770 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5853 u48 48) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2329,Z6574,Z2329,Z2329⟩,⟨Z3216,Z7333,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6126,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6695 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3415,(R Z7522 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3666,(R Z7650 u118 118),(R u1 Z213 1)⟩,⟨Z1130,(R (R Z5309 u48 48) u112 112),Z1130,Z1130⟩,⟨Z2016,(R Z6363 u88 88),Z2016,Z2016⟩,⟨Z2891,Z7018,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z426 1),Z3883,Z7775,(R u1 Z426 1)⟩,⟨Z1349,(R (R Z5594 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2167,Z6491,Z2167,Z2167⟩,⟨Z3086,(R Z7126 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z683,(R Z4825 u90 90),Z683,Z683⟩,⟨Z1496,Z6038,Z1496,Z1496⟩,⟨(R (R Z2369 u38 38) u48 48),Z6603,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3249 127),Z7379,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z5050 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1772 36),Z6148,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2633 113),Z6889,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R Z7546 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,Z7575,(R u65 Z26 65)⟩,⟨Z951,Z5137,Z951,Z951⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6248,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2698 u100 100),(R Z6950 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u86 Z281 86),Z3746,Z7675,(R u86 Z281 86)⟩,⟨Z1192,Z5461,Z1192,Z1192⟩,⟨Z2095,(R Z6400 u88 88),Z2095,Z2095⟩,⟨(R u113 Z2952 113),Z7069,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z482,(R (R Z4634 u48 48) u112 112),Z7807,Z482⟩,⟨Z1398,(R (R Z5704 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2204,Z6532,Z2204,Z2204⟩,⟨(R u63 Z3140 63),Z7151,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,(R (R (R Z4917 u48 48) u76 76) u112 112),Z716,Z716⟩,⟨(R u86 Z1540 86),Z6077,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6632,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z7465,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,Z7608,(R u65 Z70 65)⟩,⟨(R u18 Z983 18),Z5211,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u102 Z1951 102),(R Z6287 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2775 u22 22),Z6974,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3816,(R Z7703 u118 118),(R u79 Z331 79)⟩,⟨Z1273,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1273,Z1273⟩,⟨Z2122,Z6436,Z2122,Z2122⟩,⟨Z2994,(R Z7094 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z531 15),(R Z4740 u76 76),(R Z7838 u118 118),(R u15 Z531 15)⟩,⟨Z1414,(R (R Z5824 u48 48) u112 112),Z1414,Z1414⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6558,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3191,(R Z7307 u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z737 15),(R Z4964 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1629,Z6106,Z1629,Z1629⟩,⟨(R u113 Z2533 113),Z6664,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R Z7503 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3632,(R Z7632 u118 118),(R (R u68 Z188 68) u76 76)⟩,⟨(R u86 Z1057 86),Z5265,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1977,Z6334,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z7003,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u68 Z380 68),Z3861,Z7745,(R u68 Z380 68)⟩,⟨(R u18 Z1299 18),(R Z5563 u90 90),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2145,Z6462,Z2145,Z2145⟩,⟨(R u127 Z3049 127),Z7112,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4799 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1465,Z5861,Z1465,Z1465⟩,⟨Z2340,Z6580,Z2340,Z2340⟩,⟨(R Z3227 u118 118),Z7339,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5006 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6131,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R Z6702 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3433,(R (R Z7529 u88 88) u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3690,Z7654,(R u65 Z227 65)⟩,⟨Z1142,(R Z5420 u90 90),Z1142,Z1142⟩,⟨Z2027,(R Z6370 u88 88),Z2027,Z2027⟩,⟨(R (R Z2908 u88 88) u118 118),Z7023,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4034 u48 48) u112 112),(R Z7780 u118 118),(R u65 Z440 65)⟩,⟨Z1356,Z5606,Z1356,Z1356⟩,⟨Z2171,Z6496,Z2171,Z2171⟩,⟨Z3093,Z7131,Z3093,Z3093⟩⟩,⟨⟨Z690,(R (R Z4845 u48 48) u112 112),Z690,Z690⟩,⟨Z1501,(R Z6048 u88 88),Z1501,Z1501⟩,⟨(R u102 Z2379 102),Z6614,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3253 127),Z7384,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5054 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,Z6158,Z1809,Z1809⟩,⟨Z2645,Z6893,Z2645,Z2645⟩,⟨Z3491,(R Z7551 u88 88),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35103 ok35103)
