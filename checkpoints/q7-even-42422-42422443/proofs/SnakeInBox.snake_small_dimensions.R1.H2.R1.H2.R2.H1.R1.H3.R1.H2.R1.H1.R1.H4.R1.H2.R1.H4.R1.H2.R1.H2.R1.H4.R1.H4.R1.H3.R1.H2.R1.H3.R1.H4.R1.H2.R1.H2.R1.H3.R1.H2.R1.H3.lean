import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s17065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927827290380402716) (lf 57349) (lf 57349)) (node (lf 134153036513428) (lf 666609717912698892) (lf 134153036513428) (lf 134153036513428)) (lf 16376438980) (lf 3539325)) (node (node (lf 1946296333) (lf 138551887888460) (lf 1946296333) (lf 1946296333)) (node (lf 12027664488512300269574) (lf 945837291111481364) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 138554908754148) (lf 107214061174830)) (node (node (lf 3959660571) (lf 76972794044428) (lf 3959660571) (lf 3959660571)) (node (lf 981902380672499858) (lf 945863679390810148) (lf 981902380672499858) (lf 981902380672499858)) (lf 8658067521) (lf 1135026963804553306)) (node (node (lf 4362346513) (lf 111057922941002) (lf 4362346513) (lf 4362346513)) (node (lf 6241869853) (lf 1098981670956892220) (lf 6241869853) (lf 6241869853)) (lf 3506497) (lf 85769960259608))) (node (node (node (lf 1597579) (lf 95665565204526) (lf 1597579) (lf 1597579)) (node (lf 9224227824150620029098) (lf 909804095509151756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040943819) (lf 927831143100301328)) (node (node (lf 5301739535) (lf 1008926169741606988) (lf 5301739535) (lf 5301739535)) (node (lf 99740291179273090748661770) (lf 7231970434992514236436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16980599019) (lf 1135009371618508858)) (node (node (lf 85835946946058649289785356) (lf 105013293449236) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6241689621) (lf 7248609316) (lf 6241689621) (lf 6241689621)) (lf 3318163) (lf 1080943082922508304)) (node (node (lf 1400875) (lf 882782497342062600) (lf 1400875) (lf 1400875)) (node (lf 139103053766813) (lf 107759388131396) (lf 139103053766813) (lf 139103053766813)) (lf 3293515) (lf 119852807749656))) (node (node (node (lf 13221601413) (lf 102262634971194) (lf 13221601413) (lf 13221601413)) (node (lf 16980091067) (lf 9002857861673805905932) (lf 16980091067) (lf 16980091067)) (lf 7584210991) (lf 13423370264)) (node (node (lf 1224996691971768328) (lf 1080987063925211232) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 59929625468941) (lf 945837292588253204) (lf 59929625468941) (lf 59929625468941)) (lf 141304224719069) (lf 138549404860480)) (node (node (lf 121506572181645) (lf 107756703440934) (lf 121506572181645) (lf 121506572181645)) (node (lf 794711) (lf 134148204101670) (lf 794711) (lf 794711)) (lf 3522845) (lf 8264979093723850162192)) (node (node (lf 4093943821) (lf 107756703219720) (lf 4093943821) (lf 4093943821)) (node (lf 17248821469) (lf 1098993765584830546) (lf 17248821469) (lf 17248821469)) (lf 3318163) (lf 8053686296))) (node (node (node (lf 1188963496839159812) (lf 8053686336) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 581699) (lf 909804097791148044) (lf 581699) (lf 581699)) (lf 2105585) (lf 138551552344088)) (node (node (lf 12013756563) (lf 12818677768) (lf 12013756563) (lf 12013756563)) (node (lf 16175079631) (lf 909820588183601188) (lf 16175079631) (lf 16175079631)) (lf 2105595) (lf 963883583041880142)) (node (node (lf 1319063) (lf 945863680263340100) (lf 1319063) (lf 1319063)) (node (lf 121510733439179) (lf 9002956961756329164850) (lf 121510733439179) (lf 121510733439179)) (lf 3359023) (lf 9298086833846011674640)) (node (node (lf 16107552912) (lf 107759387836424) (lf 16107552912) (lf 16107552912)) (lf 1925315) (lf 3244397) (lf 7600842270470639566876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949679992700956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437512784544503578646) (lf 846753699786424332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6912794663) (lf 3506559)) (node (node (lf 86321394720907) (lf 117661166927958) (lf 86321394720907) (lf 86321394720907)) (node (lf 127008023060679) (lf 1098959680723779604) (lf 127008023060679) (lf 127008023060679)) (lf 16577781975) (lf 107214061633582)) (node (node (lf 6107389979) (lf 105013292859412) (lf 6107389979) (lf 6107389979)) (node (lf 680005) (lf 1098986069003108388) (lf 680005) (lf 680005)) (lf 8657969249) (lf 1135039058432458864)) (node (node (lf 15100813469) (lf 115455969452114) (lf 15100813469) (lf 15100813469)) (node (lf 6510321741) (lf 7748542345840383574084) (lf 6510321741) (lf 6510321741)) (lf 3195205) (lf 1008901980485435416))) (node (node (node (lf 1089541) (lf 1135017068938100782) (lf 1089541) (lf 1089541)) (node (lf 1548349) (lf 6567806579146423091212) (lf 1548349) (lf 1548349)) (lf 15772246187) (lf 1080953530431176720)) (node (node (lf 9731956875) (lf 123153356161100) (lf 9731956875) (lf 9731956875)) (node (lf 981897982089117834) (lf 846758101054357524) (lf 981897982089117834) (lf 981897982089117834)) (lf 16846250203) (lf 13086851136)) (node (node (lf 85837127663781805736230924) (lf 105014769303588) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5839151175) (lf 93465736462374) (lf 5839151175) (lf 5839151175)) (lf 3293449) (lf 900805697044971536)) (node (node (lf 129205167055019) (lf 1098955282677071880) (lf 129205167055019) (lf 129205167055019)) (node (lf 138553297944732) (lf 945864780647383110) (lf 138553297944732) (lf 138553297944732)) (lf 3359055) (lf 138546787123224))) (node (node (node (lf 1006706695) (lf 1135009369000869946) (lf 1006706695) (lf 1006706695)) (node (lf 532543) (lf 8117450174931155845132) (lf 532543) (lf 532543)) (lf 16040943791) (lf 113254932701208)) (node (node (lf 10805715085) (lf 105012755791880) (lf 10805715085) (lf 10805715085)) (node (lf 1695823) (lf 9003001981259928535060) (lf 1695823) (lf 1695823)) (lf 1153060609606975708) (lf 117661167542358)) (node (node (lf 8117288054694580748428) (lf 891806191083634730) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6510272537) (lf 846770195682263082) (lf 6510272537) (lf 6510272537)) (lf 3522847) (lf 927851484065415184)) (node (node (lf 1351139264657915916) (lf 134148203511816) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 876645) (lf 3473761) (lf 981902372551442456))) (node (node (node (lf 9597722763) (lf 1135020364117164096) (lf 9597722763) (lf 9597722763)) (node (lf 1630403) (lf 9002956940865608237068) (lf 1630403) (lf 1630403)) (lf 16577896691) (lf 85767007526940)) (node (node (lf 1946361877) (lf 76972189581324) (lf 1946361877) (lf 1946361877)) (node (lf 131956429406408) (lf 93465736462372) (lf 131956429406408) (lf 131956429406408)) (lf 2056439) (lf 1080977173353726030)) (node (node (lf 1269903) (lf 107759119622212) (lf 1269903) (lf 1269903)) (node (lf 9224371956933029675210) (lf 7748515319844572790844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359031) (lf 9298140877041540218896)) (node (node (lf 63225878437907) (lf 120953527566344) (lf 63225878437907) (lf 63225878437907)) (lf 8929278100447367282850) (lf 3457393) (lf 8264979100320919928860)))) (node (node (node (node (lf 1335429) (lf 9298140883638609985564) (lf 1335429) (lf 1335429)) (node (lf 94905178124558541550665754) (lf 945832893064970252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66528037642343) (lf 107212047581200)) (node (node (lf 79174300680324) (lf 123158725066848) (lf 79174300680324) (lf 79174300680324)) (node (lf 8486466154191170060422) (lf 81371108524052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8658034793) (lf 123156241842230)) (node (node (lf 14698127515) (lf 882810540257738772) (lf 14698127515) (lf 14698127515)) (node (lf 5570600981) (lf 990902974870536228) (lf 5570600981) (lf 5570600981)) (lf 17249050849) (lf 783705503086870544)) (node (node (lf 303139) (lf 12818677864) (lf 303139) (lf 303139)) (node (lf 53332555702301) (lf 9002920942854914785348) (lf 53332555702301) (lf 53332555702301)) (lf 3162439) (lf 102258876825624))) (node (node (node (lf 4630585349) (lf 8265069182209072152622) (lf 4630585349) (lf 4630585349)) (node (lf 4094124061) (lf 765688909446594572) (lf 4094124061) (lf 4094124061)) (lf 8389533805) (lf 107212852920344)) (node (node (lf 13892968591) (lf 138546787582028) (lf 13892968591) (lf 13892968591)) (node (lf 59928551710789) (lf 8117450179329202356244) (lf 59928551710789) (lf 59928551710789)) (lf 68727732019261) (lf 119857706909760)) (node (node (lf 121506572230797) (lf 108858027065380) (lf 121506572230797) (lf 121506572230797)) (node (lf 135804116164807) (lf 945863679390810150) (lf 135804116164807) (lf 135804116164807)) (lf 3457297) (lf 783705504295010320)) (node (node (lf 1053944578863022218) (lf 909808493555515400) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 778327) (lf 990902975675990090) (lf 778327) (lf 778327)) (lf 3539279) (lf 131954818023448))) (node (node (node (lf 4765048839) (lf 13422395456) (lf 4765048839) (lf 4765048839)) (node (lf 1564859) (lf 7453376395475658784780) (lf 1564859) (lf 1564859)) (lf 1974385) (lf 117660831105048)) (node (node (lf 3422773267) (lf 6375637000) (lf 3422773267) (lf 3422773267)) (node (lf 13893198023) (lf 93461307244580) (lf 13893198023) (lf 13893198023)) (lf 1153060609204125884) (lf 117660831105100)) (node (node (lf 8117414157133615890572) (lf 882810542942093372) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 991257) (lf 990885383489945642) (lf 991257) (lf 991257)) (lf 3309861) (lf 927820693310636048)) (node (node (lf 11142328850567594852366) (lf 882803388063301640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1990885) (lf 3162467) (lf 1008926169741606936))) (node (node (node (lf 11476787339) (lf 1135026961187029056) (lf 11476787339) (lf 11476787339)) (node (lf 11953940561512599404548) (lf 1098955282677825548) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16846315731) (lf 963877533110681628)) (node (node (lf 85771907383428) (lf 860290892316508172) (lf 85771907383428) (lf 85771907383428)) (node (lf 131956429357200) (lf 891816085010481188) (lf 131956429357200) (lf 131956429357200)) (lf 2023615) (lf 1008923977362178134)) (node (node (lf 8191210140627507527822) (lf 1098986069003329604) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9224371956382669815962) (lf 9002893916859104002108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391803) (lf 783712100156669976)) (node (node (lf 2007219) (lf 666609713215078412) (lf 2007219) (lf 2007219)) (lf 7047258181) (lf 3424627) (lf 927827290380304412)))) (node (node (node (node (lf 1335431) (lf 9298239962830412316700) (lf 1335431) (lf 1335431)) (node (lf 138001394393259) (lf 765688905285812236) (lf 138001394393259) (lf 138001394393259)) (lf 1621361844068098150) (lf 89619861864464)) (node (node (lf 1171471) (lf 1008919572671742028) (lf 1171471) (lf 1171471)) (node (lf 1663051) (lf 765693307761541140) (lf 1663051) (lf 1663051)) (lf 8255332443) (lf 102265520750650)) (node (node (lf 14698373275) (lf 945837291984273428) (lf 14698373275) (lf 14698373275)) (node (lf 761877) (lf 1098993765584617508) (lf 761877) (lf 761877)) (lf 3187075) (lf 79169937670160)) (node (node (lf 1466531) (lf 666609712007053320) (lf 1466531) (lf 1466531)) (node (lf 8389369885) (lf 9002956971651933814852) (lf 8389369885) (lf 8389369885)) (lf 3342663) (lf 13422297112))) (node (node (node (lf 2483200005) (lf 109963645550650) (lf 2483200005) (lf 2483200005)) (node (lf 8389140541) (lf 7231970430594467725324) (lf 8389140541) (lf 8389140541)) (lf 1957999) (lf 10939269144)) (node (node (lf 18143082815497) (lf 9298167937122211463254) (lf 18143082815497) (lf 18143082815497)) (node (lf 59928551710733) (lf 891794097328144404) (lf 59928551710733) (lf 59928551710733)) (lf 114852675792886373586534460) (lf 131952334995520)) (node (node (lf 103914654638221) (lf 12818677796) (lf 103914654638221) (lf 103914654638221)) (node (lf 1108007568553951430) (lf 111057922768934) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277077) (lf 783705508053106704)) (node (node (lf 7315218469) (lf 1098959680723648520) (lf 7315218469) (lf 7315218469)) (node (lf 1827031) (lf 1098989367538319434) (lf 1827031) (lf 1827031)) (lf 3424599) (lf 117653516156952))) (node (node (node (lf 9739988966106397196292) (lf 13422755904) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11806492703664705601568) (lf 9002902897670079692812) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1657395039200723052) (lf 123158389325848)) (node (node (lf 10403094675) (lf 108858027065352) (lf 10403094675) (lf 10403094675)) (node (lf 8781650092016033906830) (lf 7248068644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1007711) (lf 131952334995532)) (node (node (lf 221199) (lf 105015977803836) (lf 221199) (lf 221199)) (node (lf 51133398212635) (lf 7231970451485188653106) (lf 51133398212635) (lf 51133398212635)) (lf 3162411) (lf 1134986279256686608)) (node (node (lf 1071961176664260750) (lf 1098981670956531720) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1990887) (lf 3178857) (lf 1135030259721961496))) (node (node (node (lf 13624500363) (lf 138546787582016) (lf 13624500363) (lf 13624500363)) (node (lf 1026930679425286276) (lf 846758097832935444) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 68727597867123) (lf 107212853674012)) (node (node (lf 14429642899) (lf 891789698409218060) (lf 14429642899) (lf 14429642899)) (node (lf 7718199315) (lf 103361072824356) (lf 7718199315) (lf 7718199315)) (lf 2105473) (lf 1008926174237950042)) (node (node (lf 6509830173) (lf 108858899685446) (lf 6509830173) (lf 6509830173)) (node (lf 68725987057755) (lf 909830486070214716) (lf 68725987057755) (lf 68725987057755)) (lf 3375425) (lf 85767007469592)) (node (node (lf 1548437) (lf 7305577262904345001996) (lf 1548437) (lf 1548437)) (lf 7315693605) (lf 3219847) (lf 1008916278163537948))))) (node (node (node (node (node (lf 90117) (lf 963856087936237596) (lf 90117) (lf 90117)) (node (lf 30239992635415) (lf 9002677717688710758412) (lf 30239992635415) (lf 30239992635415)) (lf 1892455) (lf 3359103)) (node (node (lf 42333143965709) (lf 113263120416846) (lf 42333143965709) (lf 42333143965709)) (node (lf 12027736546106338197510) (lf 990873288056274964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023543) (lf 109962841055278)) (node (node (lf 6107144219) (lf 105012756578316) (lf 6107144219) (lf 6107144219)) (node (lf 1089988771729391762) (lf 990899676335603748) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8658034801) (lf 123158389522528)) (node (node (lf 6509830161) (lf 1098989367538212938) (lf 6509830161) (lf 6509830161)) (node (lf 68725718605901) (lf 1098981670956924988) (lf 68725718605901) (lf 68725718605901)) (lf 3522881) (lf 1134992876326060056))) (node (node (node (lf 1335443) (lf 1135002771931004974) (lf 1335443) (lf 1335443)) (node (lf 9224227824150620029082) (lf 76972793577484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040943787) (lf 963877532305375248)) (node (node (lf 3154239499) (lf 119854821228620) (lf 3154239499) (lf 3154239499)) (node (lf 99740291233316286277107722) (lf 7453331363877431509012) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16980599003) (lf 13423108160)) (node (node (lf 85837127537679366701088780) (lf 81371108990996) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7852498965) (lf 134148204068900) (lf 7852498965) (lf 7852498965)) (lf 3326211) (lf 79172890460176)) (node (node (lf 3959808043) (lf 909804095508938760) (lf 3959808043) (lf 3959808043)) (node (lf 139103322218653) (lf 1098986069003403332) (lf 139103322218653) (lf 139103322218653)) (lf 3342667) (lf 123151745286168))) (node (node (node (lf 13221666949) (lf 1135009369000771642) (lf 13221666949) (lf 13221666949)) (node (lf 139100906021021) (lf 7305793435686459179020) (lf 139100906021021) (lf 139100906021021)) (lf 7449731119) (lf 10939367448)) (node (node (lf 9731956877) (lf 9298240000213807661152) (lf 9731956877) (lf 9731956877)) (node (lf 12249124496039062568972) (lf 945837292856688660) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 141304224719037) (lf 138551552344128)) (node (node (lf 121508719730837) (lf 107758515421222) (lf 121508719730837) (lf 121508719730837)) (node (lf 991319) (lf 7231970447087142141994) (lf 991319) (lf 991319)) (lf 3359007) (lf 927820693310537744)) (node (node (lf 7315365925) (lf 111055640756232) (lf 7315365925) (lf 7315365925)) (node (lf 15101304993) (lf 120953527664732) (lf 15101304993) (lf 15101304993)) (lf 3375457) (lf 138546787221528))) (node (node (node (lf 1138699) (lf 138546787221568) (lf 1138699) (lf 1138699)) (node (lf 614467) (lf 9002920912068589207564) (lf 614467) (lf 614467)) (lf 7852679219) (lf 837759151358033948)) (node (node (lf 14161240211) (lf 860268902083624972) (lf 14161240211) (lf 14161240211)) (node (lf 15101190289) (lf 945849385739436068) (lf 15101190289) (lf 15101190289)) (lf 2105591) (lf 981897979403911246)) (node (node (lf 1319055) (lf 990899682979577924) (lf 1319055) (lf 1319055)) (node (lf 138003542139091) (lf 97863783481394) (lf 138003542139091) (lf 138003542139091)) (lf 3408175) (lf 8043744265628499492880)) (node (node (lf 1466419) (lf 1098986069003108360) (lf 1466419) (lf 1466419)) (lf 1925283) (lf 3285391) (lf 85767007682588)))) (node (node (node (node (lf 1106053) (lf 85769960652828) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503480342) (lf 882782497342259212) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16040911047) (lf 3539327)) (node (node (lf 86321394720901) (lf 1008926176720978010) (lf 86321394720901) (lf 86321394720901)) (node (lf 127008023109831) (lf 846758097832951828) (lf 127008023109831) (lf 127008023109831)) (lf 135805928259798) (lf 1135002774548742190)) (node (node (lf 10537361555) (lf 81370236092436) (lf 10537361555) (lf 10537361555)) (node (lf 958547) (lf 990900775847247908) (lf 958547) (lf 958547)) (lf 8657969217) (lf 138549404860536)) (node (node (lf 15100813457) (lf 120953259155548) (lf 15100813457) (lf 15100813457)) (node (lf 8389402717) (lf 8117477227315245695044) (lf 8389402717) (lf 8389402717)) (lf 3227973) (lf 95665565057048))) (node (node (node (lf 872488965) (lf 927837185985052718) (lf 872488965) (lf 872488965)) (node (lf 4362575931) (lf 6936741460621285212172) (lf 4362575931) (lf 4362575931)) (lf 1126030764498567338) (lf 107212048367632)) (node (node (lf 9731956871) (lf 1135030259721961548) (lf 9731956871) (lf 9731956871)) (node (lf 1053955576127045770) (lf 9002857866071852417044) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16846119099) (lf 113260637044800)) (node (node (lf 86322065875085) (lf 105015977410596) (lf 86322065875085) (lf 86322065875085)) (node (lf 7986667591) (lf 882808885621522470) (lf 7986667591) (lf 7986667591)) (lf 3326217) (lf 702640711807500304)) (node (node (lf 837765199679471754) (lf 81366276538376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 138553499295900) (lf 990900776921169990) (lf 138553499295900) (lf 138553499295900)) (lf 3408207) (lf 13422395416))) (node (node (node (lf 1543577607) (lf 981886981401952314) (lf 1543577607) (lf 1543577607)) (node (lf 516155) (lf 882782499758440460) (lf 516155) (lf 516155)) (lf 16040911023) (lf 113262784528408)) (node (node (lf 1187981) (lf 76972189384712) (lf 1187981) (lf 1187981)) (node (lf 12322848423038629232654) (lf 81371109064724) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1153060609606975676) (lf 119860190535770)) (node (node (lf 8117414157133615939732) (lf 105014769811498) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8120885273) (lf 882798992701292586) (lf 8120885273) (lf 8120885273)) (lf 3178789) (lf 981894679593959440)) (node (node (lf 1351139265865924620) (lf 107756703236104) (lf 1351139265865924620) (lf 1351139265865924620)) (lf 106994141370981130044981282) (lf 3490145) (lf 1008923970718318616))) (node (node (node (lf 10403029131) (lf 117655797940288) (lf 10403029131) (lf 10403029131)) (node (lf 1663171) (lf 990868890815528972) (lf 1663171) (lf 1663171)) (lf 16846332147) (lf 89620667269148)) (node (node (lf 10182728842672787832836) (lf 105012756004876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 123159128375440) (lf 1098971775351734308) (lf 123159128375440) (lf 123159128375440)) (lf 2056431) (lf 113262784872526)) (node (node (lf 1564827) (lf 107764958199876) (lf 1564827) (lf 1564827)) (node (lf 8191345281055680184474) (lf 8117450201319434911804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3424567) (lf 1008885489422041104)) (node (node (lf 1089973376418857106) (lf 7248609288) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1876069) (lf 3482023) (lf 837755300651417628)))) (node (node (node (node (lf 1597573) (lf 1008892086491807772) (lf 1597573) (lf 1597573)) (node (lf 94905178124558541550600218) (lf 76972793561100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 66528037642341) (lf 734172510832263184)) (node (node (lf 85771571798154) (lf 131954818089072) (lf 85771571798154) (lf 85771571798154)) (node (lf 8486466157489704943750) (lf 1098959680723795988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056315) (lf 13087211574)) (node (node (lf 12550627475) (lf 882786897200971796) (lf 12550627475) (lf 12550627475)) (node (lf 7852417045) (lf 111057654333476) (lf 7852417045) (lf 7852417045)) (lf 17248952545) (lf 837748699420622864)) (node (node (lf 319523) (lf 7248609375) (lf 319523) (lf 319523)) (node (lf 68725987057693) (lf 8117513256112264724548) (lf 68725987057693) (lf 68725987057693)) (lf 3211591) (lf 1008908577555300376))) (node (node (node (lf 1409392645) (lf 927837188803641390) (lf 1409392645) (lf 1409392645)) (node (lf 8389107771) (lf 765688909715030028) (lf 8389107771) (lf 8389107771)) (lf 7584194637) (lf 13086670872)) (node (node (lf 7600842263877932630150) (lf 8265123242996786741326) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 42336231399437) (lf 882786897804951572) (lf 42336231399437) (lf 42336231399437)) (lf 114852675792889672658419804) (lf 119859854393408)) (node (node (lf 121508719730843) (lf 115455096930340) (lf 121508719730843) (lf 121508719730843)) (node (lf 118211661586583) (lf 107759387836454) (lf 118211661586583) (lf 118211661586583)) (lf 3490065) (lf 900815592649768976)) (node (node (lf 8633913991695749628042) (lf 945837291111350280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 778319) (lf 990902975944425546) (lf 778319) (lf 778319)) (lf 3195219) (lf 13422755864))) (node (node (node (lf 13355835527) (lf 113263120072768) (lf 13355835527) (lf 13355835527)) (node (lf 1564847) (lf 7748524300655548481548) (lf 1564847) (lf 1564847)) (lf 62129856946281) (lf 119859854393368)) (node (node (lf 5570453523) (lf 105015977410568) (lf 5570453523) (lf 5570453523)) (node (lf 16040714443) (lf 103358119854116) (lf 16040714443) (lf 16040714443)) (lf 1056891) (lf 119857706909772)) (node (node (lf 270363) (lf 891816086688284732) (lf 270363) (lf 270363)) (node (lf 8120967193) (lf 990885383758381098) (lf 8120967193) (lf 8120967193)) (lf 3326245) (lf 1008885487811264528)) (node (node (lf 11142328850567594819598) (lf 882808885621522440) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1876163) (lf 3195235) (lf 119854821228568))) (node (node (node (lf 13624270987) (lf 1080987063388209216) (lf 13624270987) (lf 13624270987)) (node (lf 125357748953282) (lf 1098955282677858316) (lf 125357748953282) (lf 125357748953282)) (lf 16846315699) (lf 981874339434151964)) (node (node (lf 1237015) (lf 882782497342480396) (lf 1237015) (lf 1237015)) (node (lf 6107619411) (lf 909830483788398628) (lf 6107619411) (lf 6107619411)) (lf 1958111) (lf 1080981571400237142)) (node (node (lf 2214830105) (lf 945864779774967878) (lf 2214830105) (lf 2214830105)) (node (lf 1810525) (lf 891816087560699964) (lf 1810525) (lf 1810525)) (lf 3473723) (lf 837755296490422296)) (node (node (lf 12685041813) (lf 6272559594774731063308) (lf 12685041813) (lf 12685041813)) (lf 7047258149) (lf 3252619) (lf 1008892084880932892)))) (node (node (node (node (lf 1597575) (lf 1134992876326813724) (lf 1597575) (lf 1597575)) (node (lf 102816351084699) (lf 846753699786440716) (lf 102816351084699) (lf 102816351084699)) (lf 1621361844068098148) (lf 107212047908880)) (node (node (lf 1140973579) (lf 113257751363660) (lf 1140973579) (lf 1140973579)) (node (lf 50033081294923) (lf 9002776801278559600660) (lf 50033081294923) (lf 50033081294923)) (lf 8255332411) (lf 1008908582051905594)) (node (node (lf 1286173) (lf 990896931314827284) (lf 1286173) (lf 1286173)) (node (lf 958533) (lf 120953259130916) (lf 958533) (lf 958533)) (lf 3195139) (lf 927820693310210064)) (node (node (lf 1315106069256880132) (lf 76968229961736) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 68725718491165) (lf 990899677141106756) (lf 68725718491165) (lf 68725718491165)) (lf 3162443) (lf 5100797976))) (node (node (node (lf 4630683653) (lf 102259682181178) (lf 4630683653) (lf 4630683653)) (node (lf 68723839311901) (lf 7453331359479384997900) (lf 68723839311901) (lf 68723839311901)) (lf 7584211051) (lf 13086752792)) (node (node (lf 1224988445433233416) (lf 1008926171352268890) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 59929625468997) (lf 909808495569223700) (lf 59929625468997) (lf 59929625468997)) (lf 139105067245789) (lf 131954482479168)) (node (node (lf 121506840682637) (lf 134153237332004) (lf 121506840682637) (lf 121506840682637)) (node (lf 999917328870719638) (lf 1098993765584617510) (lf 999917328870719638) (lf 999917328870719638)) (lf 3391773) (lf 79169937915920)) (node (node (lf 4093992973) (lf 2550431752) (lf 4093992973) (lf 4093992973)) (node (lf 1827023) (lf 9003002015344788996178) (lf 1827023) (lf 1827023)) (lf 3359067) (lf 119852807847960))) (node (node (node (lf 1188959098322862084) (lf 138551887888448) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11806492703664705601568) (lf 7748542315054057996300) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1657395039200723048) (lf 131954482479128)) (node (node (lf 14161191059) (lf 115455096930312) (lf 14161191059) (lf 14161191059)) (node (lf 15101190345) (lf 846770192460890148) (lf 15101190345) (lf 15101190345)) (lf 974959) (lf 10939727948)) (node (node (lf 188431) (lf 1098983325056270396) (lf 188431) (lf 188431)) (node (lf 104576584825608357357961290) (lf 7748479285549995622450) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326251) (lf 8043708236831480463376)) (node (node (lf 1433745) (lf 909834881834975240) (lf 1433745) (lf 1433745)) (lf 1892547) (lf 3211625) (lf 131949449314328))) (node (node (node (lf 1155085) (lf 123158724870220) (lf 1155085) (lf 1155085)) (node (lf 125357547602052) (lf 882786895388770324) (lf 125357547602052) (lf 125357547602052)) (lf 8389599349) (lf 1134996726765027356)) (node (node (lf 14429642887) (lf 909804096918732812) (lf 14429642887) (lf 14429642887)) (node (lf 102158438020456222074355730) (lf 103361341259812) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8658067577) (lf 1080983768276009050)) (node (node (lf 2214797329) (lf 990902975072010314) (lf 2214797329) (lf 2214797329)) (node (lf 53332555816989) (lf 9002956967253887303740) (lf 53332555816989) (lf 53332555816989)) (lf 3408193) (lf 963856087935844376)) (node (node (lf 2007229) (lf 7453151215494289850380) (lf 2007229) (lf 2007229)) (lf 7852564517) (lf 3391869) (lf 1080973872201596956))))) (node (node (node (node (node (lf 548869) (lf 981870486714155036) (lf 548869) (lf 548869)) (node (lf 65424633258023) (lf 76968364376076) (lf 65424633258023) (lf 65424633258023)) (lf 7047274567) (lf 3383707)) (node (node (lf 5167521805) (lf 1135020369217814606) (lf 5167521805) (lf 5167521805)) (node (lf 12027736550504384708614) (lf 81370840072212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8121147447) (lf 95668450983982)) (node (node (lf 3959644179) (lf 76973062479884) (lf 3959644179) (lf 3959644179)) (node (lf 1089990970752647314) (lf 107759119400996) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658034785) (lf 1135030262339436640)) (node (node (lf 6510092321) (lf 990907373118521426) (lf 6510092321) (lf 6510092321)) (node (lf 51133398229021) (lf 7453376426261984362564) (lf 51133398229021) (lf 51133398229021)) (lf 3547567) (lf 95661806960664))) (node (node (node (lf 1597587) (lf 109962840342574) (lf 1597587) (lf 1597587)) (node (lf 9224227824150619963546) (lf 76973062012940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16846250187) (lf 981874338628845584)) (node (node (lf 3154239495) (lf 1135026961187029068) (lf 3154239495) (lf 3154239495)) (node (lf 99740291233317385788735498) (lf 7748479269057321205780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16980598971) (lf 13423370304)) (node (node (lf 85837127663781805736280084) (lf 1098983322371915796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7852302357) (lf 134148204101668) (lf 7852302357) (lf 7852302357)) (lf 3178761) (lf 1134986279256260624)) (node (node (lf 3154468875) (lf 76972793364488) (lf 3154468875) (lf 3154468875)) (node (lf 138553499295962) (lf 1098986069003436100) (lf 138553499295962) (lf 138553499295962)) (lf 3391821) (lf 131948912050200))) (node (node (node (lf 107762072780933) (lf 1008908577555447866) (lf 107762072780933) (lf 107762072780933)) (node (lf 16980091037) (lf 7453367388276404027404) (lf 16980091037) (lf 16980091037)) (lf 16175194347) (lf 13086851096)) (node (node (lf 1187983) (lf 1135030259722158176) (lf 1187983) (lf 1187983)) (node (lf 12249124504285601153036) (lf 9002956945263654748180) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 141304224522429) (lf 13423108172)) (node (node (lf 121508719730829) (lf 12818677798) (lf 121508719730829) (lf 121508719730829)) (node (lf 712729) (lf 8117414162626811232298) (lf 712729) (lf 712729)) (lf 3473695) (lf 1008885487811166224)) (node (node (lf 7315169293) (lf 6979616776) (lf 7315169293) (lf 7315169293)) (node (lf 1153045214564941984) (lf 134148204101736) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408225) (lf 1008919572671741976))) (node (node (node (lf 5033271307) (lf 1008919572671742016) (lf 5033271307) (lf 5033271307)) (node (lf 680003) (lf 945832894541742092) (lf 680003) (lf 680003)) (lf 7718199347) (lf 89620667170844)) (node (node (lf 14161436819) (lf 666609717040283660) (lf 14161436819) (lf 14161436819)) (node (lf 16175079625) (lf 990885382684229668) (lf 16175079625) (lf 16175079625)) (lf 2105583) (lf 1008919577168183374)) (node (node (lf 1564833) (lf 990899676537126980) (lf 1564833) (lf 1564833)) (node (lf 121510733439131) (lf 7305793462074738245692) (lf 121510733439131) (lf 121510733439131)) (lf 3457327) (lf 963849493148254224)) (node (node (lf 32439284424723) (lf 111057922768904) (lf 32439284424723) (lf 32439284424723)) (lf 1990851) (lf 3375473) (lf 900822190524940316)))) (node (node (node (node (lf 1138821) (lf 1134992876326453276) (lf 1138821) (lf 1138821)) (node (lf 1531963) (lf 891789696731217932) (lf 1531963) (lf 1531963)) (lf 16577781959) (lf 89619861889040)) (node (node (lf 702640716170477700) (lf 119860190183514) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8486466157489772093634) (lf 882786895388786708) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8121147497) (lf 10939269174)) (node (node (lf 10537361547) (lf 860280997248581652) (lf 10537361547) (lf 10537361547)) (node (lf 679957) (lf 108858899480612) (lf 679957) (lf 679957)) (lf 8657838145) (lf 138551552344184)) (node (node (lf 123156108116112) (lf 120953527591004) (lf 123156108116112) (lf 123156108116112)) (node (lf 6510321693) (lf 909834883848290372) (lf 6510321693) (lf 6510321693)) (lf 3293509) (lf 4295409688))) (node (node (node (lf 1409359877) (lf 1008901980485681198) (lf 1409359877) (lf 1409359877)) (node (lf 35738222026781) (lf 7231889365801174908940) (lf 35738222026781) (lf 35738222026781)) (lf 7315742797) (lf 1134996725959720976)) (node (node (lf 11745222795) (lf 131949449314380) (lf 11745222795) (lf 11745222795)) (node (lf 1053962173196812426) (lf 7453367392674450538516) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 9298289549712696230074) (lf 113262784528448)) (node (node (lf 121506572230805) (lf 107764957872164) (lf 121506572230805) (lf 121506572230805)) (node (lf 5839052823) (lf 103361341259814) (lf 5839052823) (lf 5839052823)) (lf 3375377) (lf 8264843985735028801552)) (node (node (lf 1053944579064422562) (lf 846758097832804360) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 794719) (lf 1098987168515063878) (lf 794719) (lf 794719)) (lf 3457359) (lf 117661166649368))) (node (node (node (lf 2617319431) (lf 1008908579166224442) (lf 2617319431) (lf 2617319431)) (node (lf 516151) (lf 882782500026875916) (lf 516151) (lf 516151)) (lf 16040714415) (lf 117653515821080)) (node (node (lf 1319057) (lf 81370235961352) (lf 1319057) (lf 1319057)) (node (lf 12322920488879339945998) (lf 1098959680724336660) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1153060609606779068) (lf 13423370360)) (node (node (lf 8117414157133615939724) (lf 1098971775352168490) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 991329) (lf 891806191956049962) (lf 991329) (lf 991329)) (lf 3195173) (lf 109960827437072)) (node (node (lf 1351139265865875468) (lf 846770192460890120) (lf 1351139265865875468) (lf 1351139265865875468)) (lf 1892581) (lf 3514795) (lf 117655797940248))) (node (node (node (lf 11476770955) (lf 1008926169741606976) (lf 11476770955) (lf 11476770955)) (node (lf 1728707) (lf 990868891083964428) (lf 1728707) (lf 1728707)) (lf 16443662547) (lf 85767007789084)) (node (node (lf 10537312403) (lf 860280996711710732) (lf 10537312403) (lf 10537312403)) (node (lf 131955221397648) (lf 97863514603556) (lf 131955221397648) (lf 131955221397648)) (lf 2056383) (lf 1135020366734786638)) (node (node (lf 1237135) (lf 107759388057668) (lf 1237135) (lf 1237135)) (node (lf 9224371956933029675162) (lf 882808888037507132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506487) (lf 9298167898639304491024)) (node (node (lf 1548467) (lf 134148204101640) (lf 1548467) (lf 1548467)) (lf 7315726437) (lf 3506545) (lf 109961632284700)))) (node (node (node (node (lf 1138823) (lf 9298167905236374257692) (lf 1138823) (lf 1138823)) (node (lf 103916399648939) (lf 76973061996556) (lf 103916399648939) (lf 103916399648939)) (lf 1621357445551800420) (lf 89619861782544)) (node (node (lf 85771370446980) (lf 1135039060915486832) (lf 85771370446980) (lf 85771370446980)) (node (lf 13490512069) (lf 6936741465019331723284) (lf 13490512069) (lf 13490512069)) (lf 8389615707) (lf 102265520652346)) (node (node (lf 14698111123) (lf 891794096455729172) (lf 14698111123) (lf 14698111123)) (node (lf 761925) (lf 111057922768932) (lf 761925) (lf 761925)) (lf 141304157569248) (lf 79169132363792)) (node (node (lf 352291) (lf 134153237332076) (lf 352291) (lf 352291)) (node (lf 8389369933) (lf 945863680867319876) (lf 8389369933) (lf 8389369933)) (lf 3227975) (lf 102262634922008))) (node (node (node (lf 2483134469) (lf 1008901982096457774) (lf 2483134469) (lf 2483134469)) (node (lf 68723570860061) (lf 9002776796880513089548) (lf 68723570860061) (lf 68723570860061)) (lf 8389501005) (lf 102265520603160)) (node (node (lf 1187857) (lf 1008919574282502222) (lf 1187857) (lf 1187857)) (node (lf 59929625469003) (lf 882786898073387028) (lf 59929625469003) (lf 59929625469003)) (lf 114852675792889672658419772) (lf 123156241842240)) (node (node (lf 88521223348365) (lf 12818645028) (lf 88521223348365) (lf 88521223348365)) (node (lf 135804116164759) (lf 1098986069003108390) (lf 135804116164759) (lf 135804116164759)) (lf 3522833) (lf 783705505100316688)) (node (node (lf 4093992997) (lf 990873288056143880) (lf 4093992997) (lf 4093992997)) (node (lf 1843423) (lf 111057923014730) (lf 1843423) (lf 1843423)) (lf 3359063) (lf 138551887888408))) (node (node (node (lf 13355901063) (lf 119860189937728) (lf 13355901063) (lf 13355901063)) (node (lf 1441187619047702560) (lf 891789699013197836) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 13577380161132323242088) (lf 123151745048600)) (node (node (lf 82814444134824463330082835) (lf 107756703440904) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 13893197967) (lf 111055640772644) (lf 13893197967) (lf 13893197967)) (lf 1056879) (lf 123156241842252)) (node (node (lf 270351) (lf 105015977771068) (lf 270351) (lf 270351)) (node (lf 1794139) (lf 93465736970282) (lf 1794139) (lf 1794139)) (lf 3162407) (lf 1080943082922934288)) (node (node (lf 11745452175) (lf 990895278289027080) (lf 11745452175) (lf 11745452175)) (lf 1876131) (lf 3309923) (lf 1080987063388209176))) (node (node (node (lf 11476885643) (lf 123153356161088) (lf 11476885643) (lf 11476885643)) (node (lf 109964384813188) (lf 81366410887188) (lf 109964384813188) (lf 109964384813188)) (lf 16309182643) (lf 1008895937198424092)) (node (node (lf 1677910035) (lf 882810539720867852) (lf 1677910035) (lf 1677910035)) (node (lf 7718264915) (lf 945859281344233508) (lf 7718264915) (lf 7718264915)) (lf 1958079) (lf 117660831383638)) (node (node (lf 2214830097) (lf 990900776048754758) (lf 2214830097) (lf 2214830097)) (node (lf 6510321755) (lf 8117477222917199183932) (lf 6510321755) (lf 6510321755)) (lf 3506491) (lf 85766202163224)) (node (node (lf 16443220147) (lf 6936642381429482881036) (lf 16443220147) (lf 16443220147)) (lf 7852630117) (lf 3449251) (lf 85769960554524)))) (node (node (node (node (lf 1204363) (lf 927837185984954414) (lf 1204363) (lf 1204363)) (node (lf 138001260109995) (lf 882782497342275596) (lf 138001260109995) (lf 138001260109995)) (lf 7315742795) (lf 109962102702096)) (node (node (lf 1140973575) (lf 1008923970718318668) (lf 1140973575) (lf 1140973575)) (node (lf 99740291233317385855918146) (lf 7231925398996240449556) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 8255135803) (lf 1080966176089964602)) (node (node (lf 33537051025429) (lf 990873288258060308) (lf 33537051025429) (lf 33537051025429)) (node (lf 565269) (lf 120953527566372) (lf 565269) (lf 565269)) (lf 3219847) (lf 963849490866044944)) (node (node (lf 10847144907794593103878) (lf 765688905285599240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 139103322218715) (lf 990899677409542212) (lf 139103322218715) (lf 139103322218715)) (lf 3195211) (lf 113254932676632))) (node (node (node (lf 4630814725) (lf 927843783054721082) (lf 4630814725) (lf 4630814725)) (node (lf 8389107741) (lf 846753702739410956) (lf 8389107741) (lf 8389107741)) (lf 7584211047) (lf 13422059544)) (node (node (lf 1224996691971784716) (lf 9298167939321234718810) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 51132458639373) (lf 909808495837659156) (lf 51132458639373) (lf 51132458639373)) (lf 139105067245757) (lf 10939727936)) (node (node (lf 121508719763613) (lf 134148203995172) (lf 121508719763613) (lf 121508719763613)) (node (lf 1108007568553951382) (lf 1098999263142838310) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473693) (lf 1008885487811084304)) (node (node (lf 7315365931) (lf 93461307228168) (lf 7315365931) (lf 7315365931)) (node (lf 1843297) (lf 115455969525842) (lf 1843297) (lf 1843297)) (lf 3391835) (lf 123151745384472))) (node (node (node (lf 1188963496369373188) (lf 123151745384512) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1441222253865320480) (lf 8117477196528920117260) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 1657395039200706664) (lf 13087211544)) (node (node (lf 12013723795) (lf 120952655151112) (lf 12013723795) (lf 12013723795)) (node (lf 16174932169) (lf 882798990016725028) (lf 16174932169) (lf 16174932169)) (lf 909407) (lf 13087211596)) (node (node (lf 86441664369572614215221262) (lf 891820484734795844) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 104576584825608357357961242) (lf 7748515314347014651954) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391789) (lf 8265069165716397735952)) (node (node (lf 1974447) (lf 945863679390810120) (lf 1974447) (lf 1974447)) (lf 1892515) (lf 3309929) (lf 1135039055815114776))) (node (node (node (lf 1140957195) (lf 131954818023500) (lf 1140957195) (lf 1140957195)) (node (lf 1630279) (lf 891794094777729044) (lf 1630279) (lf 1630279)) (lf 16980549875) (lf 837765199141748782)) (node (node (lf 117657878806662) (lf 945832893937762316) (lf 117657878806662) (lf 117657878806662)) (node (lf 120410953375891) (lf 1098981670956531748) (lf 120410953375891) (lf 120410953375891)) (lf 8658067569) (lf 1080983770423492698)) (node (node (lf 4362346521) (lf 111063493050442) (lf 4362346521) (lf 4362346521)) (node (lf 6241869901) (lf 990895279363031100) (lf 6241869901) (lf 6241869901)) (lf 3440961) (lf 981870486713761816)) (node (node (lf 2007189) (lf 7748299120674179547148) (lf 2007189) (lf 2007189)) (lf 6778560549) (lf 3416479) (lf 109961632743452))))) (node (node (node (node (node (lf 155655) (lf 1008892084881031196) (lf 155655) (lf 155655)) (node (lf 65424633159703) (lf 765688905285795852) (lf 65424633159703) (lf 65424633159703)) (lf 7047274535) (lf 3408255)) (node (node (lf 5167620109) (lf 1008923977697722454) (lf 5167620109) (lf 5167620109)) (node (lf 118211393167559) (lf 81371108507668) (lf 118211393167559) (lf 118211393167559)) (lf 16577880279) (lf 1008901984982138926)) (node (node (lf 6107127827) (lf 1098955282677751820) (lf 6107127827) (lf 6107127827)) (node (lf 761939) (lf 107759387836452) (lf 761939) (lf 761939)) (lf 8658034753) (lf 131954482544752)) (node (node (lf 10805813393) (lf 115455701016658) (lf 10805813393) (lf 10805813393)) (node (lf 68725718605853) (lf 891820485607211076) (lf 68725718605853) (lf 68725718605853)) (lf 3178821) (lf 927837185984806936))) (node (node (node (lf 7158066364012550996100) (lf 927851486078681134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9224227823600260169882) (lf 1098955282677284876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846250155) (lf 1008895936393117712)) (node (node (lf 5301985295) (lf 1080987063388209228) (lf 5301985295) (lf 5301985295)) (node (lf 1053962173398212802) (lf 846758100785922068) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16846315739) (lf 10939367488)) (node (node (lf 85837127663781805736280076) (lf 12818104356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1761367) (lf 846770192460890150) (lf 1761367) (lf 1761367)) (lf 3211529) (lf 702640711002193936)) (node (node (lf 90068884532267569981440010) (lf 76973061799944) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123160135155868) (lf 909835983628353606) (lf 123160135155868) (lf 123160135155868)) (lf 3490125) (lf 8053587992))) (node (node (node (lf 1105927) (lf 102262635069498) (lf 1105927) (lf 1105927)) (node (lf 138551150198940) (lf 7748515293456293724172) (lf 138551150198940) (lf 138551150198940)) (lf 16175194287) (lf 113254932439064)) (node (node (lf 10805715085) (lf 1135039055815180400) (lf 10805715085) (lf 10805715085)) (node (lf 12249124504285601103884) (lf 990873289130475540) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 139104664395965) (lf 113263120769102)) (node (node (lf 6936696433977169445004) (lf 882810541734133802) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8120967255) (lf 846770195413827626) (lf 8120967255) (lf 8120967255)) (lf 3490079) (lf 109960827076624)) (node (node (lf 7315365901) (lf 7248052232) (lf 7315365901) (lf 7315365901)) (lf 843877) (lf 3440993) (lf 1135020364117164056))) (node (node (node (lf 5033517067) (lf 113257751363648) (lf 5033517067) (lf 5033517067)) (node (lf 1614019) (lf 945832894810177548) (lf 1614019) (lf 1614019)) (lf 111830139851395719213236274) (lf 107212853215260)) (node (node (lf 1220629) (lf 105012755988492) (lf 1220629) (lf 1220629)) (node (lf 15101141137) (lf 93465468026916) (lf 15101141137) (lf 15101141137)) (lf 2105535) (lf 1080977171206242382)) (node (node (lf 1269911) (lf 107764958167108) (lf 1269911) (lf 1269911)) (node (lf 121510733373595) (lf 7453367414664683094076) (lf 121510733373595) (lf 121510733373595)) (lf 3506479) (lf 8265123208911926280208)) (node (node (lf 63225610002451) (lf 1098993765584617480) (lf 63225610002451) (lf 63225610002451)) (lf 1990819) (lf 3408241) (lf 837755297698627612)))) (node (node (node (node (lf 1204357) (lf 8265123215508996046876) (lf 1204357) (lf 1204357)) (node (lf 33539064487979) (lf 909804095509135372) (lf 33539064487979) (lf 33539064487979)) (lf 135255904018630) (lf 89619861536784)) (node (node (lf 702640716170477700) (lf 1080987069293920352) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8486430125394151096454) (lf 945837291111497748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121131113) (lf 10939367478)) (node (node (lf 12550643867) (lf 860290892853379092) (lf 12550643867) (lf 12550643867)) (node (lf 7852417093) (lf 1098987168514752548) (lf 7852417093) (lf 7852417093)) (lf 17249050865) (lf 702640708586242064)) (node (node (lf 1335331) (lf 1098999263142862940) (lf 1335331) (lf 1335331)) (node (lf 68725987057741) (lf 909834884116725828) (lf 68725987057741) (lf 68725987057741)) (lf 3342661) (lf 113254932594712))) (node (node (node (lf 2483101701) (lf 95665565302830) (lf 2483101701) (lf 2483101701)) (node (lf 68723839311931) (lf 7305676342096147333132) (lf 68723839311931) (lf 68723839311931)) (lf 68727060930637) (lf 85764256006168)) (node (node (lf 11745222791) (lf 1135039055815114828) (lf 11745222791) (lf 11745222791)) (node (lf 51132458688581) (lf 7748515297854340235284) (lf 51132458688581) (lf 51132458688581)) (lf 2072701) (lf 117660831105088)) (node (node (lf 103914386186381) (lf 107758515421220) (lf 103914386186381) (lf 103914386186381)) (node (lf 103367511432038389123694614) (lf 909834881834975270) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3408145) (lf 702640714760290320)) (node (node (lf 1053937981793255562) (lf 882786895388639240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 778331) (lf 945866979670638666) (lf 778331) (lf 778331)) (lf 3490127) (lf 123158724870168))) (node (node (node (lf 4764803079) (lf 1135009369001230394) (lf 4764803079) (lf 4764803079)) (node (lf 516143) (lf 9002893890470824935436) (lf 516143) (lf 516143)) (lf 8855513644349823500462) (lf 117658683621400)) (node (node (lf 3422724115) (lf 12818087944) (lf 3422724115) (lf 3422724115)) (node (lf 12322920488879339913230) (lf 1098959680724369428) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1139548161054572732) (lf 113260637044812)) (node (node (lf 8117414155484147122316) (lf 882803389875388466) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 794649) (lf 909820590465564714) (lf 794649) (lf 794649)) (lf 3260709) (lf 1135017066924834832)) (node (node (lf 1433647) (lf 93465736462344) (lf 1433647) (lf 1433647)) (lf 1925349) (lf 3539297) (lf 1135024762163740696))) (node (node (node (lf 13624254603) (lf 119854821228608) (lf 13624254603) (lf 13624254603)) (node (lf 1613893) (lf 76973062553612) (lf 1613893) (lf 1613893)) (lf 16577880275) (lf 927831143905607708)) (node (node (lf 10537312389) (lf 765688908842614796) (lf 10537312389) (lf 10537312389)) (node (lf 131956429406352) (lf 882808885621522468) (lf 131956429406352) (lf 131956429406352)) (lf 2023663) (lf 981902379597906006)) (node (node (lf 1564823) (lf 1098986074036666436) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029609626) (lf 882808888305942588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359035) (lf 1134986279257047056)) (node (node (lf 1466517) (lf 666609713080860684) (lf 1466517) (lf 1466517)) (lf 7852597349) (lf 3539313) (lf 85767007764508)))) (node (node (node (node (lf 1204359) (lf 1080949680529866780) (lf 1204359) (lf 1204359)) (node (lf 103916399583387) (lf 1098955282677268492) (lf 103916399583387) (lf 103916399583387)) (lf 1621361843598311524) (lf 837759150552727568)) (node (node (lf 85771571798148) (lf 138551887888504) (lf 85771571798148) (lf 85771571798148)) (node (lf 13490503876) (lf 8117333085738890510356) (lf 13490503876) (lf 13490503876)) (lf 8389615675) (lf 107214866481210)) (node (node (lf 14698111115) (lf 909808494965243924) (lf 14698111115) (lf 14698111115)) (node (lf 958557) (lf 115455969345572) (lf 958557) (lf 958557)) (lf 3162371) (lf 109960826650640)) (node (node (lf 1400995) (lf 134148204101727) (lf 1400995) (lf 1400995)) (node (lf 6241755165) (lf 945863681135755332) (lf 6241755165) (lf 6241755165)) (lf 3293511) (lf 1135009369000722456))) (node (node (node (lf 4630618117) (lf 138551887888438) (lf 4630618117) (lf 4630618117)) (node (lf 4362575901) (lf 801717706465624076) (lf 4362575901) (lf 4362575901)) (lf 110016824881924623630630988) (lf 107214866432024)) (node (node (lf 9346855575561) (lf 1008923972329013334) (lf 9346855575561) (lf 9346855575561)) (node (lf 51132458688525) (lf 9002893894868871446548) (lf 51132458688525) (lf 51132458688525)) (lf 114852675792889672121417788) (lf 123158389325888)) (node (node (lf 121506840682645) (lf 6980100132) (lf 121506840682645) (lf 121506840682645)) (node (lf 135804116066455) (lf 108858899480614) (lf 135804116066455) (lf 135804116066455)) (lf 3522835) (lf 8264925050528321617936)) (node (node (lf 2885984269) (lf 81371108376584) (lf 2885984269) (lf 2885984269)) (node (lf 1827035) (lf 1098989367538286666) (lf 1827035) (lf 1827035)) (lf 3408215) (lf 113254932774936))) (node (node (node (lf 13745036271623) (lf 123158724870208) (lf 13745036271623) (lf 13745036271623)) (node (lf 1441222253865320508) (lf 891789699281633292) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1657386792662171752) (lf 123151745310744)) (node (node (lf 10134659219) (lf 107758515421192) (lf 10134659219) (lf 10134659219)) (node (lf 16040714439) (lf 6979633188) (lf 16040714439) (lf 16040714439)) (lf 1007727) (lf 123158389325900)) (node (node (lf 221207) (lf 103361073111100) (lf 221207) (lf 221207)) (node (lf 67626206978123) (lf 1098971775352274986) (lf 67626206978123) (lf 67626206978123)) (lf 3309863) (lf 79172890886160)) (node (node (lf 16040452267) (lf 103361341259784) (lf 16040452267) (lf 16040452267)) (lf 1925351) (lf 3342691) (lf 123153356161048))) (node (node (node (lf 13624369291) (lf 1135039055815114816) (lf 13624369291) (lf 13624369291)) (node (lf 1026930679425286276) (lf 765693303332306964) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2007157) (lf 1080953531236483100)) (node (node (lf 3691192343) (lf 882782499154460684) (lf 3691192343) (lf 3691192343)) (node (lf 6107586579) (lf 990895278289027108) (lf 6107586579) (lf 6107586579)) (lf 9445859000902036996286) (lf 1135024766928781398)) (node (node (lf 4362346525) (lf 108858631249990) (lf 4362346525) (lf 4362346525)) (node (lf 53332555817037) (lf 909830485801779260) (lf 53332555817037) (lf 53332555817037)) (lf 3350935) (lf 109961631989784)) (node (node (lf 16443138197) (lf 7231790286609372577804) (lf 16443138197) (lf 16443138197)) (lf 7315693637) (lf 3187075) (lf 109961632383004)))) (node (node (node (node (lf 1335435) (lf 1008901980485582894) (lf 1335435) (lf 1335435)) (node (lf 7010609527555859234970) (lf 891789696731234316) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7181262891) (lf 89619861962768)) (node (node (lf 3154255887) (lf 117655797940300) (lf 3154255887) (lf 3154255887)) (node (lf 99739700883462732043010058) (lf 7748434233061047418900) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16980599027) (lf 102265521111098)) (node (node (lf 51129237020685) (lf 81370840555540) (lf 51129237020685) (lf 51129237020685)) (node (lf 958485) (lf 1098999263142838308) (lf 958485) (lf 958485)) (lf 3293443) (lf 1008885487810838544)) (node (node (lf 10847144912192639614982) (lf 846753699786227720) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 123709890977949) (lf 9003002007648207601732) (lf 123709890977949) (lf 123709890977949)) (lf 3244363) (lf 117653516058648))) (node (node (node (lf 10000375941) (lf 1008908577555349562) (lf 10000375941) (lf 10000375941)) (node (lf 12685107357) (lf 846753703007846412) (lf 12685107357) (lf 12685107357)) (lf 7584211023) (lf 13422321688)) (node (node (lf 1224996691971784712) (lf 9298239996915272777818) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 59928551661581) (lf 8117513229723985657876) (lf 59928551661581) (lf 59928551661581)) (lf 139105067049149) (lf 13087211584)) (node (node (lf 103914386137229) (lf 105014769303590) (lf 103914386137229) (lf 103914386137229)) (node (lf 1108007568553853078) (lf 7248609318) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490077) (lf 900822189719633936)) (node (node (lf 7315218445) (lf 103358119837704) (lf 7315218445) (lf 7315218445)) (node (lf 12987084341976450695200) (lf 1098993765584797778) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490139) (lf 131948912148504))) (node (node (node (lf 1188963496839159814) (lf 131948912148544) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 565315) (lf 909804097522712588) (lf 565315) (lf 565315)) (lf 1974511) (lf 138549404860440)) (node (node (lf 14161207443) (lf 6980100104) (lf 14161207443) (lf 14161207443)) (node (lf 13893181585) (lf 891806189405683748) (lf 13893181585) (lf 13893181585)) (lf 115457138689183988937637950) (lf 138549404860492)) (node (node (lf 1319067) (lf 909834883244310596) (lf 1319067) (lf 1319067)) (node (lf 104576584825608357357895706) (lf 9002893911361545863218) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457325) (lf 927820696129224720)) (node (node (lf 1974417) (lf 107759119400968) (lf 1974417) (lf 1974417)) (lf 1990891) (lf 3342697) (lf 138546787581976))) (node (node (node (lf 1140957189) (lf 13422755916) (lf 1140957189) (lf 1140957189)) (node (lf 12027736550504854511682) (lf 909808493555646484) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16980549861) (lf 95668450885678)) (node (node (lf 1677893641) (lf 990868890211549196) (lf 1677893641) (lf 1677893641)) (node (lf 1089990970954113218) (lf 909834881834975268) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8658067553) (lf 119859854639194)) (node (node (lf 6509830169) (lf 111057654505546) (lf 6509830169) (lf 6509830169)) (node (lf 8389369947) (lf 103361341620284) (lf 8389369947) (lf 8389369947)) (lf 3473729) (lf 1008892084880637976)) (node (node (lf 16443220117) (lf 666609717644263436) (lf 16443220117) (lf 16443220117)) (lf 16443547845) (lf 3506557) (lf 1135017067730141212))))))
set_option maxRecDepth 524288 in
private def p17065 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x95e124825684ab092412a427184be09c2140c26105010a0e130828284cb099417d435f875e0d7a166c3b305990d6e1d7835a8a6f161429b40d58b0a03522c1c5850b0514d62c2853482bb17340ae453f8b9a14fa2d3c5cd0b4d16be2e685ae8aef17342df45338b9a14ca004c5770011154e2bb85528a5715dc295451f8b82147a2f4c5eb0bd116b62f585ac8acb17ac2b2455f8bd6157a233c5f508cd16e62fa85b88baf17f42fd45bd8bfa16f22d2c5fd0b4915c62fe85708abb17f42ae45d18c0a1742291c6050a4516ee30285ba8b6b18142da45a98c0a16a22b7c6050add15a630285688b3f17cc2cf45498bee152228bc5f70a2d137e30584de8bab181c26f45d38c12137a2e8c60309bd119e2f884668797174c1e545498ba20f2a2a3c5d7079515162ea83ca82bb151c0ae45438a8a057229bc54902b9148e2a1815c81ab14dc06a40098a46002228fc51f0011146e28d80088a2f145c0044c2f80862fa2108c24b0421084e125821286bb0ebc1ae432f87620cba165c3b305950b3e1d982ce853f098c14f42a384c60a8a14ec2630539088612882209797099c5e54c2d832e30ba613c251184d30061368c2c97fb060c60445f98a1a17e2585c26b180116861358b0a877709ac5fe43b784c2168213dc04104f509de133827683b3094c0ec42d987760b620d5c197035506be0cb81ae835b065c0d64369876e0da2139c26704e50aa613582a8854f09ac15342ff84da0bfa113c251044d087e128821e8363065c0d8430184da0c02148c26905210cfe1dc833e867b0ee419e41eb833207aa0d9c19703650a4e1348292851f09a4147428d84d20a32155c26b05550ab613582ac860b09b4182433987720ce219dc3b906750f161da83c486e30edc1b8436d876e0db21b5c3b706d50dbe1db836e982f065c60b4b3b80862f8a549cc3715260c7459a456b8bea15aa598cb31167502be0cc84a5093e07aa056c0af015a009a557c30b063e0c6c557430384da0c0a61bc31f06362a32598cc37151e0c945984c3786260c3c5464b95864a0c4c5ca45418b0a1502110c4a504411f2e1a8834d06861f2a531c2b1057e298a61acab7061a2e62619c4e309d21322181c475060530ae61587f504561faa59dca9316760c4459a430381ca0c0a618c7a704561e52617c26b08520fa2111c2510445156e2bb855a985b036c1824c2b846208dc4204c2984da036c1814c27894a088a222c50f0889309613683029847101402784171843017460fc5dd0a5317042944c1d813e074a112c2510449306e12884a504493066087814c982f10a403c81b0982b0e8c1784c1387e2105a225c44b08920fa2536c74701021fda52ec34b06922242524ca5d182629241588a6c9827297460982af1499304e15a8a5d94c2297415d8a44973b0adc1598b9c8b1b17042c644ad87ae0f642564c118882093c04f81d0981f13f424a842f070612dc22c8c0d8bf617f42f3425b89fe09240c2823904b5302e220843108b10966280825898130eb428483be980f10c421988aa841309341044c058a4e16222fcc2490bf1300e01882709803044408682a897ff15e42b0c6050ac114ee2fe853a812f128424f83e88127024c006809697fb01bc1554bf5884a0aac153801f094e0fa25f7c15901792fae25183a109992f9e081835e961701bc1564ae1875a06142fc83bf14fb16042e5c5cd0b9517e60c2825c8bc700fc0148026888b111427b4151876e094425584f6829f053c0af81508bc30fcc0cd45a188120144142459b80b6164e2a685278bf2149a2c8c0cb0121155625284f68a9f17cc2f045398b3617dc2c3427b87ca0f4413d451d8a9e178c29c4277808209da268c26b085201e4155402981b2035c0b84005816a0014268851d04ce00a404b827b005e00b41ff8a87164a050418b8b1c8a3b00c40178b068a332fd42aa44d1805e00ac50a4005814202d42d084d117d62b841f6802f005a00a4048806f14fe2c2c53e840517de16442c985190a3a17642ce841508660012585c26717cd2b862688beb005e00a404b8091028204fc036806f00522f8c13a829516162b82587c3bb089a0b62570cae117fa0012585c59d0a3a164c5f78b0b062e2c3a5fecae1056a2bdc572c1bd15c92b8657081bd15e52fc656881bd15a509d6133827489a300bc0168a85005e00a404b8091027e01b457c81bd15cd133e26784e109a12fae018802f005a29ec0148097012204fc0368be595de06f456e4005800a000c5f545978b82165a2d0c0a1006200bc01580291416099c5f285a1142d2f965f283ed005e00ac0188bf114152fee2fb859a97f314642c84bf78b222fd62fb85d88ab317dc2ac4bf397da16725f8c02917e214642478bf297e300bc01580311416099c014859117de2fc25f9c5d904ce105c2028bf184ea0a545064bef800a000420282828bb714742ed4bed8a3a164a5f5c41d054109e6133827897d3099c13d4be7852a09d25f2c02f0056284a5f1c2670b430ffc13d45218a4216825f0c55f0bd614f25efc5f70aa92f76203841697b703045ecc5c90a6317ac2984bd781f203ec0134bd5813e02fa5e9c24904b51f361a7834d06821f325e8c16102ce05325e7c7c111520d2444f4bcd857e2d9a5e5c04104f52f265e38bc9005600bc4f74bc9978e26ac01a8998978f00b401980391335) (ReplayFast.packedGroup 6 0x17c628685f09a3b10c427e84589a37028421f82ce86cf01dc1b382ac9a3301b40d84d1789ca13ac2644d1586ee2ff2634c10302f2049a630c17718c10c0618083d118d1344e1bc87c298cf319c0cd4d118072066a0cec04d082e14640ce4d0f80da06ba686c52b0b31164e017804d0b25174e15982708a6f14dc16642eb86b20d5c2e942e985d6077c1744d0b801a0f3c5f44d09859e135417d4c5598aa12d2636c0a718d9116e285843f0302097422d857e9a0f036c1804d058a220e8c6554d03895604641124d018482309a2aac50f0aa916262c4841499ff01440ce4cfd836e273a1b4c4a306d133ee21482ac99f30e941d5811106e133de203804d03390a86032841d054133d62028ccb809e0a0a664c405082d25be171828e85430ae41504963938a07144d2491b879e0f34168828f002a0aaa488c035005e2682487c361180124361fe803d0335238e48688e311ea2444128831f12de0c64487896291c7243448d831d11c5249662f85238a4615e248dc315063a246c665831b124932260bb8c8892a3032c049490f828a3322486c90d12a20c74487490d99de2434481c1c312052436677890d038625aa678c0ff00b9243618e8cc1036a2432677c8e719de33c44954cf38a0e0972678ccc1125206f449c4cef925a07e40fd890992120c9449d4ced879e0f7c2404ceb801e00742c84ce9802a0242673c00f003a023a672c01d001e0242671c42f0a693386026805c99bf101c20a4cdd80b6307c20a4cdb880a105266ccbf30541312e0cd8c4b04e106ce1ef81b299af14a466a496792ce0fcc1f8892c92cf259c1fe8934929706d44a54cd5809e0172669c06d036533462c785530b7d333e017854b0b7d333621480790365319e6338414979f00bc2df40e3979e227407187b8990f0d0c6114c69801e2fa25e7c327179e0d1c1a587bc928b0f5c155493f87e631a42df4927819e145c07f852500b90496643812484ff101413f441f86c21682033c067083e0a8a475c92711d624fc0dc8944999705141288cc9898e091a663c3ff179523ae4938cc111d5331623684809987039423a81ea998309441298cbf80da06aa65ec405009e0a12609c405182532ee12981e091d725140e288ea997311b46004cb78496125c2e84cb58a1630ee0c08c3a9967160c26f4cb1830a060c3a14c6f814e31ba2c9c05d0157164c0cd40a9815202ac0134caf97aa0972656c4ff06f20bea655c1890789301e0c18c848a8f154c2a34a5d887e11622f1c06d032e178a461cc07118610d445348878f5e29744434ca9869a1eca653c4950c053296652888906a61eb2652c34706921eca5d9c10b028d2e2e52485eb17160afc5d940e386a62f3a06fc0e301be05c2651c38f07220ddc4084ca188661f7264fc10f047e051a62bc501092a0e0c62b4c9d84a2043c0b84c9b821e08925cec1850af22e7264cc22b192f068c61a4c95830a068c115849d02122e7410985710af5306e1218c1a992706145ce4c91893a04242b78212991f043c6134c7b8ba231ea5f7c1750a6614fc5f74bd997b202f2641c5090306320a2a1c5430179316e0bc8c5a896f125425b45ad8b5a1722419c0a1013e20ca301c4ff0c050dae136826b06d5323608b836e8b63020429a45378a6e16c22a0c541024d041608282108b13176c2c44291881a0a420a6c111073e0532300c1af035610a4300412381d2048a645c5bd0b8932265e98127190f14fc2c04c85814202f2641c43f014214d2640c5cb05f531fe085810d004d150e298854298fb16f42d54c7b8bca116260dc10f183531ae220809f0b8617242b085310bd2304463580bc98f3138c27484cc98ef140411c8c5098eb144425284cc98e716a41664487890e13da638c29b18df110c1664c6d88860742635c1bf08b131a620b8c678bb61532632c4a3073a1332631c09f088214d2630c101045a049a62fc23b04b1317604f80bc98b70e4c27f82fa98b3140462bcbd3096e31562eb857a98a715dc1ae4c518302021461d4c4f8346084a53ec18514f930e62208c38989b010413a4c398a1630e2625c5530b1d31262b0852c988f127414d835e988b029c1674c4389560dc2620c3ab06dd30fe04f8c3a987b00fc0474c3b97a62f5405e4c3997ea30de30584588c1310bc27e839b0206125414d84b70c120d7a300c11906dd15062a08600986b042424e82128c07180c17d4bef97de049a60ec11106dd302e21f82cc8c1315dc2ff45f3892e17cc22081a30bca15842b7860903a1300e2b081d088bb0464255836e88af117426a845697eb05dc5f3c50b17a52f6e25b84d708b12f562998580839b2f4c0e6855f0afd2e762868bd294fb14345e98a7d05f5116e2f4845a95c3134c5e9460b8b0617ba304c1590425181e17d86058b9617b20e9c44303a514f6298853c8c0712dc2eb85c48bfb060c0428bdb05f5147e28f85448ba705742e94535817a116429a85ee8bf712542e045f7814202fa2facaaf186917ce27e8c0a8be3092457045eb85722e72222c4a1088917861278c1c84b3092412c45cd84be300a2e0c3af17cd16fe0c885e08b0b09ac5fa425d849209720e8c24f03a1069e0ca81a6854b098c15243bf83022f5217dc3ad077d09fe130827e850b0984142420b849a082a0cfc193033d06760c9819c83a7093c0e942a184c60a820cdc1910335)) (q (ReplayFast.packedGroup 6 0x6fc56e4a2d945a06e450546fd8de60bcc37e4a2b955e28aa562c421054d22a659088a914dd2abe0e381bd0386281a515caaf141206e45154aaf838a2b6a2fac5f5155e0c741848ac499fb30041d08d7e98970ff401e8c4a99a32efc1888acc8c0f142430384589037206c6c64c31838228ca5f0c3f3009e166a56dc1bf038e2b6a460c8c1037e07144de4bc197ce206e305881a966f0c3418c8bba957f0c7c18b830b157d2c661848b1893cf0fdc1f88b20933b0fcc1fc83fd17410c4e18989af13660c3c4dc431386260c9418889e68627278c18989dc8acb00fc6bf422d845a159240bc81710fd23064ce81b9133522a60db8b5490eb269c67e89c690e701342cdc02f0b36066a42ecb07169606d45b7483990722e941858b9690730c2418d8bc08fe7013c0268a1e8fd7013c0268b368fd311d46c147e5807226ba3d9c3f903351e560188cd11a411e263d5878186a221fa2f2c5e50fda08c441c45ef8f2a1eca2f2c23704561f922b2c1011911048e062812282531fa443041239a8204a40fd812289eb36544544123848a090411481df03b613ac27284c906e613d409187e91a9d048e3d9883f0fe6217440f87a310e6040404384330346048c5f081ca89eb139427584c906e6077c27a85810afe14fc2f48a7d0aca1e0445480870fd515966998d9508720a36219881a8253350414681df03b613ac2728439099613341b98129030e2fac43a82df0422204c2b288c10bca29f41a78c308acb34cc1a685648bcb22ec45a884d11520a6c115843316f115962f2881b086622844228899105a32640d185730aca31b22f2c5e50bde15bc2c1878902fa363243acd5d03ee323a094cd410252204e43a87e986a2362a3d9c7b31af104a60ef84eb09ca132c2668d41074e35641b987950fd2204c61585810f0214fc094808711520d3c3e047e99a821e540ef84eb09ca132c26683a71ab20dcc21c85071a661fa440d84330be236561a887bc8fd317b42f785cb0b060bec5f38bf50fd1364e51e81c515f12d2651f8b49036e2bea6c8c34f0ef1356608c81f11a013506173828c911308c441d40958022007c04a428d851a35b2279c1a318d90a360ef81db09ca13bc0c582e31abe32941ce84f3051a146c3d6c7ad06a20d14444428d89de102c6ac828c89eb1e54409850717a513ce27a84f31a811dde0be81770eed363e1fe8d369adb32a46b687ae9b1b142c12e4d8b869a1e8a6a7c34f0f4d1e066a787809a8f08dc12a46058c0a115a630cd6d19521e8a3f4c22b0fd124fe203893e9717182c5f347898f121f4464c879290271e54409481b8a161162409c25504ba142c409481786a61eaa409c237102d1e563d9817d02ee1dfa094cc61025203a43ca47eb90263184426422f903608bc11d87ea9037206c116884e9493102c6a3421188420b4c153415782ae08422f5ca49171617ac16082bd171d067e028819e9b130e7c60e4d878142027c4184d8582fa05cc3934d8381ca0c126c0c39d099135b61a88d6c811f004400f808e9a5f043c69782229aff036c0784d7d85662ad26bdc5050a0e21ca3d9c18502f205fc3ba47ad8f5a0d0c3d9428d88160a32652c18b0789113e1e6844e910f32944434d798f4605cc3f94d778a16224a227c3cf089d212e0818101109535d6035806902e135ce020808c9ae3108c0d74d6f80ea05c26b6c34f112135ae01f80951ad300740784d67832e06643588d390d29359600a828e9ac7108c0d64d6180320a3a6afc3d907be113a2eac3b3188e12742ea4d5d821e357265bccb70af13576275823f1936051c2118d0e8bab16f42ea4d2b96f234ac5b74d5b95860c2455a4d59867a0ce407d828e9aaf09b413483389aab02cc0b8451b867e146c19c4c7d988e13ee63e8c70897313ec23d84b89aa70e8460e4d51803a005c0594d4f869e204a6a6c04f197a343402d4d4b86a2224a28dc0f9060902ae293851a80b302ac02c4d49880a24fa581c04f1606336a25cc3950971351e143844e8227046408983049a8b090c2664cff881233fa6a1cbb514de0acc5d04d4181be0c122a0c1030a8212da58acb07142a0acc58a4d3f8862218a69ec4310866220269dcd3311831f6c1a788c090eb1e9c1a788749a7304641134aff95fe2c5458382af1639223e3d8889306a6223a69bc04d1a5934d62038cf70a321052699c351069a1f52654c34f1951173615885cc93870ac44e142cd85720b32698c02d1381126624c82a2962305140494b03983e016a57fcb1116060ad457f4b1185620aec5884d2f83de051a696c03100b6301660285cc947728ec1588a38941f283c57f82b91415283e15f82b1141d34ae1598a3e9a5301b40484bb9974a2ee41598a72994f073c67b45898b1209c22e9c0370ba530fe1bc8ca68be708cc2f947cd830230fa3e5c7cb0f9931a61bd8c688aab09442aa4c71814e31c2623c109188d349e0c08c5c9a4b0ff46924bf5846e2fd2488c03d1221317e0bb8c5e829b06240a64d25807a09c2691c10f044d34861f885cc8b5b0d8415642cf85f616b416740c9803a003c064813b011d2dd60b3816102912dae205828e96cf13d427783b901f60cfc328c05302e10b2e05082ca8c9f193c32883e88e1f05dc0c0817d0e1d22de45b82bb05622dd245bcb6b056a2d9a3e6c7cd0fae1f341a288b69a3f10a403c83a10559) (ReplayFast.packedGroup 6 0xacc5cb435f84ce09ac13681f3085e1bf452d82bf171107ce134826b04da2ebc1948ba682a7054c1a1815301e607cc1af834d0de10d7e133826b04da0d7c37b83690da21bbc36482e705b6188c35f86e086bf08f41af415381e6054c37a435f84ce09b41af856916d22d64550830b03ee2dc20a9c53702a516ae4b58a470616293a2b6c3450cb9054e0f981530ad309b41af830906362d6c55281f716f514de11b85aa86bf099c136830d063a2da2104cb8906522e120a9c26704d209b45b4832916c904960928d6081e71a4c134826d067605b41358d5709de0b64375816709d20dc437f848301e618cc10485690af215b42d7857706e614dc38686dd18e2125414d868906be18ec0a986a98a020972349c1f30d251a961a886588d27355c241826904da0cec0b080f30c6608242b6857702da09ac27782d902ce13a41b883730a6e19e41d483510ca6192c6238d2f0c6d19e61a880250036008400986428bf70a6c2fd46338c660d44349453784d209b419d816d04d6355c27782d902ce13a41b880f3004a006c01080130c56194c319865d0c9609341a686590c820b9468282e70cb618c43218611087e040c14d8175014214da315c26904da0cec0b6826b1aae13bc16c816709d20dc4012801306a20d3c37f86eb0e061b3468282e701e219e436e862b01d2020c14d89fa83eb020464441f384da1a94184831d03e607fc0fa8a9e83e71a9418d830904ce09b42fa81f316c11a96133826d0d4a17d40f9826704da2d741858b5e8d4b099c13681ff03ea2a741868b5c8d2f043c10f426587620ebc13246818012168c15246678a66349a2e6c3f70b99186e602805c833f10240cf45c189d2132a2dec37718f916ae30d80250036008400986a505be19142d586b30d521b0c35d816718861adc134826d06821aba2d5cc430d5a1adc35486c30c761a041bb829b18e231f42d585a90d2e16f42e185c10cce306c0d08d408b8317042698d08988731a430dc63b03c2006c00980250042191430d8dc88d7709ac1368c428c371aec35b861b030618ec340826b04da021462e8dc10a5a068c2d4869718e237126e1c18301791aa66e184350d51372635682dd0d49371e0c18bd997b20bea6e1c26704da356c0fe883898d30b9c3524369873a0da231dc1db0c75181e0c18606948b14f463446bf8536020c522436984d609b41b446bb85ca1a9231dc1dd0c751abe19d86ae8c77371c3548dc30d5a1aec21f861b0d7e18ec6e485ed086611626e4c0a10a6616bc05e8c0b01060a6c6e486668c7705ec31d4dc98d660dae1cf836a8d7f140c35f4dc79b860bba522ca5b061229126e1c44d1b85371625486b29b8709a413580b105b12d4e0b3816102952d165728b7d168a06e457b4ae596a62b9458e4b53836a070c5a9436b82220daa6e0cc07189231b26dfc0cb0042004c04845138a2632aa587c0b1161d2c560ee81ae88e311c417f4a0f941e2c526dec3a70bd50b3e0bf80a708860b3a6aacd751aa92676236830480e701c4039842a87fb26741fe8b0707da2c1207cc0f906792ac655b8317156136ee18e831b159d2e8e559831f174516261f884070b1134260bc837b05f5303621983910c0d12ce0508d0888ab12cc606845480f301e421481ae9b7311ac1824db780e60b5415449459a1a335248dc91b05a209e4005800d128a0a3a66bccd70aa136d62368d6f86c20c125eacbd50175121e1dc84868c070e3c3014ce389fa338a0aac0871911030619b8292817702ec0aa80c0963f0c6418f8b1e99170bec645835e8c0b18145fe4c818a123202534c1ab00e235ba322c6a90d4e009a321c6450c86009a516ca15036a28ca424c239045621224b5c309063629a244fc433086a231a3dcc7b9113e0d143e047b986860d443dc4947832e0762496ca2d16962c1c0db8a4c91eb24b46da88f51982251c0dc896a9b6b24b40e2896a9ab7356c18e830d172d36ce0be81810e3d045e1948cbc80c314042188061186d045608b81149b63046425582229b5f2624188896c9b5b0f541f384809b570ffc1394da9863e247a08ac115004d369e18d8317061625941b089609887128c1b844a98232310a253c4a709520fa26d2c011004603c26b4c00d1ad1368e0ef809280070ecc1d780029b4309fc46c4d9f863e23326cec0371b2e14e41384017802e03c26cdc03f01210a7e0378090800716545fc859f0b0e0a7c00182709b2f0ecc1d78d969b330ecc1d7841d053909fe1d983b104fd365e032829e9b2b013c14042a3883a0a8a02dc02b00b533ee03c8cfa9b17004400f809088d711c423784f688d311ac23484f69b0b05d411e8081024d32be24a837f096516c60c0823917a512d60ba85b083a706041158bd2817f029c0e9406189ae12d202fc181195e02fa000c0610002017a6c1c40d09ed35ee22088269af3305c0ec4d6183022f4a6aec1a31a81147665780bc81d700e40cd851d01d533466688ba287bb0f746b04d59887e2f026a9c0a1196915060ba823d010215026a7c04304e9055e2be85790ad615bc0ab82089a8331b46378d338b5e159a61bc50b186e095a4f3c50909fe21da2e9c3f10ba50ff61fe89e68acb05042b24c8f82f63612622c5031af52dae2218c449693128c6a94add8486323a175c3af05d514de1d9853685af0b5c5b54adb94562d22516ca2d038a))) (q (q (ReplayFast.packedGroup 6 0x4c08a4569802631fa054c0130151157e00985e28897004c22540978026025a29bc01317ad009e009802687d3004c1f4453585720afc59744e18372071450c4449940a112456c4483940a11260df8ad087cf2ca40db8a2484d30c5c1344383870617ea1bec2b31b39030620680c086bf0fcc6884231830a36ca110c50d13cd062614a891a815b004c0e7808f0159026618f8b36812b065c1f38095011e02640d180cb032e28ac2414099813202540cc81970312088434c84330196120c0da81bb142902660cc81970312088404c81df012b08c41158231092a025435a863906a61af204ac189012a023c00f83e305c21a9c15586ab16921ac41be8c7c846306640cb818904421a7c0cc81970312088431a80950332065c0c4822106a6341434d42098a12082204ac231032e025456d42318332065c0c4822104620d7c3324231831202540cc8197044208c42248694896b1444632449d8d2a04043324495811e073c0f04231832e08c456d4483832e30c4574444986be2b6a21cc0870c3d06260c4819707cf2b6c0658d8a83130f9c0cc8197047208f40c486970cc90f9e32f83510e150f962c0825487c3124c24a84971acd081e2bc85610b02093c04f81810bc2081c0ae430785260a5a047c30703b6023a113c4311781023e1838227011e077417743db87160bea1e9c5010b61017e050805e87330e2c53e436b8332065c691436986d21be41c0867486d30e341ba867286bf08ac11b866286b706046c641898d8208cc34a40998d7208ac34e408f860e023c0ee809882a706046ac409983b60f8c113801f0556362c0c4815306b634141af808501310d7e3098087013310cc113819714c228cc50a81b506be0a6c31086ab0302026465a435f942a065c51981b5044e1b8c3128d530d610d6e1ea8011073a2fa42f5415387c6362c00f82ab0c521b9c04283e700460f540cb801117d217ac4968309073a1bec18281528313089c0c48227032e10cc1ad8085146628540da835f0dda354c360435f810a089c27e836906be1aaa1b4cc770302026604c8bc10872251a1afc43f0142354c29a817b0c710d6e31086190c5a10fc11c8bc102fa183a0c4c6290dce1ae438480a118ed023e18381db060e023c0ee822705d9023e30f83070312023c1ad81dd0db10d6e1ad85030db50d6e3358307044e1b3c21f80a1032e020425a8aaf196a1a9a0c4c2270d9e0f540088189073e0e8c36986df17d2077436c843f09fa065c6c584311a3a24b42f3831b0bae32ba0c4c18905ca1b62113c0b1089a251a0c4c6cf087e0ecc0c4861f0332065c347835b03b205a41e28d0509f2138436f86db0d4e089c242818104ba32dc34c435b89ca32aa183c35b03c20c1c34382e70d050c1e33f8685060e0d7a1adc685060e19fc1ad868706bf0e2453e435b85ca1a0a183c67f045608e433e82f30d15088e08c822285e706640cb82410441084e22481d88213042424e82130396157c2b9426d884e343a135c14100de30f2134c31b06162e4a133c317062a0c1c5cc424d87020e641c688bc844706640cb84ab044d08260c18c6283e7230443a41e38492040c492416d8062186a0aac085180d046e0818385046e0552055cbb914c62e4415c8a4e804b22dc5bc8b6f055e2df2010c0ab00b9006e5fb8cc880270084134826d004a0cec0b080131aae138c1e2801a804b0f941e983e107b614dc012864e81e732042f640139b7e004a012c3510de900861a7836a80371a94381401381e6006c009856901e5006e133826904da008400d80250572046c523402184d209b401081f30566299c1948a568027004c079411b8652290a012c26704d209ac136820880370afc158801a8043099c134826d172e0ca45c3401380260b940104013802600861a2864080270d14009401b84d209ac1368a510652296a009c2e705b6009400d8021002609ac13686110c86192c08d8d0506d218c4329808305e6054e14d8a5a8237006c00980250042190c32d832704ce09b4330835f085e03c46ad40f381e619e436e40f382a603cc134826d0676059c1358d5709d20dc42b640f386b6054c1f283d304ce09b4079811b02da196c330842f090220e20b6c3e507a6099c136835109021c34349870682373414111863081e7054c1ad80f303c6046c0b6822384d209b419d816704d6355c27483710c560ea20b6c11b04d2355c277826b04da0cec0b682d902ce13a41b88633049a120c1b9802504ce004c32e86530c96196c281843f0baa18dc11182290c12198426380f10be90d6e0a9826904da0cec0b3826b1aae13a41b8835b0adb0e94315865906d70d3432e435b85ca19041a886cc82a7054c378856d0ce20d6c17286c886b7341437b836b0dde1254368837307ca0f4c1f0826707b609ac13686f3085e13f441c8477195e17fc32785770d120d6c1848b8e8adb054c37886c905ca1bcc17386230da215b416d86e08adb05d4041843f0142338c05e86f70a5a0da42d486ef0536302a0a9c3e507a60f841ed856c81e703cc0a985370ce218ec37b83e507a6099c13686f509020d3436486f105ca1bcc3688693885e20e2344c34f0de21b241b582db0dde1b4414d86e08c770f841ed83d307ca3414378856d869e193a2b4c3410dad14de1a1856c86bf0dac17282db06be194c133826d05361ba4179842f14ce) (ReplayFast.packedGroup 6 0x14ac25344f788da30b2269c0411a5112de11e885a893b01342038cdc818f0e3404840c3818e030c0b84495892a28541f68a12892b0fcc1fc8a6e88d7037407e446987f6344221cc43908d2295c0db8b4c88d306e40e28a2e888b004c1b74439941a2c340df8ade85230cdc148440b9a061fa21f1c511073a0f1216bc359031e0b5a056c0ad03b10f861f78bdc87b704ac0b8436d9a7a21f421a889485570aac154842506d9063e0c785d487ab063c20543b9831e35521dac18f1b710e660c78a68871b063c6ba4387831e11aa1c1c18f08d10dee0c7855486f3063c64e436b831e157a06fc18f01bd0da60c784448053063c0144359831e13da0b8c18f02e10bce0c785d5051d029665180a4853701e422e424f88121522101cd0d0405088e0178ce084070ca41db419981fe308a0c7c3b507721f2a093c24901420f4c0c0852282430e2c3b4410387160dd445240cf9a261eea052c0a5101a0de440240a586f60e4c45240a3801633a2033c27504e6002c1e6828e803f29cc0db8b5680330d341a7878a80230254114808f00ce006431682f3048a186430b861302ee040400885750b022b846274011811e040c05180a500320254033862d048a184c17986170202068c30c8177003e0044046860d045206640c781970a7e049c5038a29024200e406785171466152c3d941278032019c3168095048a10e4309410380320254033862d048a184c17986170202023c0d1861902ee08a4127829b04aa183c30a857901ee15840ae84dd03a10066047809f00320254114801f0022040c1798245011a080c0938369012a0914285850d0cee0b8433a41d38346027c2b3858103a5049e04a810305e6091400f8011011a080c093801904460dac1ac858086d702541148c9317ce1a6c170869c86b30204333808e8447020404a810305e6091400f8011011a080c047809f0202199c14d4203824e023c04f824f0332065c24e86650d2a02040d1829b11de28a450c815d04061a32093c18102ea1992081c06702060604360410380ce02541ac86a1044608fc380867b02060204360809504520dac2c0853f024d0dae04a822904a9049e1c0812686b3019c047809f03461b041ac852d0a6215842bf81d383a213540e94359811e317404286de8537023c0d180950452159c2ba817983a2135c62740678032019c16e849480cf00640bc849505c21b1404a822900ce1ad41f084350306180a033c0950452023c28087cd040e019a0bcc0950452023c30f81790c5211046078625044617820bcc61f0032025411482e10c4e0e3c0bc4207871e29f2033c0850da9008e0df8b248033023c103809f00ce008c00c809504520d6414d86650a1a0da6628866a8537060c04a8229011e0a6c0408c5d0a6217242bf8c5b19261b0434a84a51acd0d66047809504521a6c33a8081044605d462e86f90a5e040c29d8369024d0a6e0c180950452023c0408a4518b9081e03380230032184c3138617044618941bd8095045205e653e861880cf019c0118019012a08a404786130c42189c0bc8101034631b42b385630b9615c462784d3071a0bea033c0230032023c03386e50cea068c0ba808118da312462e4067811e027c01180950452019c33786ab0a1a15ca033c0950452023c0d18dc118da02042b08b9d0cc9008e00c80950452023c01186210c4e18646498a7d0b0216bc637829900ce0e2c3164067812a023c1218b490c2e32543124023812a023c011820700ce1c1437282430d36068c6a08c6d0532158c5a4857119321be2033c08f013e0254114850d00ce31443674067811e0254114850d0f9a324c2c08533077e00ac2bc85610b5e29f42218c6f16d631b405f82b700ce0d5c1c14067812a08a464985830a1a0eb4047824f09be0cac1db85950b3e0dd40334207812a08a404786ab0d82090c34a81a31a8231b414c8563169215c464b86b08047081c34880230d19081e04a8229011e093c14d86b50dca14041d984430f9a35842c085790af616bc2b085d718de31b41c3869b06d6088c24986f9037e174425b8359040d0e1e0d1808e85370254114839905350e0e6378b6b18da02fc03385a30b3a14ac5f68cd506920eda14dc183012a08a404786ab05361a5411186b1195a30fc2e185c90ac214c463681bf180d0a6e27f818307b6023c2e1856109e5008e04a82290731006624a8023003200441ea82e504f2007c04686c5032e24b41f1801f055602542f584c7063602aa00cc0230032025412382230705006601180950452091c111838709f6150414d86df0cd6006429e4541811e027c3768c770d9d14f62808540870f023c04f86650d821ac40ba808102060e1c05e853d1b0913ee047809f012a08a438086730a0215ca1c1c08f0c3e184c310862d0c4a13ec1c140239b160f8c00f82ab011e073c1ea801103c20b9413c86c5012a08a42f5839f0c3a1a8c365829b0d8d006604a8229011e008c00c801f00221914367861f0dbe0f4c28085790f9a15840df8c6c8bc317cc30b45d580aa19422a0c3870a8116c60418bee8aef0e3c6044573810230ea14dc0a103020214628829b017a1354639852c8adb10fc2198bc08227131c2368113184d106e0bc8c0c883300c465e804f0b322fe429585d900ba0d4460943c788360f1c20c44a7805a33c2205c40b1b05004e00984a6822b)) (q (ReplayFast.packedGroup 6 0x35da365c1b503862d2a360c9c3138d185e30b8d2a8c131b1c36086090fd6166a364c6c716420fd459146c787e60fbc1f68b24846308c43fe46c58ff60e6c44a46c38ff2215c08d888a8ce3071c50946278cfe123c3388b83038a290230cc8a90c32189c45443fb83361ecc1fd46c1891e27b2304c48f164906ce0b880dd036508c6446889711261824441417f846205fa35ec2310d7a05ec3a246bf837228d235ec23102fe1e8a35dc1b916851a8e4f089db05722682063c0930276031a0bfc18302fd1a86049803f0d41113622682ee8bf71c3c3ba437586122a02126c24d06e906ce03a81b2825f04bc2fd42cf83be0b3a1bac3750d45152621d843d0a910dfe1bf83d118511a4e34981e08d73021c042872c8d6f0c6c58c4337866e05c2305c60b03c11ad652483388d670c3418f8b7a87b3123c1f78cc886ff341c08883d8824304841bf46b1891e0f8208ac1150025192e6b48d7f0c951abe01f80f0870b1fb41c288548d5b0d0c38e46ab80e2014c059437f8eda0dfc3b3426984d2121a222c031007626aa1eccc291a0e0f6422246a795f219c62478afc8b7b17c433883530b7904de43e88510fee30e4412412d826e04b40b846a5891e24fa2f0c48f12a911c6251847089d71e641a8885884d313ac2f0426784ce09a2205c40b1b1913be27184ee84d309a45cf830917751a8e40a837f101d182e34982ee89df13a427784868817182c22b43938816330a08fcaf714f2047c504423b84760e4a350c135018d0ee609d813107710c4618882b1057e296a34fccd1172a2b041878ab28027004c1b846378c6e22243f741eb809a101c0f5469d839e34d2347c7530102201a316c097099514be2978a6c8a7b14f431687748a7b08dc29e462d84721e0a1d2cdb107491896312862c89eb00c42c442338d1e1ea41198790819f1ef406785f0882b13d41a7834d0f8107ae610841481f307ac66180f8846b0e1c17f422f845e08d22f1c3350bc51a6e0658b108d332b8c50881bf162d02c62268b0f016235e234ac13f0125146667b851907c11a4e22680b103b11a460d68d0b03551a3e11c822b0f2d005e00580168047285c0118aea8d1b032c269468b8f7e10c43e146899a7e217a343c0cb1a511a161a888c48cbb15fc2f4865c8d07075c6b840f381e6115a32ec43108ad0dd6126838b06e908d632e8841046a21e2301c30d17120ae452345758c0615d2340c1c114dd19fe6c98b7e8cfb292c58281c5174108ee440885104761fda33dc3f3080e319a33cc679177e0c34566467986160c7c560467786160c7c547467586820d3c3e7467391720d143ec467190ce20844378c7d108119be3378343068a1e9a337c86b06a21e7a327c2550be2193c2bc43fb87f62f120ddca2b037519ae220843f0fc119965e281c514e119863308b088cc70c2c523466186162c0232fc31d06122a9232ec22f0fe9051e0b38146827b04f409981708273025409f8da481c304e4097817081bb037407045e18be6025a2eac5d50bc20ae415f8aac854f108415345ad87be0a9a212c5ad07be35ba210c421084900d601e80348a6b2ccc29a8a1c8cb7135c62c46598a361f2a0d9c21b036607aa319c0370c6500d601a803913ed194e67d8db11999157e2af8358828f05840a341278766049a2b9c2370ae5078e0bb81e28183015406042ad86c20f3c156801d07a20c12328c2630d0104960ba812488ab13f422a41e3875e078a030c23900c107d611b81f48967060c2594603862a180a2bac5751561180e18d86028c9f228464888448b7b1e843c887a30f0a16f43ce40e181c205c2052c0a514f909662808c5504b1192e29b833c8c8b19144d182b1134d191615f82b313c9184606f83b4890f121c1ac41198a1e09042528611099a07c408c8d008117143c266407780ee0aa2044c0890116009a321c4a50c21190627584cc8c7703b407780268c73141c12b45fb961617ea31bc22b046e1f9a31ac02901e11206283822c87070e0c2404633807627ba318c3e90be712242f9462d8c42271a02cc02f00b10dd61ba88108c3b187456c462b97e206e40e18b268c4318844e743e787ce2b62314c03d0b11189e0dc81c51461073611c81cc8c470fcc31146258c4a26f40de89be8c4b06e40e189cc8c4700bc58141bb95b628b40dd81c115d118860da89d6823304641d3461f848e07b42a0461d965206d4596461b884e06b230bc6171475186650981bf15cd185e15c8bcc84f306b40d583cf04f10e4e43d88810fee0e4c43d8a7d10a1085e10c861304a20f54309821705e51856424883b0466218a309c1ad03560f5c6b246118a1e132a307c8bb116a213463e88348c1b205c43d46038aea2b2213cc00d04f114fe29f83988433109c10c4541895634e200ac0150a81086610c81ac898b0e1c61242cf848a024a0c3c8230f520b3c4344149830e052225fc4bf098917ee09985ea890f121c24483e88be70a24207412186ea04820bfc17f0e29157e1eb855e8bc7037c61244c5898a0d622f0cd7d157917564fb8a01056227ea2e5c435194115d618e831f06322e7a2b3c1b107be07aa212c42506b1157e1ef848a8aab27845f08b868a83007407e453f842e05c229ec23d0f510a4602a82908a7700c41f88b028a5f021c0428728829705a40b1814a896f148c25b87ec8a4708e411b87fe89f7) (q (ReplayFast.packedGroup 6 0xdaa00ac0150c010b3628882cc81bb09bc06e417f8d7a0ef40bf408d807e023409a816507b50b5e6d2864a859b128c6c042af82e605d40bb8714851f0cf419d840d051d0a6e14d850b0a0222ba14dc85f09fa218a064c41f06c20f7c6db83050192037a148c9b9159a2a2414d829114050a6e14d8acf019606e454d84d30f2a2ada14dc2911406032c56781b903862a6c55584d316222adc15d8ac8852307145674137804e063c29b8b67026d09360a084ce845f05044a8416583fa23ac0fc816512562554469824d005e24fa0b2c4e709da07f42658cc104a20594148822f02820f14409822b0472213a148c291091e252c49a42919276070c4ca424d8bc2256a082c49b03d204120b5c16702d614fa11dc33706b108c611881c50386286a118cb2d03822892113c50b04921214659835a81d7028c1dc809280af13bc19c4007800e015c075422189f6166210ec2951899085e02784a683672f541ad41af85a20a5a0c3c4e30b8100960c38024832f12946a2418795fe1b2c57281b503860abc5a740d781ae030a0a6c33d0f5904de19f833b09c613a41b783b48267178c0b8412f86761f2a096c12d063a0dd2096cb01061a29ea094c81b0b0214cc2d782cd017903be4f98a01037227ba06ec0350c6502be27286408157037c6da4029873e32aa00bc43f0835005621381ae8027004c0f781f90196077c06281db019a00a400b80ef0376194c057812d002a0e940d68d630c360f3c1ef8be901ba33f4055841481bb145467c85e306b100560ef82e305ce05346a783a3078212b400a80ab8c2e283c05581c10cc5005600a8838815f2f4460c8398802f076c00981f9019607bc00b82e7015e133c6b483a7037636c40d540af802e0b9c00980c5019a00a40ed81f9019607bc07880430376194c057401783b6004c0fc80cb03de35a400b8d4f080204a426781bb035e06ac1eb8db101ba0e9a094c1bb0ca606bc0d583d71b620ea409486d90da104a62f5823a81bb0254288862c815f0eac2f58414814b2bbc595887313a501d64e280ff1509019e4ff8055863e29c200cc6cf178500560ef85cb06a21a0a009c0c503b6032c0668015014a019c0dd8d6d052a100400c8079012a08040d9807500aa11ac1448333002636f420a406785c60b9c0528015019a032c0ed80c50376184c057851100cd02be10080750366087405740678376006403c84b70c4e04cc0338616814b03140ed80cb019a005405280dd052a04a40918575097e122c2fa4129852a0b7c114827d03be1454094892d0aea0dcc6dd81df11861a2421a822114fa061a094c29505be077c10c853f07aa0154060830706b20ccc21186b481bb02946b640af85220b5a052c01505c60b9c1ee80cd0196076c06280b5015e327c1228613014a18640a486c700ce07cc022812f125a15a40238d2c815f0b8c17380af024614441f18067025102be17182e70452077c057813301ba187c11840dd842e0f0406e413383be1f04430882f115a22c40be8441044d02be17182e703be02d405781370782085c30c81f30c3e1b1c2478491026504de0ef80b5194a13e406e861903e6187c363848f02670f4401188731681037603c80670bd502be173822903be1b52052c3c1027a04cc1cf80c105e500660a38399028e0de200ac015019603340ed80c503be080405281bb0366051c2f78d6d05be204c20a8d3b0866206c21f8441003220c2052c0cd018a080406e80cb05ce06ec0d981470da2144405784ca802b03340ed80c5002a04dc14b81df016a02943068433111d04de0ef80b505ce15d41e080a506da048c1f181298c2217d2052cdbb0aa9005606280cb019a04dc5e480a505be0a6c00a811584821a42067c89918da20b200acbc9016a0a6c29f8079043206840cb822903be14541268c9f002a06b40d58d6306b203ec5ba83d7079e003419a811506e6033c2de860f1186182434c40cf8252033c0be864e853702d419183270f9509360ef81ed0452091c1d58d3b06e2093414d854086e3077c05a856708661a22052c229019a032c06281df016a318444383270646086403c853f04f2059c11f82411882029411d86cd0d850c8e21c86191a9a07ca09bc229019a032c06281df016a0b9c17183710a220f0419180790a7e09e45ba845d06da159c09b86c5070a1ddc2b68d7b186d0f4621a843310ee206408d88be8647077c05a843908920db4028832286e30b9c06580cd018a32943d6837101be09cc13a83cf07a2003418281af073e0e7430f4371979202d419d83390abe059c274807904f20dc411f824107511a665de830d15951a2e44f8683916210c445645cb83be172c0ef868a802b086400a853e8abf10e430c81f317c235341948698802b0054341855f035d112621c861903e62f8422446d985ce25ba2aacba10aaa2c1a344c8c314fa1a2236bc64501fe1752183c2df060d122e198840d08de122a36ac36d026d12b66008d5f07690e9656e83a485e70bcc25682d68da3077c05a836d096e1b4457d46b7894a1444265466392d6198a330c6b70cc11a8e2888ca48c8b191435146d380ca0a8a368c9d716fe2f845b946cf963606e45a843238ace1b3c5e2832315951b3e36386cf064626dc2cd8a868d9f2c944f68be11759159e4f48b1d17562f845e1421b838e26fa03ac07501ba086c2b346cd988a) (ReplayFast.packedGroup 6 0x9ae14a826506be0ed413583b90382254a1dcc3a3042f1664295821684d70a54498826b07450ed60fd801a86bf0a5446f88d111b209fc2cc855306bd0eae6d5801a85030a04132439983fa006a140c281055b0eac4b642819676006a13ac27f0746237a132c01b04ea23941328b3b11ed099618a88ff061223f414085a30aa60992140c27511ca006c236890f11f60e7c4824265921a23a2069c46501a6099213ac01b063a23dc6d5829511962f1c48088f904fe09ae07f8944803709ac00d827505020c7c4724281803609d4465801b04ea0a04480826b120a0fd46a78295091e23e46648bf7074509d6140826b00820ab413a82951b3e36a4247831f121624540178d48855b032c156830b04d50ab614082ad17f2353c14a83991b42237a1ccc281055a2fe41cc8d4f052a09ac1d1897704fe0c5c1d3c56512e90e6614083b111b6261c65e8973052a353a156c54b055a236c4c38bcf12650ab62ec854b050201041358d4f17d20a541f58399076a0ab44c983a712f10ed6140804117d20fac6a7829504d624dc49883a7891e33221ccc3170aca2372156c1c30d2a2f3c4ab428184d60a041cc831712c90a06135839905020c7c4894281855a159414042ad84d60e6415643a5919a248c48b83a30562000a140c01b073223da00dc281003609ac18d83a51a9e0eaa1d2c31f038a242a156c30b12c10a061cc896d003609ac18f8d4f1245006e1cc826b050225b414a8979132609fc1f7848f00350a061cc826b07660ec41d283a712d225dc46f804f050216542cf82a112fe36a41858317185e261c156898a8757071449743a7852a25a21d2c39904d60ecc24783a5052a0c7c1858317122625844b283a712be0a842ce85db07c2250a1d3c2d11b4e16b448743a584d60e940e28930874b123c1fa801b04fd0e6618d826a871b0ecc1d681df05ba0b9444c80850eb909ae1358996870f12ac6c4426b927a0e341cc8971070e152c0658bfb073e260c2a8858d1a4a0aec4c7800b04d617d21d1c3b3076236521cfc2b11b310e1e06583f9070e00fc688829087330714483804101960e1a1c6c1c5120d0e1e0dc8d2912990c06359825285ff0c0417f4385830214721c1c36d1ab50de63f5805c86eb19741e942a78646128c153437184622812073cc79081e039a04cc099157e0a420dfc0ef037e071453b436f8b7e0fea064cbcf005e335a005c00b019104de00581368477002c11d436b801618d2099c00b026503ae00580ea80af002c02b40ab801602aa063c00b018d09a60058268846b002c11a43698016131209ec00b0279038600580e086b3002c21042a780160a9a1a5c00b0c210cfe0058486867b002c1c140c38016030a19cc00b07190cde005838681bf002c06f433580160da2191c00b06b105c60058170831f002c095863b026a063a157c00b1abe0e1a094c181087e0284094835a84e70c6c18e829084a729e410a8aa104e62aa412989f50372134c54a4279891e0a4210ac9ad14f22aa41fb8aa7038a06e413c8d210b0e163c5ef852b151618a410a8cf70446027c608817b189202f213ccaa903722a5455383f7056210cc55180790d3a2a2a139c0cb13ea094e55481c514f1094665e8cd506963322009c00b002505be0b7825115fa07145c142518382071c592416f942e29cc0e18a40803300645904165888e1132005c32300160abc13a8164801705bc49c816f00160594021845111d6264449089950d8e11a42a685db19bd05be0b2804102de0abc0b2825104a6239c0df8279125105be0b28041001a094412981c5037206ac476400b866a05941578273079a002c0b784f10f5a0cfc36c8cba866b0abc6b64323855e36ac0b242af84a60abc17382e503c10abe2788165052a05bc19f87ca85070abc64785fa82cb059414188cf038a23820b2c28311c60594464428385060c8c0fc88e28647259c475804d11ea0a0c19180b503f207ec2cd8908864723d44b38323197623ac01884510b12021424e4323926a07144c8428386460cd41418938866b071c0e2892a864733bc4718165120623c2141c1c112b106f60de81c3036a2a620deca87037a29da0c4c18910b9098602684a7091e098202dc04d091e016c130cc1f07c1093e16883ba844336c468c417782ee33ca10dc261049d08560268031093a10cc69641d383862a120c4cbe503861aea081c389020505ae4cd821b138d03c6042866703a5039e04b84cc80cf019c50940d9855a2fa4006800f0849019e02a818914aa019c4ff8b3b14e209841fc819100aa10b40e18619147a134460b8a23059208542048051146e118c2a285970505019e02a818914aa2694027822100aa062452a89a5009e03c420180d905020ca453280e700ce18641ff84f681e3332c06cc2c901af134430c405581b20ae406b8019038628f40fc89ff03f6015200cc0d701b20ac400c80f103861a6c5b640f181ae00640dc81c301962c442698b468033036415a82b117360ae453580cb09a6006206bc0d9056a2c6c06c82b1160a036415c8a13008203c40b280d681e3036454282b91426331c18f8b2281b3036452f81c5162503660b58b8d05762ec406c831d157503664be803f01af050407880d901ae339a0b5c04117d22c4c1ff8bb702d60c5c5d8416b8196024c0a281c316ed05a60b4816a860f059435042f382ca))))) (q (q (q (ReplayFast.packedGroup 6 0x376121823a8067037401941498a16063a038c071029100f601e81d482bf057c0b4410f9936043c239821e826711bc0994265810a021c397424f885e09361ca865b178107d60fa87c30f3608e4127879b049a29f43de424f83ea1f0c126838b0f7909363cd87ab046a1efc0fa87c3086208e4126871902a60b6c3db424d85ce1eaa0fac7ab082a1e6c11a87bf1a0a000c5fa857f0bd2142c16d82e70f6e07d438c423b95ba07c43214235882a0b943d541f5887e028468e85730f863414001404380860daa0b5c1f502d607140e089d6815b007403680ac844f027c6938c3b042f14b426a8c02842b06040bd87a484072f4c5f3818e806b36ec55a831f174900c60188911138200ac5054033806a282c0198a7a81c315842b780e083ff0abc18240df9aa2037a0fbc2c10005074e33f81bf837e1a0459041bf838619c20dcc25303a62b2a0dbc069052d01de01e8444807700ec01c8d3080e7161403b82a9158a01cc0b8419797e60a8a0c7c5070a02231a077c1bf01de2a1c0db8a9882f3014410184a6827701545e14131846a0cdc3184101952e2a0c0dc8ac681fb13841f340fb99b233d2037c06f006f01042c84031806e00c401e899a81d712ec260832281c304040d1817880bf2ffc1e94003901603843fb880b0006201c1a9877880070b943f780eb0e1e202c283825d0afe17a42c085af0e560b6c40080a1064e19a4336880900be10fc52e8c0b08b6346c1c2841d0822104c65e80650b2a2fb43f1859f0796126400140eb85ce3644403405f8e562024285805f100103861a18802818f031c186831d13b9031e4d78309136502ce13e8b0e8147141c1c2406983be024c230806903be028c16e824f00de2c2c0fb83d701820a4c19882ab03ba03aa034c1dd052a077c051818f05ba01a405980c71622038407e8333044d031e14a82dd05ca063c22f846100d2077c05180b3018e065c09d8131047609b407d4197842a32fc6878197079e0cf42ba40c783be028c14983d7162a03ea034c29503be0b9410b828901fa01b4034800d018e03840ff40fd83be339405180fc842f01b414a81df0146063c17282dd0526085c1998227162203ea113cb5303f6099a10bc06d00d200340ef80c701c208560128414831f0a546b581fd031d07fe01280e2831f077c09a81410022063c037833904ce0ccc1bf41f786b2093a0fac9a71336070c4cf41d793de2a1c15c8a7e83ab00bc3f241138fd2044a0aec62b0c3905260ea81aa828f117c191408f839e023c225413983ae358a07dc189063a06f410a40038006089a069c00318f5030e00185428157000c0ae408d8006137a044c0030ba1020e26184bd064501ae0a384c716e9009e09f824c803715cc0ac81f48007009c18e80030106006c0358cc712b901ae03588d700d6009c016892f12da1ecc035802701fe15442948223128501ae041806b0035009e00180830036009c1cc8913122a01ae1ff8053852a09da013c0ab0186020c00d846d18520224013806b02c20c1a013c083003611b461480890022036c01f800300d2009c0298315074d01ae041801b08da30a404480d302ce01ac04640d38106006c2368c29007e000c0b8813301f60ccc16b82f3126204fc4a481b512a5022606d803f1afe04e40958135011202a407d8170818702ac466892304ca0dcc0fb85cd0a720e7a055c0ab06122462055c08306120c54117898480070ec405582170006236c20c89868007000c10b80c307e20ab2061c0030186085c18e81488187099410b4003803611b4041803f185204e42b28d7f03fe04ac00185370186366a001c08301a609d410b806f00da0094001421781a6235c069808312d209fc055896104d6159410b891284d7034c4b283190732244a001c26b0b2a167c1d983af00060f2414e426b862a25ea0fbc083122e002c48e41498106002c2b283a481a7006c1ff8bcb010502ae184801b061a02ac0fb80d3029107de2d98bed0612006c59d827f12d105260fb8b3b129d02ae041801b198e244a041c2b3003605241408083078602ac1cc826b063a2462159c30904d502ae1b08db701550a061cc826b04cb0c741dc414984d609940a482b31b2e2fec2c385d3057905261cc83ab04d5020e1d683af0502222c1d783ad02920a0440783b31166099416f808311410a060a4826507660eb41408899057e0b7c34742bf875a21ec140c265010e099413583ad0292201c15f838d073209bc14083a2857b0e6413582ad863a247a0a4c14904d609bc1d883ad057a0ab444e887b06fb0a1c14b42bd875a0af41be887b073209ac137826505660afc140898086fb0ebc1d6888a857b0e641358265075e0eb415e88a1057e0c7449142bd82920b741b9826b04ca006c23b84dd09b20eb41d082bd0746229c4558431130211541f8837c857b0e840a482dd075a0d8446182bc82930e64135826f04ca0ecc1d783ad11660ed444c82bf02920a061b08daf1245052617483b3075a0ebc4598111073209940a4828087730c5448e43b5875a0ecc1cc826b04ca226415983ab863a245a1d1c26b04ca0acc15f8980871b0ab420a42bd84d60c244c442ad84d6099415f82bd1319020e041876685030e34177426b84d60ab4132426b85020eac14a8bc904d6233448a891f12160e8c02783f3080a16645fc852b0bb201741afc351082d) (ReplayFast.packedGroup 6 0x51428981fb0d1a01bc228802700ae105409d8101163e00e418f867b1679003600686b8826f003409b4131801a0992008c0110261039e00880e6855300343554283801a0a0a0b2c00d02c90a9e006869282ff00340bf4121801a0482134c01104d10a8e006868e81bf003406f429f801a32c214ec00d1829025e008809683c300340f0418d801a0632149c00d0e410a3e006874085130034389428180220fa213fc00d0e6909ee006873084ef003439b4275801a1d82139c00d0ebd09b6006875c84d700343ad4261801a1c6a12cc00d0e85090e0068724846b00343a7421f801a1c5a10ec00d0ea1081e006873a83ff00343a941f7801a1d5a0f1c00d0e79077e006876283b700343a641d5801a1c420dec00d0e7106e6006871e833300343914197801a1dba0c7c00d0e4d062e006872e831300343964179801a1d520bbc00d0e29053e006874482830034176412f801a0bba095c00d0ed9048e0068758823f00343b34011801a004208dc0ff1351044607f899a81d703dc0f140df837a07fa049c16b001a024c075814104a60c7c4ec8cc701bd03ae006809313aa009c18c825281bf0c744e9408b812a0442029c43504720962011c0eb054e17aa00fc02301be007a012cda3004a143c0a2805317d634140db8cc7043a09ec0c3865880a734146b64025859e022c251812b0b421294267850f015e077c00881dd19a607f401283ff00a6039a012c451031218940ae8b45004a13d419081b881c3288456a81c51671025607084eb08a208e404a82e1023e08d410387ae812b038427585010472095c2bd85d7095e077c0ee811b012a31dc091411b895e1d1c3a6812f0971038627581df1ada0b840ee814f02f214bc0c587470e9a1d2439987290a0e029c11b8177023615e43a580e1096a090439f418b830202541c280bd0a0e14c43fe857f1a8d05e66b6814f03ba13ac0ef85230e9e225c3ff88290102141c3e6414f83ba0b8427581df1a0a1d3c44b8881012a141c0428384826705ec3cc412f8e8e10d43a7412388a222044288235023f04440be86a90b0214cc11c81df0f02047c3a68085040e321444882e11105047e11c817d0d5215ec3c08435022f175c25c41119a961ec2085cadd048607c426740fb801a0bc206cc1c303822932036cafb00da36ac0368d4f022101b614a8af1022e177406c806d15e9036607989bf15a60f640bc8afd1676094a036c9bf01e6048c504829515e2045c2ab8133023e114401583ed0216003406c8af30572019420e80fb05920bbc1e083c3025e01b465e8355032d04ce0e78cf715a504be0798345190d045e085829515e2048c50480f3137e165c2908cbd022e0c9c57a80d915e60bfc15c81d4823f03cc14a8af107da177466d410b95ee047c617812302162822091c0f307da0a54578812315ee047c5e54123998e1a9c07989bf045e094c0168198823f0ffc18b8afc82232bf407989bf04a60984569410b80f62bdc0a7811f03ed005622e80150c363232079c0f300f619fa079ca3d001a03cc5b6810b04a6009c6b48d72821703cc5b68cc7063e2e02079c0b504d5033607f825281972bb451b81c516c503164ff81c5159502d60138d6a81530d440fa40a58472081a04ac09f0142209a039c27313c60c7c4d7406b84e62e8a022c1f501d2000a006c00d008a35b202ccb8b08ad004e21980f2801b032c00683fd002607ec0fe81bb05be003405a84d100b219142ea8a0f10e60c7429a405786320c5c148400d801a004a023c6750ce5003600680cd018a032c59d805700d605c4088810b008e0a54022899d025d00360068059008a17bc02382df03be204c69d82370866206c0ed866a80b3011420a400d9676032c00681fb002f094c07f816a801b01142f7804705be077c0fa8059001a0dcc53e87a50eea005c3ce400d83f6011c02b8c79008a0a545f1800d08fa19640c781db002901660ef87a30faa15b43e2405787fe33140228047052a1f2c6768dad00ad011e6d58012808b0b9c3d682e70026032c05a81fd03f60114351814f043e12dc5bf8afb13ae2cb41f98872808b004c0fe82e71b56011402381df0705011e17380131b560ff41e0804503f602540fe81f1031602d468284bb07c611fc0918323067e122402381671a02179432f80a4808f0b9c00983fd008a032c0fe818b05c602d41478073008e1e2432286d700b2283a022c0cb002607ec0fe82e703b6062c1718dab008a09b41e080a907c6048c062834a815302540ef8cc5089e02a44ce8bb3075102a61b1836505fa0c8c054813284db1a8c0a7821f096e2dbc135c31d04a5099e02a8d42847720e42d581c50cc103f61f380fd0905087e0ef836c842710a410941ff8d5a1c8a0dec34506a21d920c7c0cb037504fe2d883e4826f024c0b54135837a094a01dc03b14f504ae63c833481db13fc1c78bd881bf008c0e286be80cf019c5374091873616c2036c0df03fd00fe25a81fb0599009e065803f053e04fc04a8141025604d403d81fd03de03b4013809102fe35b440987cb026e01b420a86970c4a2d140ae8025185e0fac30581dd05ba063c1198593072a1a9c3ef418f831e17e43548684831f16042998351069e063c3b540918196050409a803f078a144c27281e1015a024210dc2b5054507561aa86d2831f20cc05e41698326086a056c00d0159)) (q (ReplayFast.packedGroup 6 0x160404480fd0a6602146938d34804b009414a8094804b02540ee806500c6020c012803104fa00a402782e50112068405385f106e6028c63c40a79b0e20b405c8898814709140154089801a1144496858901f9020e01281dd08be0cd41bd81ad037624b4041831b003d018e22881dd00ca00a404582e5009e018c0428081070a028c286884d01e220d2040c0a1013e20cc6c383530f0d018e228808b05ca0462014c0cb0052018c027806503ba09b413b8189014e020463681a1011204ac62f85810b5e02ac30f81b903c603ac08f408980c6019413681dd04ee013c014808118da0684279828f004a09040dd4081831208dc2f785610af20952014c063009e01940ee802901ba3414147826d04ee08ac6ae84f30532158c5a4857101cd00a60658029011202042c085af015615e42b0806303ba09dc279823f051d00a60448063009e0194230827504da0874130843502fa315c014826a815702240318065001a114404980ab016e2dac065826c816f018c0ee80cb04ed02060318081009e140412b40ab8a76188c03b408980c6013c11c8081819604aa031c04f00c6173c2c185f880c7013c286818505f6018c1a681f70722062a031c0b700ca098405b804f03ba00342288089068e0f1c2ee852900020754031825b0102324a031c5790ac216042d78451001a013c1a383c70bb22fec0c2850d05f6092422180a716d631bc636832d06560bac0d081a50436018c4e34089877a019417480b7009e061428682fb06e609240ee845f08c2003422881d5088602ac5fc85d9078e12342fc85810af216bc2b0808916d631bc636849306ae336c14c81a1183a10ac1f5812104d2077a055c1dd016e0754055804e81030204114816a816f013c03281dd001a11441a98349078e17645fc8273037a02ae2fc80518b0215e42d7856116d60edc05f404f80ca013c028804f00ca02ac43481dd103a096404f8147010a21946e1852d0ac202dc06e883d0346074426a83891b8d02de0a38065009e096404281dd103a027c43287f10722371c2828866815701940ee804f103a096404f8147010a02ac432829f01d902ae032804f00a30b94429404f83ba014402780cb103d013e0ee805104f602840a38085016e14c42e4852d0b5201941de818301da0ba44118025009e12cc165837305320ad409d85ea809f077413d8085030602840768823004a1254006845119b617645ef8cff01fa01e41b88a2501c20ac40278a1c80a302dc29685a90ac2051c22180a709e6074405f8c7116d631bc0d0829901960144055814e80a3032c0a3808501a2060c0768051004a210c43880391a050146028800d080e114424a8cdb0bb22fe41a0828481a30144006840708be1184228883f10da117468184a90a821a6c072849519b617645fc8285064e0da205bc14708a202dc0688085190a05ec04582e50f4502e622180b916d503460a780cb85ca025205ccd3303a102de0a3815501570d3c0bb4081804a065a033c0d91415019616e809480c7188402fc03903e5013e0ee811480570b7417281dd0432057c1548131018206340b84019915607fc02f80ce801b003404a806900310036006806707fa00c433e802b1896284a015c09504e2162c2a7858717f6097c0a382dd0c321344228802b1642271456b8b13032634dc0268065083a052c150816d0a2e10dc08380f5024d00ae04a82710b1e14ac2c3825f028e09240df81d305ba18642688191038a2ed459f89eb00ca363c02682230172145c05b825501ea160405581ed01a2032a006c00d0c32074c0ee802b00c608fc0d5402b80562694511804d142600bc0c88a6f012a0b7430c84d114be1074131849503a60a5452a804f03da14940658bdf02d2145c0f3819e805718640e9809505ba134404081c512c62c4c56b802b04c601940c9804d03da032c49381f91509020604a82dd0c3213445da806513d62cfc026809505ba18642688bb504c62c84017819103a607b4065892703f22b2a033c00d012a0b7430c84d100aa099c03381d302862b2c0fd810c801b025416e82e5001a000c30c81a103ba06fc2f7814704aa16042bc85330ac206d4087808118ba301c415400d81ae02541728055176a29bc15b8085001a021c2f8818e81af025416e80d6836b07fc41682a31a4d043e13f8c6d0439043618f8bc481e70a5c0454019807203cc14b868d00de043400c8055036a2d52086c03912a200dc086868d004a0b9430a810f044a340c274851b01c5013e027868d12a200e403780270539013e52a804f094e27fc0fc81d2853b04d407f802d03ea01541bc426599b617642ef8bf90aa632f41db819b13750186247806082970ae4369405b810a016a09dc29514ad019e02a806702760adc5da41258a1604920a3c0a910c1046606e8118828b009c3574133830204ca098c461028d04060988003010207da07dc87f010a076a073c277023e325c147407780da2bba00ac0790029015e05780e6807b00f46828950807b015c3e5403b80ee00f401d405780ae07c456e895080af00944a88d0500ae331c097837d0539015e02b8039015e2544013814b1a0a009408082d9050e03ea080c025182e0a9a02bc02512a23414097403992a205140138057007207844a88145008200dc34380ad054e1394655812e80af07ec2ba4039807206dc04a403992a2) (ReplayFast.packedGroup 6 0x345400985fd1b8e181c2e185c502b2026c04e800509ae10f421d85bb0b4a322c1ae82c707e2003a00fc0a50f3d00462198003002e060c65480110b6e16d42d285c31a2a15dc00f81af053209bc1614011802e0e24008402380de06ba00fc3bd068e1f4c5a48046802310cc64181830a122ff400985fd1b8e181c2e2815b0136027400284db087a10ec2ae85a500220b1c16283f1001e0a64059832e800710cc00b8085002e007c1c88002803f0ef46b680190712005c10487710c5e0b240c1850917fa004c2fe86071b8e171c2e284db087a10ec0ad809b013a00142dc85a5058e0b141f88299001e2c3c13e8287065e1dea00bc01f0002005c121401f83ea06e41c485f102ed005e25780a7002e05dc031801f04c210fc61b401f85b6087a00bc23902ed0056242878c801302ac5a440038a12060c5fe86070c0a02142fe85c70b8617142e78c6b09b6135c21f843d0876371c2b785bb0aba16940ac815b0136027400282c5058e098c1f88011001e0d7415286510b461484001854503d204140048466801f098c00782a50ca2148417c8544802306440ca81c8801f0bdc17a851e8013098c007855300062f3c0e48195041e0024187832501a9003e2d182a5061e0d72001c55b0aa6069c5e781c88003000c0fc800080070044000839d0a22000c6008cb9093e132a001c00103fa0044000822f03760f0c68286b7047601c4021400180220e746828003004e07ec01e81f10002044c6808167001e005400b801d004604dc19d801f007d008e00a800303f6004401e80011a0a0e74089800f004e0074011802c802b3414008800300020e74089800f03f600f40138015141d003e0f88d0103f6003c6ad812d008a00c60e18252801f059c00e833b0f7100060008d05000607ec31b804504a500060018011007a07ec013800f0c2e099c2ea8a0f07fa1b5c3228bcf0aa214a42538001063a02740258007010a05d408e88f30185003e0088003007a07ec013839d1a0a2f8c00e800f133a00540118253038200c2011c13701fe007c1868bbd01922ea200fc0ff00aa2f3c06485510a520c34000808514a5005603681d7002a071c1868a10802f175402b8d5a80073414288801107860e74001818704021adc3f484cb093e03e41808c2b06a20d0c33782370ef5000e1b982290072090402d8003003e0684038834b002e0d440118101063e046a00bc01702ee1e840278791010a10cc0844017850609542bc856f002e1dcc61a877c802f021c09f801680b7090401c8139003f03bc18f801e806700cc3d9854b17be00a4039806b194e2a4a02bc3110c0500fe12981d701be0214018c1c31401008e148830b0cee19e44d9805b13f9007614a8daa802300743d6801d00620044267847f0a22133404b847d18f212d4145851a803b007400884cf0a2231d463c80af096a341416d8951004602a200ec011099e11fc2888dab052a015a008c511007e07ec0fc8c330992127c00e8011052a146c2388098802313242508d170802004404c401d805214440fd8c331a2e132424f84a1048200fc28883c502c2058c0ec81b1003a0c140a6402d94022b0c5658ab9136e2f2419480851a99000e0fa800301d2051c31b8351005a07dc42581248153000c0a380a9005a040445188470a160e041164091812217b42ff8bda815702ac682807f003102ae68f810b182d029e121843100c5028605087b4814702740028020814320dc01481cf046a022c42d835b0afe17a42bd855d0afa15ac0bd80f7110201e4094828d010a102c44284db036601fc10581a119ee07245ef8cce813f073c014407d80fa026c1c2400d801a080a04ac00d042902260068148810700343454081801a0a6a03fc00d054d01e6006836c80d3003444f4065801a34ea031c00d0525017e00687da80a300340bc404f801a1e92018c00d028100b600688ac805700343ee4027801a009c015839d1b6e33ec0ec81e080570034015812f05a2131c0f080b103e2309a015c00d025e0d9c16a8213005300340f04027801a0b4c108839d025d009602684a680330034097401782ee0a242408198802b0c3458b400d8196013c0148181002e00340dd822904aa160429981dd00ca060404080bd010a1052006c0170032114400a80f3001a254401c802702ba04d407f802d03d6331c3634019802e017c31240178032005c34681b6802f077403c81a1009e00a40c08065001a114400b8495004a08a411382550b0215ec299855d017a02ec0e580a11b0e34d441585f1056a0382012c017034205ac24a8029009e003422883711a6a027c69382170709005e228801501e6013c014806503ba0034042807f004a00ac0fa80ff002e07040e38a87161a2cec363834504c9005e00b806d167608c4352816e805706840278029030201940ee800d08a208a412a85790ac2033c0fa835306920f1c2ec889b105e2fe40284025830205ac11482550b0214cc2fb83bf1055006603282e8802b02540128029009e01940ee800d05ca01a414a803100c601e41548089018200542f58083027a00aa00ac1a1003217c41b98015020502260ee806500c601e40d08069052a00c417280250052013c22f8461001a04c410c861b02a2020c00c81030be1020e2288085141e19ec1b8406380d20a5401881f3037608a41fe804f00520604006845104aa))) (q (q (ReplayFast.packedGroup 5 0xc7c01f401383f607e45e4836f0a962f7c01481c5039e0114062831f0025011667b8a27063e27c2021c0ff03e9010604f8cf6807f1ac45484021804207b401f81ef00820014343801a807f07b40f781f1179200a41b781cf0a962f7c016c1d302d633dc118402b81120972013c0cd012500861fe8029039e07b40f881ef080200ec0cd854b17be008423a83030726330c04781a9050217cc006402196621a7c67b8312802305bc18d80098012004200fc16f02d60dc424a81d3091e003a00dc62501fe04d200ac17502e6005a009c66516450036275800d00260282006c0150116003411c86390afe17a42bd85d700c2115a00ac01300f1002606c8009038e2c1a009c0011ad9004603b8a39038a2dba006c1db1ada00040508079011621640998239001a054c2bd88830aba01fc0d080fb0395003e01481cf080e0672004c067147100160fa800380060194001805f000200ac21a8017012a013c3548239022e15ea001c0170006002421980050eea1e8c00780010f51003e27e839b047a0242002c4330012254400b80850302142c631800f000214f46b08bc100b228fc21d8247041a0012007c50b002e0024001877f072e006a004c017010a10cc0078009002a1e6400b8003010a10cc0078009002200543d480130a06007c68e85e70bae17b42d3839508f632bc16287a105320e1a00fc01700060214219800f0012004400a8013087e0b6c3ce4015841a00a40e78503002e0d6c2bf85e908b2115c21d8005830216042bd85330aba02ec05e80050136027402e85250a4e15642a681a70b7e0722009c43302fe1e8c3ec82390499004628180170002042c32a865702fe1e8c03e81b306e60e841ad881b070a00143e8858109ae056404e802105ee314a004c00f0a0610cc00b80850006002400086550cae05fc3d1879300fa06cc1ad881b08160e1411580050af2104c04e805d004215bc29281050a91002600b80030466004c00480110f210026001823300260024001800f0466004c24b80150a0610cc00b80850c7a1e6431f813306ea07345e081b300a610442098bcf087611e42a340158866003c119824b0006004c24b801505b6007a00ac503002e10fc0a9801501a5007e24b8503002e02143ce86470c921e3c0c08c770d5201f40d9848502ae07940514013802e1ea43ec81810ada1f1c16d80a0801310cc00440118302093a007c003001e1f7c00087d6801f005c3d381810472093a004c17f049a1e8a001c017010a00a41de80190866000c6548287161e0a6400b800907122ff2004c5c50b4a0e2416240038022007c3e7864d0866005c64180030306142400487c906ee) (ReplayFast.packedGroup 4 0x7d4040814702fa00ac2c085830a6602ec02882070246114c10284b10119005e01080390401001e003831d007d00562a8858d05763492003c01d01fe005c009803b0f66154429483f9094e0c7c024804b009a001c00a801d001201ec0098b35128207ec595811d018500760098ab300761ecc2a58bdf00822a32004c01d00120c740184009803a004c004401d83f600cc009c01d016a00740108013198e080200ec01302d6004c0e98013179e15342ed801d03fa013c00e81fd179e15342ed85510a52152c6a781c517f20fcc017829504a2011200ec043179e154429483f3002600841008053004a00743f580850b35014e0e28021002608045e7854d0bb61544294854b17f20fcc017801d0fe6094425389f880872f3c2a685db0026010c02a81fd009f013c0e0805280ab010c5e7854d0bb61544294854b17f20fcc0178013004208040fa801d04a203fc55c4025944a00945004053965a1ac45c1404f94e61ac45124043979e15342ed854b17f2010c0fe8d4f03ea0a541a28cbd038a011652c86b1143d010e021803f8062004e01c81fb03f2004c01f89ed063e26da01fc01303f607e40e289a9063e2662009c1fb03f22f241b7854d0bb615442948013008a07e40fd803e808f152c5ef8040808b0434565403f807e2d040128290807f)) (q (ReplayFast.packedGroup 3 0x9c0b5800301fe071c5434009800607ec00489ab063e2722004c00300ea03fc0048a750a320a42005c003022227ba004c00300ea03fc13c400786a2020a001c0070026000c0fc81fd1072036c0a280108007001c009800b004200d46ad81fb001200f46768ceb00062674110801a801300240038013006a07ec486854b17be00a40e7802c8017312c004c013000e278401783fd17422ccc023819a800f001c05a800703fa07e40098010800f004c01d87b30aa216340048007002e005469282b1063a004c4da89b10016031a00bc013000e002400b81fb012600f44ef802113a2235403d89cb003a000c1a88068803b) (q (ReplayFast.packedGroup 2 0x5ac0e9801f02de071c247800f15b10016001807706362bf2000c00d0006001403a800900520004003800302ca00640568023006e2c3c4e082870d82038a003c0030015000600180050022271c00080068023000c03a800b8052073c07f8a8714ea0fb42038cf717be17641af4009800a002c01481cf0012) (ReplayFast.packedGroup 0 0x207f40fc8005016a000c0fe86c903f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17065 : (runProg 6 (evenMask 217) (s17065,get4 s17065 0) p17065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h84 h86 h88 h90 h92 h102 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5157 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z6899 u118 118),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,(R (R (R Z2593 u82 82) u116 116) u118 118),Z3879⟩,⟨⟨(R u22 Z261 22),(R (R Z5760 u36 36) u102 102),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1787 u36 36),(R Z7047 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z3012 u106 106) u124 124),(R Z4328 u96 96)⟩,⟨⟨(R u15 Z621 15),(R Z6091 u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2131 u106 106),(R Z7251 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3268 63),Z4706⟩,⟨⟨(R u15 Z766 15),(R Z6623 u118 118),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2355 42),(R Z7731 u116 116),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3618,(R (R Z4919 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5462 u96 96) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1495,(R Z6924 u83 83),Z1495,Z1495⟩,(R u113 Z2738 113),Z4018⟩,⟨⟨(R u15 Z309 15),(R Z5807 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1894,Z7118,Z1894,Z1894⟩,(R u127 Z3152 127),Z4510⟩,⟨⟨Z692,(R Z6162 u118 118),Z692,Z692⟩,⟨(R u42 Z2154 42),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3326,(R Z4748 u76 76)⟩,⟨⟨Z1023,(R Z6721 u68 68),Z1023,Z1023⟩,⟨Z2384,(R (R Z7766 u116 116) u118 118),Z2384,Z2384⟩,Z3668,(R (R Z5007 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5661 u96 96) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1533 90),Z6991,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u63 Z2815 63),(R (R Z4084 u36 36) u76 76)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5869 u124 124),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1944,(R Z7160 u116 116),Z1944,Z1944⟩,Z3215,(R Z4550 u96 96)⟩,⟨⟨Z715,(R Z6253 u83 83),Z715,Z715⟩,⟨(R u44 (R u42 Z2243 42) 44),(R (R Z7397 u83 83) u118 118),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,Z3458,Z4845⟩,⟨⟨(R u22 Z1093 22),(R (R Z6754 u68 68) u82 82),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u104 Z2494 104),(R Z7842 u118 118),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3756,(R (R (R Z5027 u76 76) u102 102) u124 124)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R (R Z5723 u96 96) u102 102) u124 124),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7014 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u104 (R u88 Z2905 88) 104),(R Z4120 u76 76)⟩,⟨⟨(R u65 Z449 65),(R (R Z6022 u68 68) u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u104 Z2064 104),(R Z7194 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u127 Z3248 127),Z4628⟩,⟨⟨(R u79 Z743 79),Z6547,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2326,Z7622,Z2326,Z2326⟩,Z3536,Z4882⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z6846 u68 68) u118 118),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,(R u113 Z2535 113),Z3813,Z5094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5162 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1364 u28 28),(R Z6906 u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u49 Z2610 49),Z3885⟩,⟨⟨Z275,(R (R Z5777 u36 36) u124 124),Z275,Z275⟩,⟨Z1799,(R Z7052 u82 82),Z1799,Z1799⟩,(R u127 Z3061 127),(R Z4364 u124 124)⟩,⟨⟨(R u15 Z634 15),(R Z6102 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z7256 u82 82),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,(R u63 Z3272 63),Z4726⟩,⟨⟨(R u79 Z788 79),(R Z6667 u118 118),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u42 Z2359 42),Z7742,(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3633,(R Z4962 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z5472 u36 36),Z35,Z35⟩,⟨Z1500,Z6933,Z1500,Z1500⟩,(R u113 Z2745 113),Z4038⟩,⟨⟨(R u79 Z328 79),(R (R Z5812 u102 102) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1919 u102 102),(R Z7126 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3164 127),(R (R Z4520 u96 96) u102 102)⟩,⟨⟨Z697,(R Z6174 u82 82),Z697,Z697⟩,⟨(R u44 Z2191 44),(R (R Z7305 u83 83) u118 118),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3357,(R Z4758 u36 36)⟩,⟨⟨Z1064,(R Z6730 u68 68),Z1064,Z1064⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7785 u118 118),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3680,(R (R Z5011 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5679 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6997,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2847 127),(R Z4091 u76 76)⟩,⟨⟨(R u104 Z394 104),(R Z5954 u68 68),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1977,Z7169,Z1977,Z1977⟩,(R Z3224 u118 118),(R Z4568 u36 36)⟩,⟨⟨Z719,Z6315,Z719,Z719⟩,⟨(R u44 Z2249 44),(R Z7442 u118 118),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3467,(R Z4860 u36 36)⟩,⟨⟨(R (R u22 Z1099 22) u24 24),(R (R Z6763 u68 68) u82 82),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,(R u49 Z2510 49),Z3761,(R Z5042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5731 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7026,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2940 113),(R Z4153 u102 102)⟩,⟨⟨(R u42 Z472 42),(R Z6035 u82 82),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z7200 u82 82) u118 118),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R u127 Z3253 127),Z4640⟩,⟨⟨(R u79 Z748 79),(R Z6559 u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2342,Z7691,Z2342,Z2342⟩,Z3572,Z4897⟩,⟨⟨Z1254,(R (R Z6879 u68 68) u118 118),Z1254,Z1254⟩,(R u113 Z2540 113),Z3829,Z5134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5186,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1470,(R Z6911 u82 82),Z1470,Z1470⟩,Z2652,(R Z3976 u76 76)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5784 u36 36) u124 124),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1815,(R (R Z7066 u83 83) u118 118),Z1815,Z1815⟩,(R u44 Z3088 44),(R Z4454 u91 91)⟩,⟨⟨(R u79 Z648 79),Z6130,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u42 Z2145 42),(R Z7268 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u127 Z3293 127),(R Z4736 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6702 u116 116) u118 118),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2363,Z7747,Z2363,Z2363⟩,Z3642,(R (R Z4991 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5484,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1508 22),(R Z6943 u116 116),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u22 Z2768 22),(R Z4052 u76 76)⟩,⟨⟨(R u79 Z346 79),(R (R Z5816 u102 102) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1930,Z7133,Z1930,Z1930⟩,Z3186,(R Z4534 u96 96)⟩,⟨⟨Z706,(R Z6199 u82 82),Z706,Z706⟩,⟨Z2229,(R Z7356 u83 83),Z2229,Z2229⟩,Z3395,(R Z4802 u96 96)⟩,⟨⟨(R Z1074 u86 86),(R Z6740 u68 68),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7812 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3688,(R (R Z5018 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5708 u36 36) u96 96) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7001,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2859,(R Z4100 u76 76)⟩,⟨⟨(R u1 Z423 1),(R (R Z5963 u68 68) u82 82),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u104 Z2004 104),(R (R Z7173 u82 82) u83 83),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R Z3229 u118 118),(R Z4600 u102 102)⟩,⟨⟨Z723,Z6494,Z723,Z723⟩,⟨(R u44 (R u42 Z2258 42) 44),(R Z7483 u116 116),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,Z3495,(R Z4868 u102 102)⟩,⟨⟨(R Z1153 u24 24),(R Z6808 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2527 113),Z3765,(R Z5047 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5746 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1735 u36 36),(R Z7035 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u113 Z2955 113),Z4168⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z6058,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z7239 u82 82),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R u127 Z3259 127),Z4680⟩,⟨⟨(R u79 Z757 79),Z6567,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2347,Z7696,Z2347,Z2347⟩,Z3591,(R Z4906 u76 76)⟩,⟨⟨(R u92 (R u90 Z1318 90) 92),(R Z6885 u83 83),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,(R u49 Z2544 49),Z3837,(R Z5140 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5191,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1482,(R Z6917 u83 83),Z1482,Z1482⟩,(R (R Z2672 u20 20) u36 36),(R Z4006 u96 96)⟩,⟨⟨Z300,(R Z5792 u102 102),Z300,Z300⟩,⟨Z1871,(R Z7080 u118 118),Z1871,Z1871⟩,(R u63 Z3136 63),(R Z4478 u102 102)⟩,⟨⟨(R u79 Z660 79),Z6147,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z7282 u82 82),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,Z3318,(R (R Z4742 u76 76) u102 102)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6713 u68 68),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2367 42),Z7758,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3651,(R (R (R Z5002 u36 36) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5653 u36 36) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1515 22),Z6982,(R u22 Z1515 22),(R u22 Z1515 22)⟩,Z2806,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z364,Z5859,Z364,Z364⟩,⟨Z1934,(R Z7143 u118 118),Z1934,Z1934⟩,Z3203,(R Z4542 u96 96)⟩,⟨⟨Z711,(R (R Z6226 u82 82) u118 118),Z711,Z711⟩,⟨(R Z2236 u108 108),(R (R Z7375 u83 83) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3417,(R Z4811 u124 124)⟩,⟨⟨(R u22 Z1083 22),(R Z6747 u68 68),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7817 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3719,(R (R Z5023 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5715 u36 36) u96 96) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1629 u28 28),Z7008,(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R (R Z2883 u24 24) u40 40),(R Z4108 u76 76)⟩,⟨⟨(R u65 Z437 65),(R Z5995 u68 68),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z2029,(R (R (R Z7186 u82 82) u83 83) u118 118),Z2029,Z2029⟩,(R u63 Z3239 63),(R Z4610 u102 102)⟩,⟨⟨(R u15 Z732 15),(R Z6526 u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2304,Z7578,Z2304,Z2304⟩,Z3517,(R Z4875 u102 102)⟩,⟨⟨(R Z1181 u83 83),(R Z6838 u68 68),(R Z1181 u83 83),(R Z1181 u83 83)⟩,(R u113 Z2531 113),Z3793,(R Z5053 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5752 u96 96) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1762 u106 106),(R Z7042 u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2966,(R Z4184 u124 124)⟩,⟨⟨(R u79 Z551 79),Z6067,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u42 Z2093 42),(R (R Z7245 u82 82) u116 116),(R u42 Z2093 42),(R u42 Z2093 42)⟩,Z3264,Z4694⟩,⟨⟨(R u15 Z762 15),(R Z6595 u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2351,(R Z7710 u118 118),Z2351,Z2351⟩,Z3614,(R (R Z4912 u76 76) u102 102)⟩,⟨⟨(R u92 (R u90 Z1326 90) 92),Z6892,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,(R u49 Z2548 49),Z3868,(R Z5153 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5159 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1355,Z6900,Z1355,Z1355⟩,Z2594,Z3880⟩,⟨⟨Z262,(R (R Z5766 u36 36) u124 124),Z262,Z262⟩,⟨(R Z1788 u36 36),(R Z7049 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3018,(R Z4330 u36 36)⟩,⟨⟨(R u15 Z622 15),(R Z6094 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2133 u106 106),(R Z7253 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3269 63),(R Z4716 u124 124)⟩,⟨⟨(R u15 Z767 15),Z6627,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2356,(R Z7732 u118 118),Z2356,Z2356⟩,Z3619,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5463 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1496,(R (R Z6929 u83 83) u116 116),Z1496,Z1496⟩,(R u113 Z2739 113),Z4028⟩,⟨⟨(R u15 Z314 15),(R (R Z5809 u102 102) u124 124),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1896,Z7120,Z1896,Z1896⟩,(R u127 Z3153 127),(R (R Z4514 u36 36) u96 96)⟩,⟨⟨Z693,(R Z6163 u118 118),Z693,Z693⟩,⟨(R u42 Z2155 42),(R (R Z7291 u82 82) u116 116),(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3327,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u22 Z1025 22),(R Z6723 u68 68),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2390,(R Z7767 u116 116),Z2390,Z2390⟩,Z3670,(R (R Z5008 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5662 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1536,Z6992,Z1536,Z1536⟩,(R u63 Z2826 63),(R (R Z4086 u76 76) u102 102)⟩,⟨⟨(R u88 Z382 88),Z5870,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1947 u40 40),(R Z7161 u118 118),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3216,(R Z4552 u96 96)⟩,⟨⟨Z716,(R Z6255 u83 83),Z716,Z716⟩,⟨(R u44 (R u42 Z2245 42) 44),Z7434,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,Z3460,(R Z4851 u96 96)⟩,⟨⟨(R u22 Z1094 22),(R (R Z6756 u68 68) u82 82),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 Z2495 104),(R (R Z7849 u116 116) u118 118),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3758,(R (R Z5028 u76 76) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z5724 u96 96) u102 102),Z194,Z194⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7015,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2921 49),Z4142⟩,⟨⟨(R u65 Z450 65),Z6030,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u104 Z2065 104),(R Z7196 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u127 Z3249 127),Z4630⟩,⟨⟨(R u79 Z744 79),Z6554,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2327,(R (R Z7630 u116 116) u118 118),Z2327,Z2327⟩,Z3538,Z4889⟩,⟨⟨Z1235,(R Z6847 u68 68),Z1235,Z1235⟩,(R u113 Z2536 113),Z3823,(R (R Z5118 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5163 u102 102) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1366 u28 28),(R Z6907 u82 82),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u113 Z2632 113),Z3886⟩,⟨⟨Z284,(R Z5779 u36 36),Z284,Z284⟩,⟨Z1808,(R Z7057 u83 83),Z1808,Z1808⟩,(R (R Z3068 u91 91) u124 124),Z4366⟩,⟨⟨(R u79 Z645 79),(R Z6103 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z7261 u82 82),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,(R u63 Z3273 63),(R Z4730 u124 124)⟩,⟨⟨(R u79 Z793 79),(R Z6691 u116 116),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u42 Z2360 42),Z7744,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3635,(R (R Z4964 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5473 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1502 22),Z6935,(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R Z2750 u118 118),(R Z4044 u124 124)⟩,⟨⟨(R u79 Z331 79),(R Z5813 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1920 u102 102),Z7127,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3166 127),(R Z4522 u96 96)⟩,⟨⟨Z702,(R Z6190 u82 82),Z702,Z702⟩,⟨(R u44 Z2197 44),(R Z7343 u83 83),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3359,(R Z4759 u102 102)⟩,⟨⟨(R Z1070 u86 86),(R (R Z6731 u68 68) u82 82),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z7792 u118 118),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3682,(R (R (R Z5012 u36 36) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5700 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6998 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2850 127),(R Z4092 u76 76)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5955 u68 68),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1999 u40 40),(R (R Z7170 u116 116) u118 118),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z3225 u118 118),(R Z4570 u36 36)⟩,⟨⟨Z720,(R Z6338 u116 116),Z720,Z720⟩,⟨(R u44 Z2252 44),(R Z7451 u118 118),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3488,(R Z4863 u36 36)⟩,⟨⟨(R (R u22 Z1100 22) u24 24),(R (R Z6769 u68 68) u83 83),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,(R u49 Z2524 49),Z3762,(R Z5043 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5741 u96 96) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7031 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2943 113),(R Z4154 u102 102)⟩,⟨⟨(R Z480 u26 26),(R Z6038 u83 83),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z7201 u82 82),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u127 Z3254 127),(R Z4644 u124 124)⟩,⟨⟨(R u79 Z749 79),(R Z6562 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2343,Z7693,Z2343,Z2343⟩,Z3575,(R Z4899 u124 124)⟩,⟨⟨(R Z1287 u91 91),(R (R (R Z6881 u68 68) u116 116) u118 118),(R Z1287 u91 91),(R Z1287 u91 91)⟩,Z2541,Z3830,(R Z5136 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5188 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1471,(R (R Z6914 u82 82) u116 116),Z1471,Z1471⟩,Z2658,Z3978⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5786 u36 36) u124 124),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1817,(R Z7067 u83 83),Z1817,Z1817⟩,Z3124,(R (R Z4464 u91 91) u124 124)⟩,⟨⟨(R u79 Z656 79),Z6131,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u42 Z2146 42),(R (R Z7269 u82 82) u116 116),(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R u127 Z3298 127),(R Z4739 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6703 u116 116) u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2364,Z7755,Z2364,Z2364⟩,Z3644,(R Z4998 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5486 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1509 22),(R Z6944 u118 118),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u22 Z2769 22),(R (R Z4072 u76 76) u91 91)⟩,⟨⟨Z349,Z5828,Z349,Z349⟩,⟨Z1931,(R Z7134 u116 116),Z1931,Z1931⟩,Z3198,(R Z4536 u96 96)⟩,⟨⟨Z707,(R Z6211 u82 82),Z707,Z707⟩,⟨Z2230,(R (R Z7360 u83 83) u118 118),Z2230,Z2230⟩,Z3397,(R Z4803 u36 36)⟩,⟨⟨Z1075,(R Z6742 u68 68),Z1075,Z1075⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7813 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3699,(R (R (R Z5019 u36 36) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5709 u36 36) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7003,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2860,(R Z4104 u76 76)⟩,⟨⟨(R u1 Z426 1),(R Z5986 u68 68),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u104 Z2006 104),(R (R Z7177 u82 82) u83 83),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u63 Z3232 63),(R Z4602 u102 102)⟩,⟨⟨(R u15 Z726 15),Z6499,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z2261 44),(R Z7484 u118 118),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3496,(R Z4872 u102 102)⟩,⟨⟨(R Z1154 u24 24),(R Z6829 u68 68),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2528 113),Z3767,(R (R Z5049 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5747 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z7036 u118 118),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u113 Z2956 113),Z4170⟩,⟨⟨Z512,Z6061,Z512,Z512⟩,⟨(R u42 Z2084 42),(R Z7240 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3260 127),Z4684⟩,⟨⟨(R u15 Z759 15),Z6579,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2348,(R Z7703 u118 118),Z2348,Z2348⟩,Z3594,(R Z4909 u76 76)⟩,⟨⟨(R u90 Z1320 90),Z6886,(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u49 Z2545 49),Z3854,(R Z5144 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5192 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1490,(R Z6921 u83 83),Z1490,Z1490⟩,(R (R Z2673 u20 20) u36 36),(R Z4008 u96 96)⟩,⟨⟨(R u15 Z302 15),(R (R Z5794 u102 102) u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1873,Z7081,Z1873,Z1873⟩,(R u63 Z3137 63),Z4498⟩,⟨⟨Z671,Z6154,Z671,Z671⟩,⟨(R u44 (R u42 Z2150 42) 44),(R (R Z7287 u82 82) u116 116),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,Z3319,(R Z4743 u76 76)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z6714 u68 68) u82 82),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2368,(R Z7763 u116 116),Z2368,Z2368⟩,Z3661,(R (R (R Z5003 u76 76) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5654 u96 96) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1516,Z6984,Z1516,Z1516⟩,(R u63 Z2808 63),(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5864 u124 124),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1941,(R Z7149 u116 116),Z1941,Z1941⟩,Z3209,(R Z4544 u96 96)⟩,⟨⟨Z712,(R Z6230 u82 82),Z712,Z712⟩,⟨(R Z2237 u108 108),(R Z7387 u83 83),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3452,(R (R Z4829 u91 91) u102 102)⟩,⟨⟨(R u22 Z1084 22),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7839,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3733,(R (R Z5024 u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5716 u36 36) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1630 u24 24),Z7010,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z2884 u24 24) u40 40),(R Z4112 u76 76)⟩,⟨⟨(R u65 Z441 65),(R Z6007 u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u104 Z2061 104),(R Z7191 u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u63 Z3241 63),(R (R Z4614 u102 102) u124 124)⟩,⟨⟨(R u15 Z735 15),Z6530,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2316,Z7582,Z2316,Z2316⟩,Z3525,Z4878⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R Z6840 u68 68),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R u113 Z2532 113),Z3794,(R (R Z5054 u76 76) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5757 u36 36) u102 102),Z247,Z247⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7043 u82 82),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u42 Z2977 42),Z4186⟩,⟨⟨(R u79 Z556 79),Z6071,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2109,(R (R Z7246 u82 82) u118 118),Z2109,Z2109⟩,(R u63 Z3265 63),Z4698⟩,⟨⟨(R u15 Z763 15),Z6615,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2352,Z7722,Z2352,Z2352⟩,Z3615,(R Z4915 u76 76)⟩,⟨⟨(R u92 (R u90 Z1327 90) 92),Z6893,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,(R u49 Z2550 49),Z3874,(R Z5154 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5160 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1356,(R (R Z6901 u82 82) u83 83),Z1356,Z1356⟩,(R u49 Z2597 49),Z3881⟩,⟨⟨(R u22 Z263 22),(R Z5767 u36 36),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1789 u36 36),(R (R Z7050 u82 82) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3025 63),(R Z4334 u102 102)⟩,⟨⟨(R u15 Z630 15),(R Z6095 u118 118),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z2134 u106 106),(R (R Z7254 u82 82) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3270 63),Z4718⟩,⟨⟨(R u15 Z768 15),Z6659,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2357,Z7733,Z2357,Z2357⟩,Z3620,(R (R Z4955 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5464 u36 36) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1497,(R (R Z6930 u83 83) u118 118),Z1497,Z1497⟩,(R u113 Z2743 113),Z4030⟩,⟨⟨(R u15 Z317 15),(R Z5810 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1897,Z7122,Z1897,Z1897⟩,(R u127 Z3154 127),(R (R Z4516 u36 36) u96 96)⟩,⟨⟨Z694,Z6166,Z694,Z694⟩,⟨(R u42 Z2156 42),(R (R Z7292 u82 82) u118 118),(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3351,(R Z4750 u76 76)⟩,⟨⟨(R u22 Z1026 22),(R (R Z6728 u68 68) u116 116),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7768 u118 118),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3672,(R (R Z5009 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z5676 u102 102),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u90 Z1545 90),Z6993,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u127 Z2834 127),(R (R Z4088 u76 76) u102 102)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5871 u124 124),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1948 u40 40),Z7162,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3219,(R (R Z4554 u36 36) u102 102)⟩,⟨⟨Z717,(R (R Z6286 u83 83) u118 118),Z717,Z717⟩,⟨(R u44 (R u42 Z2246 42) 44),Z7440,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,Z3464,(R Z4855 u96 96)⟩,⟨⟨(R u22 Z1095 22),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2503 u108 108),(R (R Z7852 u116 116) u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3759,(R Z5032 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5728 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7024 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2932 49),(R Z4146 u96 96)⟩,⟨⟨(R u65 Z452 65),Z6031,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u104 Z2073 104),(R Z7198 u82 82),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u127 Z3250 127),Z4634⟩,⟨⟨(R u79 Z745 79),Z6555,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2328,Z7688,Z2328,Z2328⟩,Z3540,(R Z4892 u124 124)⟩,⟨⟨Z1247,(R (R Z6861 u68 68) u118 118),Z1247,Z1247⟩,(R u113 Z2537 113),Z3826,(R Z5128 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5164 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1447,(R Z6908 u82 82),Z1447,Z1447⟩,(R u113 Z2634 113),Z3895⟩,⟨⟨(R Z294 u86 86),(R (R Z5781 u36 36) u124 124),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1812,(R Z7058 u83 83),Z1812,Z1812⟩,(R u44 Z3079 44),(R (R Z4426 u91 91) u96 96)⟩,⟨⟨(R u79 Z646 79),Z6110,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u44 (R u42 Z2140 42) 44),(R (R Z7263 u82 82) u118 118),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,(R u63 Z3274 63),(R Z4732 u124 124)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6695 u118 118),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u42 Z2361 42),(R Z7745 u116 116),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3639,(R (R (R Z4980 u76 76) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5477 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1503,Z6936,Z1503,Z1503⟩,(R u22 Z2763 22),Z4046⟩,⟨⟨(R u79 Z340 79),(R (R Z5814 u102 102) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1922 u102 102),Z7129,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3175,(R Z4524 u96 96)⟩,⟨⟨Z704,(R Z6194 u82 82),Z704,Z704⟩,⟨(R u44 Z2198 44),(R (R Z7351 u83 83) u118 118),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3392,Z4764⟩,⟨⟨(R Z1071 u86 86),(R Z6737 u68 68),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7796 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3684,(R (R Z5015 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5703 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6999 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2852 127),(R Z4097 u76 76)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5959 u68 68),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z2001 u40 40),(R Z7171 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3227 u118 118),(R (R Z4584 u36 36) u124 124)⟩,⟨⟨Z721,Z6347,Z721,Z721⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z7459 u118 118),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,Z3489,(R (R Z4866 u36 36) u124 124)⟩,⟨⟨(R (R u22 Z1102 22) u24 24),(R Z6782 u68 68),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,(R u113 Z2525 113),Z3763,(R (R Z5045 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5743 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7032 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2946 113),(R Z4155 u102 102)⟩,⟨⟨(R u90 Z491 90),Z6042,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z7224 u82 82) u116 116),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R u127 Z3256 127),Z4646⟩,⟨⟨(R u79 Z751 79),(R Z6563 u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2344,(R Z7694 u116 116),Z2344,Z2344⟩,Z3578,Z4900⟩,⟨⟨(R u92 (R u90 Z1315 90) 92),(R (R Z6883 u68 68) u118 118),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,(R u49 Z2542 49),Z3831,(R (R Z5138 u36 36) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5189,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1478,(R (R Z6915 u82 82) u118 118),Z1478,Z1478⟩,(R (R Z2670 u20 20) u36 36),(R Z3998 u91 91)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5787 u36 36),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u104 Z1845 104),Z7071,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u63 Z3127 63),(R Z4470 u96 96)⟩,⟨⟨(R u79 Z657 79),Z6135,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R (R Z7270 u82 82) u118 118),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,(R (R Z3316 u96 96) u124 124),(R (R Z4740 u76 76) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6710 u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2365 42),(R Z7756 u116 116),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3645,(R (R Z5000 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5504 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1510,Z6945,Z1510,Z1510⟩,(R u22 Z2773 22),(R Z4074 u76 76)⟩,⟨⟨Z353,(R Z5833 u124 124),Z353,Z353⟩,⟨Z1932,(R Z7135 u118 118),Z1932,Z1932⟩,Z3199,(R Z4538 u96 96)⟩,⟨⟨Z708,(R (R Z6222 u82 82) u116 116),Z708,Z708⟩,⟨Z2231,(R Z7361 u83 83),Z2231,Z2231⟩,Z3399,(R Z4804 u102 102)⟩,⟨⟨(R u22 Z1081 22),(R Z6744 u68 68),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7815 u116 116) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3716,(R (R Z5020 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5712 u36 36) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z7006 u116 116),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R Z2881 u24 24),(R Z4105 u76 76)⟩,⟨⟨Z429,(R Z5989 u68 68),Z429,Z429⟩,⟨(R u104 Z2007 104),(R (R Z7180 u82 82) u83 83),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u63 Z3234 63),(R Z4606 u102 102)⟩,⟨⟨(R u15 Z728 15),(R Z6522 u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2295,(R (R Z7486 u116 116) u118 118),Z2295,Z2295⟩,Z3498,(R Z4873 u102 102)⟩,⟨⟨(R u88 Z1158 88),(R Z6835 u68 68),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2529 113),Z3773,(R Z5051 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5748 u96 96) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z7037 u82 82) u83 83),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u113 Z2958 113),Z4174⟩,⟨⟨(R u15 Z513 15),Z6062,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u42 Z2089 42),(R Z7242 u82 82),(R u42 Z2089 42),(R u42 Z2089 42)⟩,(R u127 Z3261 127),(R Z4688 u124 124)⟩,⟨⟨(R u15 Z760 15),Z6587,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2349 42),Z7708,(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3595,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R u90 Z1321 90),Z6890,(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u49 Z2546 49),Z3861,(R (R Z5146 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5456 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1491,(R Z6922 u83 83),Z1491,Z1491⟩,(R u49 Z2706 49),(R Z4010 u36 36)⟩,⟨⟨(R u15 Z305 15),(R Z5803 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1892,Z7097,Z1892,Z1892⟩,(R u63 Z3140 63),Z4502⟩,⟨⟨Z677,Z6155,Z677,Z677⟩,⟨(R u44 (R u42 Z2151 42) 44),(R (R Z7288 u82 82) u118 118),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,Z3320,(R Z4745 u76 76)⟩,⟨⟨(R Z940 u20 20),(R Z6716 u68 68),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2377,(R Z7764 u118 118),Z2377,Z2377⟩,Z3663,(R (R Z5004 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5655 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1520 22),(R Z6989 u116 116),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u63 Z2811 63),(R (R Z4081 u36 36) u76 76)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5865,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1942,(R Z7150 u118 118),Z1942,Z1942⟩,Z3210,(R (R Z4546 u96 96) u124 124)⟩,⟨⟨Z713,(R Z6231 u82 82),Z713,Z713⟩,⟨(R Z2238 u108 108),(R Z7394 u83 83),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3455,(R Z4834 u91 91)⟩,⟨⟨(R u22 Z1085 22),(R (R Z6749 u68 68) u82 82),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2454,(R (R Z7840 u116 116) u118 118),Z2454,Z2454⟩,Z3735,(R (R Z5025 u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5721 u96 96) u102 102),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1631 u24 24) u28 28),Z7012,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R (R Z2885 u24 24) u40 40),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z6015 u68 68),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u104 Z2062 104),(R Z7192 u82 82),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u63 Z3244 63),(R (R Z4616 u102 102) u124 124)⟩,⟨⟨(R u15 Z741 15),Z6535,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2318,Z7591,Z2318,Z2318⟩,Z3528,Z4879⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R Z6842 u68 68),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u113 Z2533 113),Z3799,(R Z5055 u76 76)⟩⟩,⟨⟨⟨(R u22 Z250 22),(R (R Z5758 u36 36) u102 102),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1765,(R Z7044 u82 82),Z1765,Z1765⟩,(R u90 Z2998 90),Z4322⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z6079,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z2122,(R Z7247 u82 82),Z2122,Z2122⟩,(R u63 Z3266 63),Z4700⟩,⟨⟨(R u15 Z764 15),(R Z6618 u116 116),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u42 Z2353 42),(R Z7728 u118 118),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3616,(R Z4916 u76 76)⟩,⟨⟨(R u92 (R u90 Z1330 90) 92),Z6895,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,(R u49 Z2551 49),Z3875,(R (R Z5155 u36 36) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5161 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1361,(R Z6902 u82 82),Z1361,Z1361⟩,(R u49 Z2598 49),Z3882⟩,⟨⟨(R u22 Z267 22),(R Z5775 u36 36),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1796,(R (R Z7051 u82 82) u118 118),Z1796,Z1796⟩,(R u127 Z3056 127),Z4354⟩,⟨⟨(R u15 Z631 15),Z6099,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R (R Z7255 u82 82) u118 118),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,(R u63 Z3271 63),(R Z4724 u124 124)⟩,⟨⟨(R u79 Z786 79),(R Z6663 u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2358,(R Z7739 u118 118),Z2358,Z2358⟩,Z3632,(R Z4958 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5465 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1499,(R Z6931 u83 83),Z1499,Z1499⟩,(R u113 Z2744 113),Z4034⟩,⟨⟨(R u15 Z320 15),(R Z5811 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1918 u102 102),(R Z7125 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3162 127),(R (R Z4518 u96 96) u102 102)⟩,⟨⟨Z695,(R (R Z6170 u82 82) u83 83),Z695,Z695⟩,⟨Z2189,(R Z7296 u83 83),Z2189,Z2189⟩,Z3352,(R Z4757 u96 96)⟩,⟨⟨Z1049,(R (R Z6729 u68 68) u118 118),Z1049,Z1049⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7774 u118 118),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3677,(R (R (R Z5010 u76 76) u96 96) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5678 u102 102) u124 124),Z88,Z88⟩,⟨(R (R Z1550 u86 86) u96 96),Z6995,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u127 Z2841 127),(R Z4089 u76 76)⟩,⟨⟨(R u88 Z393 88),(R Z5872 u124 124),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1950 u40 40),(R Z7168 u118 118),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3222,(R Z4558 u36 36)⟩,⟨⟨Z718,Z6310,Z718,Z718⟩,⟨(R u44 Z2248 44),(R Z7441 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3465,(R (R Z4859 u36 36) u102 102)⟩,⟨⟨(R u22 Z1096 22),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u49 Z2509 49),Z3760,(R Z5035 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5730 u96 96) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7025 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2935,(R Z4148 u96 96)⟩,⟨⟨Z459,(R Z6034 u82 82),Z459,Z459⟩,⟨(R u104 Z2074 104),(R (R Z7199 u82 82) u116 116),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u127 Z3252 127),Z4638⟩,⟨⟨(R u79 Z747 79),(R Z6558 u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2330,Z7689,Z2330,Z2330⟩,Z3542,Z4894⟩,⟨⟨Z1251,(R Z6873 u68 68),Z1251,Z1251⟩,(R u113 Z2538 113),Z3827,(R Z5129 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5183,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1452,(R Z6909 u82 82),Z1452,Z1452⟩,(R (R Z2645 u83 83) u116 116),(R Z3974 u76 76)⟩,⟨⟨(R Z295 u102 102),(R Z5783 u36 36),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1814,(R Z7062 u83 83),Z1814,Z1814⟩,(R u44 Z3085 44),(R (R Z4434 u91 91) u102 102)⟩,⟨⟨(R u79 Z647 79),Z6126,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u42 Z2144 42),(R Z7264 u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u127 Z3292 127),(R Z4733 u76 76)⟩,⟨⟨Z811,Z6699,Z811,Z811⟩,⟨Z2362,(R Z7746 u118 118),Z2362,Z2362⟩,Z3641,(R (R Z4983 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5479 u102 102) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1504,Z6937,Z1504,Z1504⟩,Z2767,(R Z4049 u76 76)⟩,⟨⟨(R u79 Z343 79),(R Z5815 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1929,Z7131,Z1929,Z1929⟩,Z3177,(R Z4532 u96 96)⟩,⟨⟨Z705,(R Z6195 u82 82),Z705,Z705⟩,⟨Z2215,(R Z7354 u83 83),Z2215,Z2215⟩,Z3393,(R Z4766 u124 124)⟩,⟨⟨(R Z1072 u86 86),(R Z6738 u68 68),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7806 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3686,(R (R Z5017 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5707 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7000,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2855,(R Z4098 u76 76)⟩,⟨⟨(R u1 Z414 1),(R (R Z5962 u68 68) u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z2002 u40 40),(R Z7172 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z3228 u118 118),(R Z4590 u102 102)⟩,⟨⟨Z722,Z6411,Z722,Z722⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z7466 u118 118),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,Z3493,(R Z4867 u36 36)⟩,⟨⟨Z1129,(R (R Z6791 u68 68) u118 118),Z1129,Z1129⟩,(R u113 Z2526 113),Z3764,(R Z5046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5745 u96 96) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1712,(R (R Z7034 u116 116) u118 118),Z1712,Z1712⟩,(R u113 Z2952 113),Z4158⟩,⟨⟨(R u90 Z502 90),Z6043,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7238 u82 82),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u127 Z3257 127),Z4676⟩,⟨⟨(R u79 Z752 79),Z6566,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2345,(R Z7695 u118 118),Z2345,Z2345⟩,Z3589,(R Z4903 u124 124)⟩,⟨⟨(R u92 (R u90 Z1317 90) 92),(R Z6884 u82 82),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,(R u49 Z2543 49),Z3832,(R (R Z5139 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5190 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1481,(R Z6916 u82 82),Z1481,Z1481⟩,(R (R Z2671 u20 20) u36 36),Z4002⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5788 u36 36) u124 124),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z7078,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,(R u63 Z3128 63),(R Z4472 u96 96)⟩,⟨⟨(R u79 Z659 79),Z6139,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R (R Z7281 u82 82) u118 118),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,Z3317,(R (R Z4741 u36 36) u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6711 u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2366 42),(R Z7757 u118 118),(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3649,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5616 u36 36) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1514 22),(R Z6968 u116 116),(R u22 Z1514 22),(R u22 Z1514 22)⟩,Z2774,(R Z4076 u76 76)⟩,⟨⟨Z354,(R Z5858 u124 124),Z354,Z354⟩,⟨Z1933,Z7136,Z1933,Z1933⟩,Z3201,(R Z4540 u96 96)⟩,⟨⟨Z710,(R (R Z6223 u82 82) u116 116),Z710,Z710⟩,⟨Z2235,(R (R Z7368 u83 83) u118 118),Z2235,Z2235⟩,Z3410,Z4809⟩,⟨⟨(R u22 Z1082 22),(R (R Z6746 u68 68) u118 118),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7816 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3718,(R (R Z5021 u76 76) u102 102)⟩⟩,⟨⟨⟨Z146,(R (R Z5713 u36 36) u96 96),Z146,Z146⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z7007 u118 118),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,(R (R Z2882 u24 24) u40 40),(R Z4107 u76 76)⟩,⟨⟨(R u65 Z434 65),(R Z5991 u68 68),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u104 Z2009 104),(R (R (R Z7185 u82 82) u83 83) u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u63 Z3238 63),(R Z4608 u102 102)⟩,⟨⟨(R u15 Z731 15),(R Z6523 u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2303,(R Z7488 u118 118),Z2303,Z2303⟩,Z3505,(R (R Z4874 u102 102) u124 124)⟩,⟨⟨(R u88 Z1159 88),(R (R Z6837 u68 68) u118 118),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u113 Z2530 113),Z3774,(R (R Z5052 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5751 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1761 u102 102),(R Z7038 u82 82),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2965,Z4178⟩,⟨⟨(R u15 Z518 15),Z6063,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u42 Z2090 42),(R Z7244 u82 82),(R u42 Z2090 42),(R u42 Z2090 42)⟩,(R u127 Z3263 127),Z4692⟩,⟨⟨(R u15 Z761 15),(R Z6591 u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2350,(R Z7709 u116 116),Z2350,Z2350⟩,Z3613,(R (R Z4911 u36 36) u76 76)⟩,⟨⟨(R u90 Z1324 90),Z6891,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2547 49),Z3866,(R (R Z5148 u36 36) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5460 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1494,(R Z6923 u83 83),Z1494,Z1494⟩,(R u49 Z2719 49),(R Z4014 u102 102)⟩,⟨⟨(R u15 Z308 15),(R (R Z5805 u102 102) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1893,Z7101,Z1893,Z1893⟩,(R u127 Z3151 127),(R Z4506 u124 124)⟩,⟨⟨Z689,(R Z6159 u116 116),Z689,Z689⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z7289 u82 82),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,Z3325,(R Z4747 u76 76)⟩,⟨⟨(R Z941 u20 20),(R Z6720 u68 68),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2378,Z7765,Z2378,Z2378⟩,Z3665,(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5659 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1532 90),(R Z6990 u118 118),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u63 Z2814 63),(R (R Z4083 u36 36) u76 76)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5867,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1943,Z7159,Z1943,Z1943⟩,Z3213,(R (R Z4548 u96 96) u124 124)⟩,⟨⟨Z714,(R Z6234 u83 83),Z714,Z714⟩,⟨(R Z2240 u108 108),(R (R (R Z7395 u83 83) u116 116) u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3456,(R Z4839 u36 36)⟩,⟨⟨(R u22 Z1086 22),(R (R Z6753 u68 68) u82 82),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2478 u40 40),(R Z7841 u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3739,(R (R Z5026 u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5722 u96 96) u102 102),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7013 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u104 (R u88 Z2895 88) 104),(R Z4118 u76 76)⟩,⟨⟨(R u65 Z447 65),(R (R Z6019 u68 68) u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 Z2063 104),(R Z7193 u82 82),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u63 Z3247 63),(R Z4618 u102 102)⟩,⟨⟨(R u79 Z742 79),Z6539,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2319,Z7596,Z2319,Z2319⟩,Z3531,(R Z4881 u124 124)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R (R Z6845 u68 68) u116 116),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R u113 Z2534 113),Z3800,(R (R Z5056 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u22 Z259 22),(R (R (R Z5759 u36 36) u102 102) u124 124),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R Z1786 u36 36),(R Z7045 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u90 Z3009 90),(R Z4326 u96 96)⟩,⟨⟨(R u44 Z580 44),Z6087,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z2130 u106 106),(R Z7249 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3267 63),(R Z4704 u124 124)⟩,⟨⟨(R u15 Z765 15),(R Z6619 u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u42 Z2354 42),(R (R Z7730 u116 116) u118 118),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3617,(R Z4917 u76 76)⟩,⟨⟨(R u90 Z1333 90),(R Z6898 u116 116),(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u113 Z2575 113),Z3878,(R Z5156 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17065 ok17065)
