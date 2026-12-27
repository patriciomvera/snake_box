import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30786 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 9150449837458353291292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13557596300) (lf 127556168007722) (lf 13557596300) (lf 13557596300)) (node (lf 140753663525096) (lf 1098997066267262996) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5033287691) (lf 107213927710748) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 981880387821846574) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 127558315753546) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130777) (lf 91264834207782) (lf 16712130777) (lf 16712130777))) (node (node (lf 7748434236364146507923) (lf 963877534855512118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 8855301948771138011194) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 106994141370981130044981282) (lf 9002812823478508863496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 118760812396592) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 1116988373152940056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9298023808194401632412) (lf 945860935041040404) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315742763) (lf 6567806583544469602324) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 1099005865044639804) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 837764099965665320) (lf 26940786663433) (lf 26940786663433)) (node (lf 1071978770998018190) (lf 134153237332016) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 801730896981262372) (lf 16309182643) (lf 16309182643))) (node (node (lf 147336437276682) (lf 1135014318951071772) (lf 147336437276682) (lf 147336437276682)) (node (lf 35737416622121) (lf 1116994973712973882) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061472918) (lf 1062972121699680338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 127554489548838) (lf 16980599027) (lf 16980599027))) (node (node (lf 954848892909928580) (lf 1080971125838446656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711688361) (lf 9298122896727891165262) (lf 16711688361) (lf 16711688361)) (node (lf 8929278100447367282850) (lf 127552476381192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056881) (lf 134154915053616) (lf 1056881) (lf 1056881))) (node (node (lf 1319063) (lf 1080980466318344216) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705503264) (lf 105014366699556) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1639378441600868458) (lf 127553281327124) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277107) (lf 1098997069488488516) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380318601250) (lf 8855256902879259574312) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410953375891) (lf 105015977672764) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582645) (lf 7231970443788607258660) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301985295) (lf 107214867365946) (lf 5301985295) (lf 5301985295)) (node (lf 12550824083) (lf 1080980470345105492) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855771) (lf 129757943160940) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889361469) (lf 1044946175633473578) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1261025489527685128) (lf 1117024662070427760) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9224227824150620029098) (lf 122604673957896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547813) (lf 846753699786522636) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 1098976173398556722) (lf 3211529) (lf 3211529))) (node (node (lf 270365) (lf 8855193845887406506012) (lf 270365) (lf 270365)) (node (lf 1026937276495052932) (lf 105014367060004) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104127590573) (lf 7748479269057321205780) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506497) (lf 118761349333072) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 95668450738200) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059301) (lf 8855364989270316662824) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327672045589) (lf 127558315704388) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 90166128148516) (lf 16712130775) (lf 16712130775))) (node (node (lf 10738581640) (lf 138550009159804) (lf 10738581640) (lf 10738581640)) (node (lf 1548453) (lf 9298023799943902789678) (lf 1548453) (lf 1548453)) (node (lf 1827031) (lf 1044925282630533128) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975676) (lf 103360267518000) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111115) (lf 1080956277062172696) (lf 14698111115) (lf 14698111115)) (node (lf 12685107373) (lf 127558315245580) (lf 12685107373) (lf 12685107373)) (node (lf 16577781927) (lf 118756651794444) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 972888582803505212) (lf 3522841) (lf 3522841))) (node (node (lf 1351717) (lf 8855220867485170778140) (lf 1351717) (lf 1351717)) (node (lf 180324605132808) (lf 945860936248999974) (lf 180324605132808) (lf 180324605132808)) (node (lf 16040911023) (lf 9002902902068126203924) (lf 16040911023) (lf 16040911023)) (node (lf 3162451) (lf 1099005866521034834) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 9298086840443081441308) (lf 96218610196615) (lf 96218610196615)) (node (lf 15839297676) (lf 105015306240048) (lf 15839297676) (lf 15839297676)) (node (lf 7986896947) (lf 1099005862360285204) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 878301993364799516) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 837769597792239670) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 14497079376) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114393) (lf 6936777503711955402790) (lf 16712114393) (lf 16712114393))) (node (node (lf 15944596496389) (lf 1116999922186387510) (lf 15944596496389) (lf 15944596496389)) (node (lf 12282290327) (lf 9298239979323086733370) (lf 12282290327) (lf 12282290327)) (node (lf 1876163) (lf 1044942874816839688) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 14496170032) (lf 1958111) (lf 1958111))) (node (node (lf 720662262378037388) (lf 1135007169977434136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516151) (lf 81370034987028) (lf 516151) (lf 516151)) (node (lf 15906726091) (lf 765693305882492948) (lf 15906726091) (lf 15906726091)) (node (lf 3424553) (lf 8707755023276515573828) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 11342766245) (lf 963864889532268584) (lf 11342766245) (lf 11342766245)) (node (lf 7583965263) (lf 118760075051058) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 90165322580004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11610988683) (lf 819747502097350696) (lf 11610988683) (lf 11610988683)) (node (lf 1369129474381430824) (lf 963875884916981824) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14564376788) (lf 15571083480) (lf 14564376788) (lf 14564376788)) (node (lf 16846315739) (lf 1062977066549215270) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 1135014321366990912) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232299) (lf 9298239990318203011150) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315693605) (lf 666609713886167052) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 134155988795440) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 1135026961187029016) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 882795691482013732) (lf 565315) (lf 565315)) (node (lf 16175177963) (lf 7305712375291212873748) (lf 16175177963) (lf 16175177963)) (node (lf 3424567) (lf 1099005865581510724) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 96218878664843) (lf 7822257249148155150376) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929188018558074372242) (lf 1099000917242314812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 1044938478649311268) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1695887) (lf 113261241720910) (lf 1695887) (lf 1695887)) (node (lf 133603213631667) (lf 1117010366875762774) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126021967331803290) (lf 1044912088490803208) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68726792364093) (lf 1062942977796210730) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 94568469200920) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 127556167729160) (lf 1548349) (lf 1548349)) (node (lf 7449927751) (lf 76971988353036) (lf 7449927751) (lf 7449927751)) (node (lf 3260685) (lf 1098997068280528946) (lf 3260685) (lf 3260685))) (node (node (lf 1319069) (lf 837764099160358940) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 1062972118612672548) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 15571026000) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7305658333200028598407) (lf 113262784528408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884139) (lf 8855392010868080934952) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704738771155) (lf 1099000917779185732) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577781943) (lf 118758262407204) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 837765199141748782) (lf 5570207763) (lf 5570207763)) (node (lf 2007205) (lf 9150539919346505515054) (lf 2007205) (lf 2007205)) (node (lf 193520221159456) (lf 747672310303211528) (lf 193520221159456) (lf 193520221159456)) (node (lf 1056887) (lf 107757508788272) (lf 1056887) (lf 1056887))) (node (node (lf 15944730714125) (lf 102266124582936) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021037) (lf 1004393986301149204) (lf 139100906021037) (lf 139100906021037)) (node (lf 136905372803301) (lf 738671705970737172) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440925) (lf 118759872921660) (lf 3440925) (lf 3440925))) (node (node (lf 1315106069256880132) (lf 7084369465202851627036) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175328513094792527882) (lf 105014501277734) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186161) (lf 118757188567060) (lf 70926084186161) (lf 70926084186161)) (node (lf 3342675) (lf 129757943103596) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 8043744272225569259548) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197556295) (lf 12818448432) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 747687703466000420) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 927848736091652124) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 963870387358842934) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415315) (lf 15570821200) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712016089) (lf 846767995585265702) (lf 16712016089) (lf 16712016089))) (node (node (lf 10182981046450943836164) (lf 963877535123947578) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499305) (lf 8043735284817523802176) (lf 1499305) (lf 1499305)) (node (lf 1892547) (lf 1044943974328483848) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 134148203872304) (lf 2105473) (lf 2105473))) (node (node (lf 846764701413179532) (lf 927847081589604376) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564855) (lf 1062954525352886292) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 801722100888240148) (lf 16846250187) (lf 16846250187)) (node (lf 3260715) (lf 1098986069003206724) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3228021) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 1135001675372658728) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 1062972119552196658) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 127554355068964) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11610988677) (lf 1080956280485314600) (lf 11610988677) (lf 11610988677)) (node (lf 63225878470707) (lf 1135012670757371968) (lf 63225878470707) (lf 63225878470707)) (node (lf 16644776148) (lf 134155385634932) (lf 16644776148) (lf 16644776148)) (node (lf 16846119099) (lf 1098971775351783466) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 981901277938794580) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 9298239996915272777818) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709733) (lf 7748299120674179547148) (lf 15906709733) (lf 15906709733)) (node (lf 1157563659344281792) (lf 972885283597484082) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1237135) (lf 6420223628153316507676) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 1004411579561197604) (lf 1614019) (lf 1614019)) (node (lf 15906726061) (lf 972875385979420692) (lf 15906726061) (lf 15906726061)) (node (lf 3391803) (lf 127557845958726) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 129204227498123) (lf 7600923341861002149928) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132995625029) (lf 107764957970500) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513108) (lf 972885282657959972) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892706439) (lf 117659288232022) (lf 13892706439) (lf 13892706439)) (node (lf 1466533) (lf 1117024660526923888) (lf 1466533) (lf 1466533)) (node (lf 6241869853) (lf 7305577260705321746440) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792886373586534460) (lf 882803388063301680) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85232590957988797898440714) (lf 981870486713761816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311901) (lf 860285394758287372) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 972880883000770572) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 1099005864373551154) (lf 3195157) (lf 3195157))) (node (node (lf 303139) (lf 963864888726962204) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 105014500917286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449731119) (lf 972885281584218132) (lf 7449731119) (lf 7449731119)) (node (lf 3424585) (lf 129749620588624) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11342520455) (lf 117660831105048) (lf 11342520455) (lf 11342520455)) (node (lf 130303739076749) (lf 9150666016837537234984) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470319253) (lf 127556637941830) (lf 134704470319253) (lf 134704470319253)) (node (lf 1693423836756623476) (lf 127554355429412) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10403094675) (lf 963865988708352046) (lf 10403094675) (lf 10403094675)) (node (lf 16443220117) (lf 7896071254737473241142) (lf 16443220117) (lf 16443220117)) (node (lf 843877) (lf 972870987127537672) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 127556502716464) (lf 2105595) (lf 2105595))) (node (node (lf 33537319477269) (lf 117659287601176) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980123837) (lf 860285395295158292) (lf 16980123837) (lf 16980123837)) (node (lf 9150666052579048063144) (lf 738671708923527188) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408159) (lf 1098981670956695612) (lf 3408159) (lf 3408159))) (node (node (lf 15369347237) (lf 7822257242551085383708) (lf 15369347237) (lf 15369347237)) (node (lf 13893197963) (lf 1098983323579875366) (lf 13893197963) (lf 13893197963)) (node (lf 13577380161132323012656) (lf 1098959680724140052) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3473751) (lf 1099008067020685420) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 9150666010240467468316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 12818546736) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 9002758795676143108132) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 981891931620196380) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 864793394579767354) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116164807) (lf 134155384815696) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 8707745999584586399782) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312389) (lf 927847087293972544) (lf 10537312389) (lf 10537312389)) (node (lf 16711606441) (lf 9298122889031309770816) (lf 16711606441) (lf 16711606441)) (node (lf 1925283) (lf 1098953083654373384) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 1098993765584617520) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 1116998268757737496) (lf 221199) (lf 221199)) (node (lf 11806208975238779502624) (lf 860278799299035172) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 68727060930667) (lf 81369229557780) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244337) (lf 9002956971651933814852) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 15637749897) (lf 7822203205952626606120) (lf 15637749897) (lf 15637749897)) (node (lf 118211795902611) (lf 909832140706365500) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 801730898994544676) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1417357) (lf 107214062059566) (lf 1417357) (lf 1417357)) (node (lf 11289920815357025861650) (lf 1080977171810222158) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765696388745191374874) (lf 129757338239068) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68727732084829) (lf 972885283060613162) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 18143619751945) (lf 1117012567442522202) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816351084699) (lf 860278797419986952) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 738667307924226060) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 9002902918560800620594) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 7600815248872875294748) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613893) (lf 945860936114782244) (lf 1613893) (lf 1613893)) (node (lf 16980517101) (lf 7231970434992514236436) (lf 16980517101) (lf 16980517101)) (node (lf 3375425) (lf 127556905467978) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 95668450910254) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695816810658) (lf 9150449844055423057960) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 46734814781461) (lf 122610043617348) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 1044943976207532068) (lf 7986798647) (lf 7986798647))) (node (node (lf 87970460827784) (lf 131952939393136) (lf 87970460827784) (lf 87970460827784)) (node (lf 16443220147) (lf 7822257252446690033710) (lf 16443220147) (lf 16443220147)) (node (lf 6241820701) (lf 9002677715489687502856) (lf 6241820701) (lf 6241820701)) (node (lf 141304224653501) (lf 1098976173398310960) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698127515) (lf 783718697226534936) (lf 14698127515) (lf 14698127515)) (node (lf 12953559227) (lf 122610043158540) (lf 12953559227) (lf 12953559227)) (node (lf 15638257831) (lf 8707745985290935238668) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 882808887232200764) (lf 3326229) (lf 3326229))) (node (node (lf 1351843) (lf 1135001674567352348) (lf 1351843) (lf 1351843)) (node (lf 4765294601) (lf 1004406082137194534) (lf 4765294601) (lf 4765294601)) (node (lf 16175194287) (lf 891794095449096212) (lf 16175194287) (lf 16175194287)) (node (lf 3293515) (lf 1099008059235991632) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1006739467) (lf 136352529055768) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 864786797510000686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704470204565) (lf 118760813355082) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716776947828) (lf 765703199339659302) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 14161207443) (lf 1116999921649516590) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 9298086854736732602422) (lf 30239992635415) (lf 30239992635415)) (node (lf 876647) (lf 74772159791112) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 945864778902454320) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 138550008840216) (lf 51131384569869) (lf 51131384569869)) (node (lf 12684992669) (lf 1004410478975811604) (lf 12684992669) (lf 12684992669)) (node (lf 1117024664621449384) (lf 6936723450620822208532) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178789) (lf 1062968271932588092) (lf 3178789) (lf 3178789))) (node (node (lf 30239724199943) (lf 7600923335263932383260) (lf 30239724199943) (lf 30239724199943)) (node (lf 13624713357) (lf 1004410480452206634) (lf 13624713357) (lf 13624713357)) (node (lf 1153054011731837160) (lf 9002956945263654748180) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553314) (lf 9298023790048298139676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129755929673868) (lf 127558315491370) (lf 129755929673868) (lf 129755929673868)) (node (lf 1990771) (lf 127553281687572) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 783715955829489692) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 1080959579624177710) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098997070629994644) (lf 1099000918181838922) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17249018101) (lf 118758396264486) (lf 17249018101) (lf 17249018101))) (node (node (lf 1220629) (lf 981884785264377910) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503480342) (lf 9298023806540972556346) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892581) (lf 1044938476770263048) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 127556905418800) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736230924) (lf 1135002771930857496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 1004418175557320724) (lf 1564735) (lf 1564735)) (node (lf 7181262891) (lf 6936741465019331723284) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 891820483728162884) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 864785697729937448) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092016033906830) (lf 1004406082942500914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 846766893926055972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1206980094170578948) (lf 94569275613224) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695688745) (lf 1135009372222488634) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 1098993770618060882) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 1098969576328790054) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 1116998271643877440) (lf 1237015) (lf 1237015)) (node (lf 136352328237224) (lf 8855419053356566134862) (lf 136352328237224) (lf 136352328237224)) (node (lf 1876069) (lf 1062977064535949320) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 15570010160) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 1135023662652096536) (lf 1319055) (lf 1319055)) (node (lf 12953559201) (lf 860285396368900132) (lf 12953559201) (lf 12953559201)) (node (lf 1639378441399517284) (lf 1098959680723877908) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309875) (lf 127556502913092) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 9297978760649094119464) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 127558315638844) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641205973) (lf 846766895268331556) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1171595) (lf 105564660326464) (lf 1171595) (lf 1171595)) (node (lf 16308986035) (lf 1117009267364134996) (lf 16308986035) (lf 16308986035)) (node (lf 1126021967331868874) (lf 134155989409908) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366109) (lf 118758664962090) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1261025489527668744) (lf 1135039060579942512) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9224227824150620029082) (lf 118760074706952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369543845) (lf 882782497342357516) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 1044950574216921138) (lf 3178765) (lf 3178765))) (node (node (lf 4362346521) (lf 9297915703657241051164) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 127556167958564) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 972880883537641492) (lf 15906676909) (lf 15906676909)) (node (lf 3522881) (lf 127557442355280) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 107214061027352) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 9150512894450206359592) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135043605) (lf 1062957277017636932) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 127554355331108) (lf 16577880279) (lf 16577880279))) (node (node (lf 10738565256) (lf 138551552737404) (lf 10738565256) (lf 10738565256)) (node (lf 1548437) (lf 7822347324439237607470) (lf 1548437) (lf 1548437)) (node (lf 1827023) (lf 8707601867903835865096) (lf 1827023) (lf 1827023)) (node (lf 1153060609606910140) (lf 127555965780016) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698373275) (lf 1134999473395925016) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 860277698713649172) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 127557845483532) (lf 15503777959) (lf 15503777959)) (node (lf 3277083) (lf 909830484996472892) (lf 3277083) (lf 3277083))) (node (node (lf 1315073083908046852) (lf 9150368772665060474908) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 180325276237832) (lf 1004418176765280294) (lf 180325276237832) (lf 180325276237832)) (node (lf 16040714415) (lf 909808493958610964) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 15571026012) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 8043735265026314502172) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 105015977410608) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 747687701318516772) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476770955) (lf 878304192388087836) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 864791195556511798) (lf 61026049810471) (lf 61026049810471)) (node (lf 1540295949585891350) (lf 14967046224) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141303956185305) (lf 9002812839971183280166) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46731190542357) (lf 1135007172595253302) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577388711) (lf 7822347334334842257472) (lf 16577388711) (lf 16577388711)) (node (lf 1876131) (lf 8707745983091911983112) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 6174670896) (lf 1958079) (lf 1958079))) (node (node (lf 846764701413228692) (lf 864793387331960856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 516143) (lf 105013293318164) (lf 516143) (lf 516143)) (node (lf 15906726059) (lf 972870987932844052) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 118760409792580) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 981879288041783336) (lf 92919941079177) (lf 92919941079177)) (node (lf 925777) (lf 122610043469874) (lf 925777) (lf 925777)) (node (lf 112434676557187077582389332) (lf 945846087204601892) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1155211) (lf 878301994170105896) (lf 1155211) (lf 1155211)) (node (lf 11216124835161333678120) (lf 981890283426496576) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136354006221012) (lf 129756869156972) (lf 136354006221012) (lf 136354006221012)) (node (lf 16846315707) (lf 846770192460939306) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 1080977173353726030) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 9298140914424935563348) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 6567707499954620760076) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 1099008059235991600) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269903) (lf 1117024657037197336) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 882810541331480612) (lf 581699) (lf 581699)) (node (lf 132507057873069) (lf 7453286327881157722132) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506487) (lf 9003074065242245660740) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 129204361732267) (lf 7896044225443127574568) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206032956583854226) (lf 1004411581708681284) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980549861) (lf 8707709969688055742500) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 113262785298510) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 1135024765385277526) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 6567707497755597504520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 118758665060394) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 837755296490422296) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 860268902083624972) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449927719) (lf 127552744456204) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 127555294953522) (lf 3293453) (lf 3293453))) (node (node (lf 12953329821) (lf 864785696924631068) (lf 12953329821) (lf 12953329821)) (node (lf 118211393151111) (lf 1098983323445657636) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 7453367392674450538516) (lf 7584211047) (lf 7584211047)) (node (lf 3260741) (lf 129756868477008) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 116559171977240) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 9298113868637915480104) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530389) (lf 118760544919622) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 127557845680164) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 864786796906020910) (lf 3422773267) (lf 3422773267)) (node (lf 2007189) (lf 9298113871936450363438) (lf 2007189) (lf 2007189)) (node (lf 193522637176864) (lf 972868788104249352) (lf 193522637176864) (lf 193522637176864)) (node (lf 1007735) (lf 945863679390810160) (lf 1007735) (lf 1007735))) (node (node (lf 33537051025429) (lf 105564659515416) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021021) (lf 860280997248581652) (lf 139100906021021) (lf 139100906021021)) (node (lf 132506789388457) (lf 7231862348601457147924) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490077) (lf 103360267681852) (lf 3490077) (lf 3490077))) (node (node (lf 11611218085) (lf 8855256896282189807644) (lf 11611218085) (lf 11611218085)) (node (lf 12175328519691862294538) (lf 127556167974950) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722499121) (lf 81370035126292) (lf 62129722499121) (lf 62129722499121)) (node (lf 3391829) (lf 134155989614708) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 9298122869240100470812) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 43435743043599) (lf 115461539381296) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 972868789983297572) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 954852741669879836) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 1080963977670688822) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748119) (lf 15571083344) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 882796791798988838) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537312403) (lf 981891933633462330) (lf 10537312403) (lf 10537312403)) (node (lf 2039991) (lf 8855392024062220468288) (lf 2039991) (lf 2039991)) (node (lf 1892515) (lf 118756383260680) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 118761349333040) (lf 8658067577) (lf 8658067577))) (node (node (lf 270359) (lf 954868679756480536) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 1062972117538930708) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 846758097833033748) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 972892981386952772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 11342749833) (lf 6715398561528040243240) (lf 11342749833) (lf 11342749833)) (node (lf 102158438020455122562727954) (lf 1099000916571226162) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250566740) (lf 1062939679261065252) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1155205) (lf 1116999921246863400) (lf 1155205) (lf 1155205)) (node (lf 11289668611578869858322) (lf 954876382243618894) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1794139) (lf 15570821212) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 6936777505910978658346) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 1117010368419266646) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 9298276037806919712880) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443580645) (lf 972858892767887372) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 1044942877635412018) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 6715371533333206204444) (lf 1826967) (lf 1826967)) (node (lf 1630403) (lf 909832139095752740) (lf 1630403) (lf 1630403)) (node (lf 139104396091621) (lf 801722103706828820) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522875) (lf 1062977068696698950) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (node (lf 102816082649227) (lf 7822284270745919422504) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 122608700489796) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 1044942876695887908) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 117660831809622) (lf 13892968591) (lf 13892968591)) (node (lf 1466517) (lf 1135039059036438640) (lf 1466517) (lf 1466517)) (node (lf 51133398294557) (lf 666607517010395144) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 97861903990832) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 1080949679992307736) (lf 10537361555) (lf 10537361555)) (node (lf 1423172670715281436) (lf 860290892316508172) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16040927463) (lf 1044938477038698508) (lf 16040927463) (lf 16040927463)) (node (lf 3227925) (lf 9003074055346641010738) (lf 3227925) (lf 3227925))) (node (node (lf 319523) (lf 981879287236476956) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 860285396503117862) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 882786896999645204) (lf 16175194347) (lf 16175194347)) (node (lf 3457353) (lf 134148203970640) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11342520453) (lf 119859854393368) (lf 11342520453) (lf 11342520453)) (node (lf 130304812884109) (lf 9298239969427482083368) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771141) (lf 127558315720774) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693423836756623476) (lf 1062977066414997540) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12013707411) (lf 981880387217866798) (lf 12013707411) (lf 12013707411)) (node (lf 16443023509) (lf 8855301946572114755638) (lf 16443023509) (lf 16443023509)) (node (lf 876645) (lf 846751500763267080) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 1062957271447273520) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 119858310889496) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557073053) (lf 846758098034458644) (lf 106115557073053) (lf 106115557073053)) (node (lf 1080992019110461608) (lf 8707601874500905631764) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440927) (lf 945859282015502396) (lf 3440927) (lf 3440927))) (node (node (lf 8412490009117514285188) (lf 8855274910680699322396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504331) (lf 1099000915765919782) (lf 14698504331) (lf 14698504331)) (node (lf 132507192107241) (lf 972892978165727252) (lf 132507192107241) (lf 132507192107241)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 9298239962830412316700) (lf 1384489) (lf 1384489)) (node (lf 1071978770998051014) (lf 14966030384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 765702099828031524) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094170578948) (lf 1080953531236483100) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176664260774) (lf 927843789363068986) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 118761350226002) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 1044943976341749798) (lf 8389615707) (lf 8389615707))) (node (node (lf 117108525670533) (lf 927848738507571264) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581225) (lf 9150666030031676768320) (lf 1581225) (lf 1581225)) (node (lf 1990851) (lf 118756383358984) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 14496268336) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 954876376337989656) (lf 188431) (lf 188431)) (node (lf 11806492703664705601584) (lf 1004393987374891044) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 13429788193594314408036) (lf 945837291111579668) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162419) (lf 118760409890884) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 9150368779262130241576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 133605361361107) (lf 1004413780195098684) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549875) (lf 972875387053162532) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537246853) (lf 100067102187574) (lf 10537246853) (lf 10537246853)) (node (lf 12550856883) (lf 1117005968829251662) (lf 12550856883) (lf 12550856883)) (node (lf 12765696388745191309338) (lf 134153237332060) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 68727732019261) (lf 7453376411968333201450) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330320810210796666888) (lf 1135026963804553306) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 105012487651336) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 7231862344203410636812) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 9002920932959310135346) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 7822176177757792567324) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 1004418176631062564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091565) (lf 7305757411287486660628) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408193) (lf 1062960569982255178) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 107212852920344) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 9298023796645367906344) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158293) (lf 107764958068804) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 909817290051633188) (lf 7986667575) (lf 7986667575))) (node (node (lf 87970460827784) (lf 131954482970736) (lf 87970460827784) (lf 87970460827784)) (node (lf 12013838485) (lf 9297996778346138517550) (lf 12013838485) (lf 12013838485)) (node (lf 8389369885) (lf 6936714436824497684488) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527037) (lf 882808885621522480) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627475) (lf 864783491727163416) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187757) (lf 105012756447244) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911047) (lf 118756651696140) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 1044942878306500668) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 6862972507520915324956) (lf 1368227) (lf 1368227)) (node (lf 5436399625) (lf 882810541465698342) (lf 5436399625) (lf 5436399625)) (node (lf 16040943823) (lf 972886381095862292) (lf 16040943823) (lf 16040943823)) (node (lf 3359055) (lf 118761349414994) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2885787659) (lf 138551552344088) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674252) (lf 927837192293302318) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098997070630109380) (lf 122610043666506) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130805) (lf 6936741474914936373286) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013756563) (lf 1135002774548742190) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258023) (lf 9298239977124063477814) (lf 65424633258023) (lf 65424633258023)) (node (lf 942183) (lf 118756382998536) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 118760543928368) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 819750793317302296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091053) (lf 1004411578487455764) (lf 16980091053) (lf 16980091053)) (node (lf 1925227) (lf 747678907372978196) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 1098997068951617596) (lf 3195173) (lf 3195173))) (node (node (lf 56628540203047) (lf 7822284264148849655836) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906463885) (lf 118760074985514) (lf 15906463885) (lf 15906463885)) (node (lf 132507124990184) (lf 118757188665364) (lf 132507124990184) (lf 132507124990184)) (lf 3440987))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 8043708243428550230044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15839346828) (lf 1062972119015325738) (lf 15839346828) (lf 15839346828)) (node (lf 7852679251) (lf 1098959680724238356) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 878297595318222876) (lf 5033517067) (lf 5033517067)) (node (lf 26941189316623) (lf 1116988376643207214) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 115461539381328) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 127554489286694) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15944596496403) (lf 981891933365026870) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282388647) (lf 9298113878533520130106) (lf 12282388647) (lf 12282388647)) (node (lf 1925349) (lf 882780299124572168) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 1098989367538040880) (lf 2023647) (lf 2023647))) (node (node (lf 103914386186381) (lf 864791188308672536) (lf 103914386186381) (lf 103914386186381)) (node (lf 532543) (lf 118760074805268) (lf 532543) (lf 532543)) (node (lf 16040960235) (lf 7231889370199221420052) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 972886384317087812) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 1333088032240467976) (lf 927836092513239080) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 663631) (lf 882810542271004722) (lf 663631) (lf 663631)) (node (lf 2007157) (lf 882795691481890852) (lf 2007157) (lf 2007157))) (node (node (lf 147336437276676) (lf 107213927809064) (lf 147336437276676) (lf 147336437276676)) (node (lf 62126769446959) (lf 927847087897952320) (lf 62126769446959) (lf 62126769446959)) (node (lf 136903762043093) (lf 14497079388) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980599003) (lf 118758396624934) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 1116999922857476160) (lf 1677910035) (lf 1677910035)) (node (lf 1531963) (lf 9298140911126400680014) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 1099005861554978824) (lf 7852630117) (lf 7852630117)) (node (lf 1056833) (lf 134148203970608) (lf 1056833) (lf 1056833))) (node (node (lf 1564833) (lf 1135024762163740696) (lf 1564833) (lf 1564833)) (node (lf 17248559293) (lf 1004400584444756004) (lf 17248559293) (lf 17248559293)) (node (lf 1639378441600868452) (lf 6936777493816350752788) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326259) (lf 1098986069003305028) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 7084387486198430908456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056162730178) (lf 1062954528037240892) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114405) (lf 972880884611383332) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171591) (lf 105564659540032) (lf 1171591) (lf 1171591)) (node (lf 16308920467) (lf 1135023665873649748) (lf 16308920467) (lf 16308920467)) (node (lf 999919527894007962) (lf 134155989672052) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366077) (lf 93464663031850) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 1135043458626453624) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 122610043125768) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041038983332) (lf 76971183046668) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195149) (lf 9002956961756329164850) (lf 3195149) (lf 3195149))) (node (node (lf 270361) (lf 783720903631814684) (lf 270361) (lf 270361)) (node (lf 5839118407) (lf 127558315442212) (lf 5839118407) (lf 5839118407)) (node (lf 16980484269) (lf 846758099980615700) (lf 16980484269) (lf 16980484269)) (node (lf 3547567) (lf 1062964968028782672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 107214597963800) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125925) (lf 9298086847040151207976) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308438262509764628) (lf 1062972120760156228) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880247) (lf 1062939679261327396) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 819750800632234030) (lf 1204243) (lf 1204243)) (node (lf 2007229) (lf 8855364992568851546158) (lf 2007229) (lf 2007229)) (node (lf 8657805393) (lf 9002749773083725561864) (lf 8657805393) (lf 8657805393)) (node (lf 1139548161054703804) (lf 1098981670956531760) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8043618171440365453450) (lf 95669054717976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 1004392886789505044) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266164902) (lf 127552744816652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 1044946176841433148) (lf 3375389) (lf 3375389))) (node (node (lf 1315106069458231330) (lf 9297942725255005323292) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 180325276221448) (lf 118760074952742) (lf 180325276221448) (lf 180325276221448)) (node (lf 8855513644349823500462) (lf 909808494763917332) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 129756868477020) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 8855392004271011168284) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 107764957872176) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332403) (lf 6936723459416915230756) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 864780749122306076) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810447) (lf 927841590339813430) (lf 61026049810447) (lf 61026049810447)) (node (lf 1540295949585793046) (lf 12818546768) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 17249018089) (lf 846767994779959334) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182728842672787832836) (lf 1135014320695902262) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 8855365002464456196160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 891787498379329544) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 15569911856) (lf 1827007) (lf 1827007))) (node (node (lf 846764701413228684) (lf 1116994970222805016) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581247) (lf 127556167827476) (lf 1581247) (lf 1581247)) (node (lf 16040943819) (lf 765693306687799316) (lf 16040943819) (lf 16040943819)) (node (lf 3195179) (lf 127556502814788) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 1080958479844114472) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 105015306584114) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 118758262046756) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11610988683) (lf 864783498371137576) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 1080969475228827712) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 129757339123820) (lf 136354006221012) (lf 136354006221012)) (node (lf 16846250203) (lf 118758664699946) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 1117005970372755534) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 9298239993616737894484) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564517) (lf 7231790286609372577804) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 1044938479588835378) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 1135039055815114776) (lf 1564827) (lf 1564827)) (node (lf 614467) (lf 1004410480049553444) (lf 614467) (lf 614467)) (node (lf 16980484331) (lf 801722102901522452) (lf 16980484331) (lf 16980484331)) (node (lf 3522871) (lf 118760544010310) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 102815948431499) (lf 8855274917277769089064) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 909834889686761540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549845) (lf 9002857874867945439268) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892706443) (lf 116559776604244) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 1080983768879988826) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241869909) (lf 6936642379230459625480) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 1062977066817650730) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127827) (lf 864776894657298456) (lf 6107127827) (lf 6107127827)) (node (lf 68723839311931) (lf 860277698176778252) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798663) (lf 9002812825677532119052) (lf 7986798663) (lf 7986798663)) (node (lf 3326221) (lf 1098976173398655026) (lf 3326221) (lf 3326221))) (node (node (lf 1581217) (lf 927836091707932700) (lf 1581217) (lf 1581217)) (node (lf 1035945575865442498) (lf 1099000915631702052) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 882786896194338836) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 134154915053648) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2751668233) (lf 116561319460888) (lf 2751668233) (lf 2751668233)) (node (lf 103915460010125) (lf 8043744278822639026216) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704470319301) (lf 122610043633734) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150697582724241866934) (lf 1062968270321975332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 864786790463569966) (lf 5570453523) (lf 5570453523)) (node (lf 12684927125) (lf 9298239972726016966702) (lf 12684927125) (lf 12684927125)) (node (lf 1585337443753263136) (lf 1044926382142177288) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 974959) (lf 118760409694256) (lf 974959) (lf 974959))) (node (node (lf 51131384569883) (lf 113261241024536) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953559213) (lf 1004396185324437524) (lf 12953559213) (lf 12953559213)) (node (lf 136904835899561) (lf 738671708118220820) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522845) (lf 127555965943868) (lf 3522845) (lf 3522845))) (node (node (lf 11342749829) (lf 9297978754052024352796) (lf 11342749829) (lf 11342749829)) (node (lf 14698537163) (lf 1062954526560845862) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323242064) (lf 127553281589268) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3359063) (lf 129757942218844) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 8855419025868775440412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920481182758551566) (lf 14497079344) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16443662547) (lf 1044926384021225508) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 963877533110681628) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 1116992774689718326) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 129755190755408) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 972885282792177702) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 1116999922454822970) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953510057) (lf 9150539929242110165056) (lf 12953510057) (lf 12953510057)) (node (lf 1990891) (lf 127552476282888) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 115454895603760) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 963875879145439256) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 1098983322371915796) (lf 1581121) (lf 1581121)) (node (lf 15772246187) (lf 882786895388868628) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 945863680062013508) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 2483200005) (lf 2483200005)) (node (lf 15637749925) (lf 6862972514117985091624) (lf 15637749925) (lf 15637749925)) (node (lf 120410953392339) (lf 882810542942093372) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320661) (lf 1098968476816900132) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11611119757) (lf 1134999476013858856) (lf 11611119757) (lf 11611119757)) (node (lf 11289920815357227327522) (lf 963883581498376270) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398278219) (lf 15571083356) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 972880885014036522) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 1135024766928781398) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 15571083327) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638241477) (lf 666609716838957068) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 8707746006181656166450) (lf 3227907) (lf 3227907))) (node (node (lf 1564815) (lf 6862945485923151052828) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 1004413778584485924) (lf 1663171) (lf 1663171)) (node (lf 16175177957) (lf 1044932980017348628) (lf 16175177957) (lf 16175177957)) (node (lf 3277117) (lf 1099005865715728454) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 7896071247040891846696) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995624981) (lf 945863686705791044) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 8707745998485074772004) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722761) (lf 119858311487578) (lf 9597722761) (lf 9597722761)) (node (lf 2007219) (lf 1135043457082949752) (lf 2007219) (lf 2007219)) (node (lf 68725718605853) (lf 1044916486537379848) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 118759201587248) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361547) (lf 1134992876326060056) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656265465914) (lf 882810539720867852) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16577798375) (lf 882782498147827724) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 882808886426894396) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 1080958479038808092) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 1004400584578973734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 1044942875622146068) (lf 16175194343) (lf 16175194343)) (node (lf 3162443) (lf 129757942218832) (lf 3162443) (lf 3162443)))) (node (node (node (lf 92368171745412) (lf 131952334995480) (lf 92368171745412) (lf 92368171745412)) (node (lf 846771849111306380) (lf 819750801236213806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307415701) (lf 1062972120894373958) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161204) (lf 1099005863434027044) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161191059) (lf 1080959579020197934) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675118133396) (lf 9298023804341949300790) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 942181) (lf 882780298319101960) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 1098986069003108400) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 131952938975256) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472877) (lf 860290892853379092) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117020816129425576) (lf 747678905225494548) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490079) (lf 118759873019964) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 9150422815860589019164) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 860290894329774122) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419347177) (lf 945837291782946836) (lf 141303419347177) (lf 141303419347177)) (lf 3539287)))) (node (node (node (node (lf 1204363) (lf 3260781) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 783720904437121064) (lf 26940786663461) (lf 26940786663461)) (node (lf 999912930287337614) (lf 15570821168) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 765702101975515172) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094170578948) (lf 1116999920441557020) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176664260750) (lf 954865387127341114) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 122610043732050) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 118758396526630) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295474325) (lf 981891934036115520) (lf 14295474325) (lf 14295474325)) (node (lf 2040001) (lf 9298239982621621616704) (lf 2040001) (lf 2040001)) (node (lf 1990819) (lf 127557845450760) (lf 1990819) (lf 1990819)) (node (lf 1056889) (lf 15571025968) (lf 1056889) (lf 1056889))) (node (node (lf 10551816850932691550222) (lf 1080977167783411736) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 11806492703664705601568) (lf 860280998322323492) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314408036) (lf 118757188304916) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195187) (lf 127557845942340) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 9297942731852075089960) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 118760075132988) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 8707664933691781955620) (lf 16443662549) (lf 16443662549))) (node (node (lf 11611119757) (lf 107214598930486) (lf 11611119757) (lf 11611119757)) (node (lf 12282388627) (lf 1135020367338766414) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 134155384815708) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558125) (lf 909820588586516522) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1261025489527685140) (lf 1135026965952036954) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 138001260044443) (lf 882810539452432392) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906676901) (lf 1044925282898968588) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 118759201833010) (lf 3318163) (lf 3318163))) (node (node (lf 2214830105) (lf 7895963154052764991516) (lf 2214830105) (lf 2214830105)) (node (lf 15369674949) (lf 118760074936356) (lf 15369674949) (lf 15369674949)) (node (lf 16175177901) (lf 7453331363877431509012) (lf 16175177901) (lf 16175177901)) (node (lf 3440961) (lf 118760812544074) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 11544059928) (lf 13355786375) (lf 13355786375)) (node (lf 8633913990596238000266) (lf 7896134297435675148328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045637) (lf 122608700588100) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 945846087204864036) (lf 16712130803) (lf 16712130803))) (node (node (lf 9530605704) (lf 136350985904248) (lf 9530605704) (lf 9530605704)) (node (lf 16443138213) (lf 7600923345159537033262) (lf 16443138213) (lf 16443138213)) (node (lf 68725718556701) (lf 738665111048454152) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975724) (lf 103359462211632) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111123) (lf 927833887449874456) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187741) (lf 122604942491660) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911015) (lf 76971988615180) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 1044943977818144828) (lf 3424537) (lf 3424537))) (node (node (lf 1400995) (lf 7084333436405832597532) (lf 1400995) (lf 1400995)) (node (lf 5436383241) (lf 1004410480183771174) (lf 5436383241) (lf 5436383241)) (node (lf 16040943791) (lf 891794096254402580) (lf 16040943791) (lf 16040943791)) (node (lf 3440975) (lf 1098997070428012626) (lf 3440975) (lf 3440975)))) (node (node (node (lf 5033271307) (lf 756694358065217564) (lf 5033271307) (lf 5033271307)) (node (lf 8707709974640019669132) (lf 954858790057574446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972894631594852500) (lf 122609103241290) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905775456473) (lf 801731996492890150) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161240211) (lf 1135014320159031342) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 7600923351756606799930) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 942187) (lf 127552476020744) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 127556636950576) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 864786790262095896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 1004413777510744084) (lf 16980091037) (lf 16980091037)) (node (lf 8255283307) (lf 972868788909555732) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 127555966042172) (lf 3227941) (lf 3227941))) (node (node (lf 56628003266567) (lf 8043645193033766928412) (lf 56628003266567) (lf 56628003266567)) (node (lf 15906414733) (lf 122610043404330) (lf 15906414733) (lf 15906414733)) (node (lf 140753663541484) (lf 127557845549076) (lf 140753663541484) (lf 140753663541484)) (lf 3490139))))) (node (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (node (lf 100617059377319) (lf 8855364982673246896156) (lf 100617059377319) (lf 100617059377319)) (node (lf 129755929673868) (lf 1099000916034355242) (lf 129755929673868) (lf 129755929673868)) (node (lf 7852679219) (lf 1062977065341255700) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 819744752848519196) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 1135002775152721966) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426781003847) (lf 122609640030288) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114409) (lf 1098969576328527910) (lf 16712114409) (lf 16712114409))) (node (node (lf 46730922074131) (lf 1080963977066709046) (lf 46730922074131) (lf 46730922074131)) (node (lf 12282388631) (lf 9298140900131284402234) (lf 12282388631) (lf 12282388631)) (node (lf 1990885) (lf 972885280778911752) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 115454224498736) (lf 2023615) (lf 2023615))) (node (node (lf 6936696433977169445004) (lf 1080963973643681816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516155) (lf 122610043224084) (lf 516155) (lf 516155)) (node (lf 16846266603) (lf 7453250299084138692628) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 1044943978355015748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 1333091880732508168) (lf 954857690277511208) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7583965263) (lf 1004411580500721714) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867109) (lf 909817289648767012) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537246859) (lf 783718705078321192) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446953) (lf 954868685662224448) (lf 62126769446953) (lf 62126769446953)) (node (lf 136354006221012) (lf 15571026111) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980598971) (lf 127557845696550) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 1135012670153392192) (lf 1677910023) (lf 1677910023)) (node (lf 33539064487979) (lf 9150666037728258162766) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 6051198665889813790732) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 129757942218800) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826977) (lf 1080983764853276696) (lf 1826977) (lf 1826977)) (node (lf 1153027620231151776) (lf 860290893927120932) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139104396091627) (lf 7231925398996240449556) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359031) (lf 1062977068562481220) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 7600896320263237877800) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043744303020015894674) (lf 1062972120223285308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 846766896073637924) (lf 16712114389) (lf 16712114389))) (node (node (lf 1433743) (lf 107215270019136) (lf 1433743) (lf 1433743)) (node (lf 102816619585683) (lf 1080981569856733270) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126021967331868826) (lf 1099008066416705644) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329235005) (lf 127554757984298) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946378251) (lf 756690501989793816) (lf 1946378251) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 122604674056200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 118756651433996) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 127557845794866) (lf 3244301) (lf 3244301))) (node (node (lf 532513) (lf 819749700650844188) (lf 532513) (lf 532513)) (node (lf 47834057990151) (lf 1062954526426628132) (lf 47834057990151) (lf 47834057990151)) (node (lf 9298240007368016167084) (lf 1044938477575569428) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3178821) (lf 14496268368) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 107214866432024) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059277) (lf 8043735271623384268840) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530437) (lf 1098986074036666436) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 1098968476817162276) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 878301994572759086) (lf 3422724115) (lf 3422724115)) (node (lf 1351829) (lf 8855392014166615818286) (lf 1351829) (lf 1351829)) (node (lf 193522637176912) (lf 6936723444023752441864) (lf 193522637176912) (lf 193522637176912)) (node (lf 1153060609204256956) (lf 891820483057057840) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1286173) (lf 100067101294616) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 860278798225293332) (lf 103916399599773) (lf 103916399599773)) (node (lf 136905372803303) (lf 1062977064804384780) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391773) (lf 945859281344397372) (lf 3391773) (lf 3391773))) (node (node (lf 10773348921001831055364) (lf 6863008536317934354460) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 122610043371558) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 945837291111841812) (lf 1974385) (lf 1974385)) (node (lf 3293523) (lf 134154915053660) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 9298113862040845713436) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806791) (lf 108864469516336) (lf 61028331806791) (lf 61028331806791)) (node (lf 7718199347) (lf 7231871364596804927524) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 878307490923020316) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 954863188104085558) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311441748167) (lf 14966030416) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018073) (lf 972880884745601062) (lf 17249018073) (lf 17249018073))) (node (node (lf 10182981044251920580612) (lf 878307492936286266) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581239) (lf 9298086860234290741312) (lf 1581239) (lf 1581239)) (node (lf 1990887) (lf 972886380290555912) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 129749620490288) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 846763051944411276) (lf 1135009369000722456) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564859) (lf 127558315311124) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 1044928581970771988) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 1062957271447371844) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 1409392645) (lf 1409392645)) (node (lf 15637749927) (lf 1116987276863143976) (lf 15637749927) (lf 15637749927)) (node (lf 50033618214931) (lf 127558315556914) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316500) (lf 90166127886372) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537246853) (lf 981877088682983464) (lf 10537246853) (lf 10537246853)) (node (lf 32439284424723) (lf 1116998272247857216) (lf 32439284424723) (lf 32439284424723)) (node (lf 16644776150) (lf 134154915668084) (lf 16644776150) (lf 16644776150)) (node (lf 16846250171) (lf 127554757722154) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 1135020368882270286) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 9298140915524447191126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 666609716033650700) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 882803388868755506) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 774711505353768988) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 891817740586237988) (lf 680003) (lf 680003)) (node (lf 139104127639725) (lf 7748434233061047418900) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359035) (lf 127556637032518) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 129205167038635) (lf 9297996775047603634216) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 1004413780731969604) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 7305793448880598712356) (lf 16443547861) (lf 16443547861))) (node (node (lf 11745222791) (lf 116561320181844) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 1135026964408533082) (lf 1548467) (lf 1548467)) (node (lf 8389369947) (lf 7231790284410349322248) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672121417788) (lf 846774590507466800) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 954848888546885656) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 860278797688422412) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798631) (lf 846753701128798220) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 1062977067354521650) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 954857689472204828) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 860280998456541222) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 7748515297854340235284) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 15570010192) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061028098481635332) (lf 117658683621400) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884133) (lf 9298122875837170237480) (lf 130304812884133) (lf 130304812884133)) (node (lf 117112149942421) (lf 122608834805830) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 1098997067341004836) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 954858789453594670) (lf 10134659219) (lf 10134659219)) (node (lf 16443220133) (lf 7822284278442500816950) (lf 16443220133) (lf 16443220133)) (node (lf 193522637078560) (lf 7453250292487068925960) (lf 193522637078560) (lf 193522637078560)) (node (lf 14093889000144529899582) (lf 107758314094640) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 18143888187405) (lf 116559775957016) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 105013292957716) (lf 12953559197) (lf 12953559197)) (node (lf 1117024664621465828) (lf 972867689397911572) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359007) (lf 1062952873400860732) (lf 3359007) (lf 3359007))) (node (node (lf 15369314469) (lf 7084387479601361141788) (lf 15369314469) (lf 15369314469)) (node (lf 15772278987) (lf 1062972118746890278) (lf 15772278987) (lf 15772278987)) (node (lf 111225898279995991998988336) (lf 1062930883168305172) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3424599) (lf 134155988795484) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 9298140883638609985564) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920481182758518798) (lf 14967046192) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16443662515) (lf 8707610890496253411364) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 981874339434151964) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 1135007173199233078) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 134153237332048) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615731) (lf 1044942876830105638) (lf 8389615731) (lf 8389615731))) (node (node (lf 14295408787) (lf 1135014320964337722) (lf 14295408787) (lf 14295408787)) (node (lf 16711688375) (lf 9298113881832055013440) (lf 16711688375) (lf 16711688375)) (node (lf 1925315) (lf 1062924286098538504) (lf 1925315) (lf 1925315)) (node (lf 1056893) (lf 127557442355248) (lf 1056893) (lf 1056893))) (node (node (lf 221207) (lf 1080969471201902616) (lf 221207) (lf 221207)) (node (lf 35738221944865) (lf 1099000914557960212) (lf 35738221944865) (lf 35738221944865)) (node (lf 1941613) (lf 909808493555744788) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 1044950575424880708) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 7084333443002902364200) (lf 128104447385737) (lf 128104447385737)) (node (lf 133605092925651) (lf 1004411581171810364) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712114419) (lf 7231925407792333471780) (lf 16712114419) (lf 16712114419))) (node (node (lf 1286285) (lf 95669055676462) (lf 1286285) (lf 1286285)) (node (lf 11289920813158002606098) (lf 981897980007891022) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626072694859) (lf 129755190755420) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084845) (lf 7453367404769078444074) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429905047) (lf 1080983768276009050) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 860277697908342792) (lf 138001394393259) (lf 138001394393259)) (node (lf 15638241445) (lf 1044916486805815308) (lf 15638241445) (lf 15638241445)) (node (lf 3260675) (lf 9002893911361545863218) (lf 3260675) (lf 3260675))) (node (node (lf 1826959) (lf 7084306414808068325404) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 105014366961700) (lf 1728707) (lf 1728707)) (node (lf 132507057823917) (lf 9002812830075578630164) (lf 132507057823917) (lf 132507057823917)) (node (lf 3350935) (lf 118760812445770) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 6862972516324592599178) (lf 8855301938875533361192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158341) (lf 1004418178778546244) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 9002893903664964468772) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805682313) (lf 119859855065178) (lf 10805682313) (lf 10805682313)) (node (lf 12685041813) (lf 7822239238048180518958) (lf 12685041813) (lf 12685041813)) (node (lf 8389369941) (lf 8707529810309797806088) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 127555294609456) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 94569274605592) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656064114716) (lf 118760074739724) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15638257863) (lf 1044942875085275148) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 972885284268572732) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 1116987276057837596) (lf 417827) (lf 417827)) (node (lf 5436399685) (lf 860290894061338662) (lf 5436399685) (lf 5436399685)) (node (lf 16175194319) (lf 9002893894868871446548) (lf 16175194319) (lf 16175194319)) (node (lf 3244363) (lf 134155988795472) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138699) (lf 131954482479128) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 837765199745728558) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704738771093) (lf 1099000917913403462) (lf 134704738771093) (lf 134704738771093)) (node (lf 206716776947830) (lf 9003074047650059616292) (lf 206716776947830) (lf 206716776947830))) (node (node (lf 12013723795) (lf 1116988376039227438) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 8855364996966898057270) (lf 1499191) (lf 1499191)) (node (lf 827459) (lf 891787497708060680) (lf 827459) (lf 827459)) (node (lf 2105567) (lf 108857020432432) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 136350985551896) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 882810540257738772) (lf 139101174472861) (lf 139101174472861)) (node (lf 1117024664621465768) (lf 6567788569145960087572) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522847) (lf 127557845876796) (lf 3522847) (lf 3522847))) (node (node (lf 30239724216359) (lf 9297996768450533867548) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906463941) (lf 882810541734133802) (lf 15906463941) (lf 15906463941)) (node (lf 1153054011731837160) (lf 1044950572203655188) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3359067)))) (node (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 819749701456150568) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998050958) (lf 129757338239024) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 1044928583044513828) (lf 16846315699) (lf 16846315699))) (node (node (lf 147335430619140) (lf 1134996726765027356) (lf 147335430619140) (lf 147335430619140)) (node (lf 1071961176664227982) (lf 1080966176693944378) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571222) (lf 127558315819090) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 91265639776294) (lf 8255135803) (lf 8255135803))) (node (node (lf 14295408773) (lf 1080969474624847936) (lf 14295408773) (lf 14295408773)) (node (lf 2039977) (lf 8855401038958056620110) (lf 2039977) (lf 2039977)) (node (lf 1597603) (lf 1062968268442927112) (lf 1597603) (lf 1597603)) (node (lf 8658034753) (lf 129756868476976) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319067) (lf 1135020364117164056) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288176160) (lf 1004396186398179364) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1639371844329750628) (lf 81370034864148) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227955) (lf 1062968272469459012) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 10994520702000933650442) (lf 7084369471799921393704) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133604958691475) (lf 122610043551804) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028053) (lf 9002812838871671652388) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1171471) (lf 102266125443130) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 981901278542774356) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 129757942898796) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889492541) (lf 972888581595545642) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1261021641035644936) (lf 1117024659922944112) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7010609527555859234970) (lf 1004410478170505224) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 1044926382410612748) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 127555294855218) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 8043537106642709839900) (lf 4362346525) (lf 4362346525)) (node (lf 14295801989) (lf 122610043355172) (lf 14295801989) (lf 14295801989)) (node (lf 16980484325) (lf 846758099175309332) (lf 16980484325) (lf 16980484325)) (node (lf 3473729) (lf 127556905566282) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 13087637528) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 8043708250025619996712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 127556503724100) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 118758262308900) (lf 16712130791) (lf 16712130791))) (node (node (lf 10738581644) (lf 136352529481848) (lf 10738581644) (lf 10738581644)) (node (lf 16443138197) (lf 7822284274044454305838) (lf 16443138197) (lf 16443138197)) (node (lf 1827035) (lf 972867688592605192) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131196) (lf 118759872757808) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627467) (lf 954855485616750616) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 127556167761932) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577781959) (lf 127552744718348) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 909830484191166524) (lf 3490073) (lf 3490073))) (node (node (lf 1466531) (lf 7822203199355556839452) (lf 1466531) (lf 1466531)) (node (lf 1477224662940811272) (lf 909832139229970470) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16040911055) (lf 8707754996888236507156) (lf 16040911055) (lf 16040911055)) (node (lf 3457359) (lf 1098993765584699474) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885804043) (lf 94568940011548) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763625100) (lf 963865989312331822) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098997070630109332) (lf 127556906377290) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130793) (lf 846767993437683750) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161436819) (lf 864791194952532022) (lf 14161436819) (lf 14161436819)) (node (lf 11437512784544503578662) (lf 7822284280641524072506) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 876611) (lf 1044932979212042248) (lf 876611) (lf 876611)) (node (lf 2056415) (lf 111056043720752) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 954858784151683096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905906333) (lf 105013293219860) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315742795) (lf 765693303735009300) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 1062977068025610300) (lf 3260709) (lf 3260709))) (node (node (lf 56628540137479) (lf 8855301932278463594524) (lf 56628540137479) (lf 56628540137479)) (node (lf 15839346884) (lf 105014769713194) (lf 15839346884) (lf 15839346884)) (node (lf 140753663541480) (lf 1062968269248233492) (lf 140753663541480) (lf 140753663541480)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p30786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a4823505f89be417a812c3932049443e29a9008a043150c81047d98a6e1f6214dc3930535108e271842284af077412b425b83ba096a12cc1dd04b1130e26f84c287eb0ed41fa441d89c6107220dc4e3083510862718420861b0e441864445876e11121a3c38f068d0d061c78340867f0e3c19f421783b6085a109c1db042508660ed821884bb077412e444d876e1132223c3b7088d08460ed821087a70ecc1e944a389c2128a250c4e10941127e270849e9ff70e3c7fd42cd83be0b3212fc1dd04bd0f461d983d0879b0ecc1e643cf87660f3a225c3b70895126e270849a893b138424e50cb8bae3ff2265c4df0995131e26f84c6898b137c26244c989be13221eac3b307a9432629e90caa1770edc85d50a983ba42a228fc51f21910dde0e58376a067138481945a583b61692886c5d90bfd442e070910980be0852883c13d220b201c3aec83f0eb90a7610882170aba0a72881c0c705311dc63b8819c8f1320fc3c447f3901a1fca3d4c83f0f51440602f81b8a1fb43f431750ff8bb217e287ec7cd106943ee0e583a6a1f31d5c41a42978e1e0a5c0dc43d580ce158c1ea46a183be1a9c35082cca1ef033c0658022a1eb004c28481f2a1e7144400d8214a1e31c942754ee19b3e3b840b98d48a1d31c9426c810b21b241ac8744df39be6116c22b8dd09be737cc2318f9288930edc22450ef89b24342876c393018e4092875c50303e543a60df834b029205fa7cac45b1f293e5e231845b1f2d439e06181b8a1cb14c42ba476d8f8a1db2868c1c721a1438e3538340a1c309541a043c180820f0286fc5590ae93f8e7ce8dfd08be3f8a86ec5d50ba6148286dc807107b20fc41e50d9838213642754cc99a0633240b98cd4a12b15642b84fdf8a8642527d2ce051f4a11647ef50d78de61bec36e44498c421122492c9251139433686689d6a1ab1ca42dd86dea1a73bd46d184591e31112607f8448a1a31c94275905b073d2496492834b1229433e1da85950a414336557834b1541432e022827103e54326288801b042d0d0e1c78342a18f160403d85010486205c3cac7b70f29431607a844aa18742e485e50c189c212aa85fc2cd0046094c0af8344a17b016c10b50bb89be138422250b98ac2157438742b783ae0ada85bc6a7068542d61db8448a16700f403a50b18766155c1e850af83b61564109436b83920dac8554345871e0d12856c38f0d4e0d12855c157031942a62ca809504b9429e0e480b501bd0a7e1c9829ea14b0a6c851c5e10bba1482850c1d500f6091284fcf9d07b23ec239ec3ad0b061cf484d509d8066426284dc1d5010a091284cc52707751e2e29385810752075403d8033048a1e2c1dd47cd90021f323abc8010ead425e1d481752076211c3e787598f6e1d6284ac04b03e5424e286850f0d653ffe2b18ffea123031c06f437786ee423e39583a6a11b1c641ce508b839a0e9a80ac52520294226294858103aa01ec8238243210f40643bc50858d461c9c38750838cfe1a34387479b810a090a071c8450f35037607181a301b9420606480daa0ff41fc29685291f5541fe72a85251cad41f607f844c86030e24180507b8a6e07ca82bc38520ad41e61828ffea0ef14dc83ac26320e701140f9507189c2400c011815303711e5e4288796a0df06940da80daa0db13b40be906b900a1d9e42587668d471a8c3508520a0d3073406380e0a0cf38a4740821f19f107ce0ec81f2842b076c10a4fff83b63ffa832c5330d0e15c2831c14b097541862e782a30be1107e27180d3083d417e354843b098d417606380dca0b71f04405c80d101541661c49057838e0e8231fc63f0dc141560638191839a03620c7c18f033e0642825c5012096168a423c46301ce04423a0c8470e81414e2ec85fca0a3206c3be504f8fda21443ad504d8d86168a825c819108a2042824c6c308c218c2823c1d1006207a2822c1d103d1410e2c0859ea0831b142d0503f8f92206e41c881aa07b1b14318478ba07a1e2a39cc739106618c281ec8450f8d1f563ea88450ef140ee295803708c60eea81cc5f50be61c3a81bc45b01d2044281ac52d03d140ce3358137093d40c60e0819d09d61dbc4288802a05f04443bf875590461d52816c12b0caa40ae0a0867720531d7c4068840a04f175c2fe50258bb20a7a811c3890252195c18186770d171e9c428883a8cfb1a9426346018cfa1a2c38745a58ab208bc1848063042d16862d284f30b4117ee2fd86f50c0103c62bf85a281df03c407781b8a04314d429d8e72a03f1e6c422882e883f178c20f46e787260a72372c6e50de21b9a80ec4e3083d403e807878aa02721143ea4005800a000c809501b87fa399280cc8450f15405e00280010b02090a80ac6c50b451f9639c87e4a0270c9c30382b88f431ce43d0479d8fae20e43f147878f0e211c3ce473d87d21cf43c950118b461f54807c845103140364238786a01714dc2a1853d1f4d1f6629985351cad0a661c982988e7b1cf43ec478d8f0e211c3c64d6b9ad60b8c720500988ea401a3c2c8450f09401e1d883c0a00b1e7c3c7c8390f1d400e0988135004504ce099812f00450e9e1c683a6a00317f429885fe9fff019c10b4ffd89be0fb420f4ffb86ba072c1d3439f870a0e7a7fcc07100e6008a0f3c1d103cd3fde37c86f102ae0d0a7facf7f0bd63b8a7f9c1c70739) (ReplayFast.packedGroup 6 0x281e2158425140d48562158b30a25707040a584d1225613aa909c1290cae0c0a908c17702f234ca907d20d159e13444ec520d899e136c4e9520b826e128a4aac4cf12a9482634d90e0a40f07140a052058caa19ca901c12902562a4207ec12923f903e607e80f9037148060208074a3ff003400a8074a3fb1c748b8c1c522e147ee37382990bc20c6c18790bca3f30dc484751f7a17a41a28fac22f0ae947ce2b585faa3e3055c1a251ef8de21aac35790010a41046e08d8115004546ce12d85db236547b605b80dc964f109459351eb8bc6034c21051c7825a471a8f4c08b22eb162c12d515b838e0e622bcd17502c6456c1a245778aee140c2bc51e7819e083414f51e5886a127a8e4c5e32391478e2c9825ca3c31a6c36751df8532094c09951dd858e43da8edc7df101104560a981150311476626b81c523a9475e09b84a0a3ab13ac86386cca3a71eb437751d1889a12028e7c20922dd438638b90e0a39b43dc14f51cb876e0ed426251c981a60a7a8e3c65b0601471620f90a9223145d61f9816109911f768ba87dca387455c0c0515982921a748ac8180a38306ac26451bf8ac6019c1e9511981a644628dec74d0f9d420605b9080a3370e3c8cd51bb807a42fc01151b9a18e13aa8dbc1ab01c146d63ae87bd074146ce2ca901ca2871a948a145bb8b7617f28cfc1c10216467c86c51b188f2401a894c1c72251456e12d82570b2a456a8d7c7f910090e7e1cf8181235b1dac3e051ab8fda200c27751a9841a0b1c01151a78e5e422a838c15302aa3fe239bc0af20e104960938125056e1e8439b5189829246228d2c15302aa008a8c4c34f2311468e0948140a11f073484751a189de467e8828142a33b198c387519b8d560d0c30dc61b0e1d46660e5872f074d465e3e09195901613ba8c9c7330ef241128c8c149069606028c7c4db0e2e13b28c6c6fd0689462e0a491898d3a0cc28c3c58b04b145de2ec80c70bfe45dc07051858a7e401a8c1c71922fd460639785fea2ff0e7c367917d90461eea8bdc7b7097145e63e98808a2ef08c481251758fde12328b9d1210bdd45c627791050281046e05d811b031145be14c829f0bba09728b6c073016203728b5c39d223e05028b4c0c1082d132e35884caa2cf02c40548022a2cb0f1432d9163825a12328b0c5bd0bf5172e0718775056e19642e58810a2bf031c12386e6a2bb1d7409e515b82c613228acc6cf22af1db44265155819203828a9c25f04f1454602d8214a29f175c064902701be0fec80e50e1a1c213b28a6c5590429444e2eb80c90bfe40048898420a29706ac06d5149829613548a3c69b0975451604a8400a2870fb42645141a08e41442d1513f816e0724899513d819244ee05b80dea273058c35884c8a26f02e406f5135838213b2899c0c901bd44c606386e6a25f16fc32486dca25b05d46d0512ba0d6060288dc0c7223544a6392839f20b613b2893c0c921951f1639287c4a24b02e420451238b9a0f1420b482d8f8620b2890c82b09dd447e3af87c09057202c415511d818e091c88dc5d90dcd44662f186e6851f174414751178ab242f288ac5352227155c2ba50e18d9e431e4118804a18702dc0c450bf80ae01640dc50a5833a205284cc5d70841425e2989094a11b38942958e34a0db136c275505988ae3652826c5d9053541263d9880ea06b1b3429286ce9fe7077c85f429787260a5a42bc1d5218d0a760ed829c90ab0e4c852485383b6430a428c1c120d9213e38e84ea9097149482448498a4a4132423c39321c11cf6042873c908b0e14846483f8752426241cc037212d1e6e2c1879a90671cbc2fe4829806a40d2406c52d2089200639290588ffb00dc423463f8e4e18fa159c1d70565078e0e881e287430e141d0424183aa0902122c1d50489090e0ea824286070e24181420383a6080a102c1d3040908060e98200851f0e2c14743e9875a0fa217fc38905fd0bf61c482fc83cb07440f2423f83aa08fa15cc1d705710ad60eb82b48f8b0e147f9439d870a0e721cdc38507350e661c2839887770ea41dd4431875e10c23b7c7c50edd1f0e3e287c28f671f143d947ad8f8a1eb23b0c7c50ec10676406819c8ed720343b547b7901a1ff23afc80d0ebd00263db80088f071edc3c1474d8f6e1d323d2c7b70f491cee400873a8e9720043a547e790021f9a413c829104d1f7e41487de8fa720a43e947ef907e1fba3e8c83f0fa1208e42588488ff3212c3fc47eb90961faa3d8c84b0f61204642888108e7f214439f47f790a21fda3f6c8510fd91f6e42887da8f5f21443d747a790a21e9a0a8c82302a1205e41188328f6b208c3da47d790721f5a3ccc8390f311d1e41c87468eeb21143ba4733908a1cca3f0c8450fc11bbe42b86ee902b2154377481390a61bba408c84f0ddd140640a85008eef204c2804775902214023b9c8170a0106763ba819c8edf1ddc0ce47638ee6067239fc76f033905463b1815080131cfc004473b8e76002239bc73700111cd639a80088e671ccc00441e983a214940f4432f870e0cba198c38706610fae1d683ea88670ebc21950f1838e43c2871c38f21c50f061d883c08cfb137c33e50bd83b642f2867c1dd219d42de1c790b686d702dc1b550c5876e431283cc56320f1415e3929056a137160c84d5111839a424283ec62120f940ee1d4903aa08f)) (q (ReplayFast.packedGroup 6 0xd45e1808103ce4a3610e8c0c8103181422d80e9075e280c0e983830ef21e043bf87e10eae205c2188433206e043c31786310caa04ac34d84d5029606f43898677205a210402787b7033a1ccc04084ba98a317ac628503d88b6181481e4be9871e0e4c5f44c9183ce4a143c04c7f97ee31c61418c0c98030e3c1c9858b17d12f0e16a8c6696cf01f425a83ea96bf07945a4d0510b3d2ce60da81a501bd280e5e1928d14062d24922821b183a2ce465f852918fe07943be881b252e167a59ccb3917864a3401c803118be0ff45af4b3994062d24922821b251a2d9c6388bc303c62ce45af83fd18be0f5c6484b39a51a2ce4600807b178643ae018925a9673280c1c883931692016c10c850d251a491410d8bc3071e2ce412f826b00ee2d7c018926696934a345a4928d14062d9c9498c7098ff16042bf8c0117be31fa5e1d0eb252a2f0a94bc5eb19214a561148a0297874a345e150eba51a43ac5e1529387b63242875d0eb14064914837529185c209ea875ca03017243aa943c6c9250d4a3e1c7839324d54a365018391072608bc857528b8d0a15ba30bc0e9071e0e4493882cd0c2e328a944c0e701d22e8c9388bb8a4e701ec03e8bf717be3132935c27f04ea162c12f50eb87220e4c108800b07220e4c875821296730e3c1c8839304b22ce412b526984ca2faa931c7a90ec503ce1c7839101e60b32808d02902792fb63e58607102e18ba5f4c08b04bd2f8603d809e97bf0e3c1c98bdb8b2a025412f47f38fe620525ebc82f10952f3e2c183e8973303040ce4b6787220e4c5a7c56300ce086259cc50d002a0862501d26917b6280c5cc926b00622d3c1fe8bed0a52498c5eb901124d22f6c5018b9924d600c45a783fd17da498c0d6870107f213245ef802b167200045f48bcf16ce0fac25a8be108de431428383c0a4d749a45ed927317da0ff41fb8b4f17be01f492d8bcf24d62d9a939d26917b6280c5cc9273169e0fe45ef8bd7250f14a4822905101e12f5e5f48bcf16ce1b0c5eb5273a4c6280c5cc852917d22f3c5b390470efa206c2d1884917af1b245eb526997d22f3c5b3927308ba49a2939ca03173249b601c852f24970eec3e78bf18f0641125ebcbd705e22fc25e7d26d179e2fc42308be8979f49b4227927314062e6401a8bcf17d2117c5ed853f0782492c3c0875709b20432941c48f24f301741e94be5810a160c1f54bcf979e2f925e9c07d01452f3e1728bd705aa2f4c936810b089e280c5cc87010df20e441c686890646086c91b877f0f6a2fa422f845517b62f8429f86150ca21ad43718357064e2f3c2e28beaa4db49b45f452758c060ae2936ca031732074493a8bf1105249d45f8926d14062e642969273006a1e043bf8757102e0444425863124f22fb293ad27314062e6401a928324961e043ab92750221492e59c8a031732492c91b528394062e6401a928317b614bc943878120894a1e5018b990a5e00d4942c7cd07754a0e29f83c108e62f9293ac17724e949e635a9278a503059c35a8380a4ff1eac3af813ca4fb1e043a580a2a4f719bc191527982ce0e3c1c6817502ee2d3c5eb8273070149de30a8650a4eb0b945eb526d8c0e49b45e9527381d2039c5f08bd324e30e3c1c8926f81fe1884166526d871e0e443018605059a03fc5f0510f8092443a931c58124c62f3a935ca0317324114296926985d62fc2933c1e324b7497c04f4bd1871e0e4c92d404b8096150c8034a03940606d40d282e105d20b441738bd717e22f4c5b38bd1169e499c5ed8fdf04660362933c1730c0e039c1d484630ffa1d3c3aa80e30f960ae484e832717da2fac5e74bd1836a06945e8823301c12fae1c78393230d2f460228a0320f62faa501c701071e1be41c9838d03d607c45019075219209b45e88bcf17da2f5c17482d117e21b7c5e986c5064e293c56d82a11605280e5e882e716ce2d3c0f58701071e06940d68393071a0b8417482d117ae061c5f88bd302e6499c4db89ef13ba0c9c1518bcf13fe099486a8a0317d9499e5eb81eb071e0e4c9338265179e0c9c4da82a113b5499e5f88bd70e021be41c98bed0dbe1b144f282a11385280e3628a02a4cb01ec0515263871e0e4c2bd857f04be02545ef5261864e42862c090a0a4bf1d1c3be51b1809246c292ec535200d496e0458256a4b3183c0768430a4af14fc23983c0a36314fc8d85255a08a18bc929c8170efd49460249006a49f14fc1e0524d8c0e18ba925c22317a1492629a83c0a48f1854862524587220e4c921c05b042149061c3869d102148fe3d387b8a47b1f0c377523b8a1e0f44221461f83ba076c14d44438886128a30dc61f0c3548e634e86cea46f00d40f152358dce0a7c125820b0a4148ce05b923183920632917c1630d62131a8eac71723a948b606180c5004548ae0a4869d065d48a6334830ca44f0dcc1d352258cb604b418151fb869e2a7a8fbc0c723ee47ec834522389b60602910c12b0caa122a90fcefd07b23bc290ec2ad0c4a0bd290dcf271a46088c739515989b60d3c8ac5219900e202441e88270cee1bb42f647ad89de484c3d6880ea3ef0c3c18d91110116077406381cd23ee0e9c37886f5053e147c834803b00b642f4011850d243209740ad82c10685486605c9110a42f11a425151f78636444404580c706b20db48b7825d0a1a47da593c42b164d) (ReplayFast.packedGroup 6 0x39c50187690405020e04185ab0d7e2dda3c3c52d0c0e079c15b84fb81c61de2101c4fb0ef2079c27a84f1056e1e1c10144fb8f0a038c27d46bf80fe1afc304846118b51da61aa8c7e8d7f2d543b48081184a280c5aa86bf06aa2fdc073834903a60e3c1c9838d15b22b7c17282b118ce1e54139837906f620a463189df15d61de40df86c301c605c23cac39314f91da61aa8bf718e2280a2cec0350a5a16740f346bf86aa2fdc5018391072631c456b460985ca319a2d5c08300fe49b42d5845f0c1116ae93685ab1715182622e82e5172916ae23182e519750e7e0df839e8b3b0e3c1c687810efe1d5c40b8111250218c21aac26717a105c615c832b030246b44224151907a1da2075c0ed0c1e10ca041c07f010630d45a980390a5e03ac3c087cd02e2311441f815116e90ace5cc881482e300e429780eb0ef230045fa90191406074c60582830f360fec61c415188be3102075ca0303ce0874605408380fe02040418b5516a22d2c01c852f208a1e043ab80e701d6044422f8b5a81d705dc5ad408380fe02040a88b77006a309417a83550b3a318c29490450ef21e043bf877d2032038c3ab881b01062fdc5f485050a2a19443438c5e81071ed40738a0307060c9c2c0817105720acc12082450d7e1aec30482f905060a2c1448083102a2e740ce81bd01d51676600853917ee0c9c60680e714060e3c1c9821d050648dc51a8779063e038c93a865086ab2ddc501838f034a06b41c986b506aa318c6008bf718b6062c193817718e2276a1aac0350a5241143bc877f0efa406407187b5103605c45fb928917d105c60738a0307060c9c2c08241048a0ae41aa835705661674145828901061824306872302e20be4852415185ea05445b885ab0f2a117c616479596e2280c0d281ad072630b40c5817713be0a0c60445ab807214bc82287810f9a16ac1dd4151807214bc822877d10361de4071901924da1e540a88b6b18022fa45c8857b0a0a14542d186b5171a1a1c3284151864e0544120823f09fa0d4e00382b882a32dbc50140eb864e1ed41a981c30e320e843e087b9033a204407580830d3605423cac0390a5e41143be881b0efe1ed43c087570ef2038c80c8a03071e0e0c073845f0b560c9c15982b905f213f43018241048a0a0c1448083131a1e545c086bf173a042c1a981c3074206743e04b9d871e0e34086835113152e061ab810b131d26365c0898d0d1230524c6c98d0ca12e0629c8cb6931b1ad41ab810b02e226322d5c0390a5e41143be881b170230045f4857b0a0a14545ce8cab0d122f446008be90a2e1454282850d03ba16ac65f4b9d8b461ad432886890d0e329a5c0c45f17fd2dbe1418b6e96c700e49254b4d8b02168a583c6910add03ce3e1884280ff02045d58b4d00fe03ca4fbcb0709a227da079cba7174603cc5b182eb179614ac303929517022e746008be9178e15ec94d4bb3902e20725c0c2eb17964a54303852b174e2e0400192850d8e2f025c0c3270c0e0ae43cf80e30f1e20bc31886c5178e426c1fd8bb281e72e8c0d281ad02060bd40c580f28ee70ae43d2877281e703cc227845917722ef434484ad091e2e045db529994060e0c142828721492636501838f07060e3417c819d0f82262c4c682d78e3e0e82079c0e7174e280c1c7839305ae2e741938ba1050603cc4ed42d798022f1c29382d680ff02045d5807f17451e5635a85a280ff4a641c7838d05c60b945b18bcb01ce00dc303807f0f2a20d43ab811102ce4a741c047958a5600dc1c7838d0c621ad41c0816702221d543e583ba80ff181c295803706920ea45a68a0304e6099c5e38b9d17421604141807f10961e543e783ba8f2b039c50183830eb21e543d280530222043c12082b7029206f4094929e80ff00dc03f529f8e7e1d940c0529d9796181c29580370d6a4a16318807fa50a20d2029c1d300fe014c004529985c60b945b1846317954a5e07a8120a52b11745e052938a2a1942944c57b0b452ebe25a843297030f5c5d7479d8aae4a0a27dc20309f60ada072d2850f45020604082d101ca0b545e542d7806e0eec3e78759022203ce0bb8bc081cb02045c082d1169a49c45dc8bab05ae03cc5b180e5173a2f441338c01174e4a5c5e340e581020b445d58b81169a0b5c0798b63071e0e4416680e524e22ee422b8605252a1e745e3903d25310b5e9388bb908ae181428a8be9173a0b5c5e392890f3b0fec5e08bb3010a160c25a84330f3a0faa944d28905a62d8a16bc51517d22e742c092711772115c302929316c60b5c5d3929b8d8a18c4418881b20294a4e9388bb908ae181494988350c621b1494cc2cf174d4a5e81e9295a52620d2661c26317a1304e3c28204978718bc87c8110970302045c0852b05a22eaa5c0c08105aa0b445e54081810214bc2968bc2810302041698a031702304c6619295043a307294ac0392529330e16a8cc298274a5c337803924e2280c94c846320761f3c3e58783102e079c317821d0c0a304a94cc03924e2280c94c83bb0f9e1e0c16a81e7043a308294cc45919361a146515297a4e24a5c22c846305aa328a648c03919214a5e1c8838d064600e410d8c90970349c45c082d5172a115c5b7803914060874648461781ca185a2d5c70b0df214842b785ab0bf94a560f3878125271f3481d408185a649c45018c5516ee))) (q (q (ReplayFast.packedGroup 6 0x4f2905d20b026e11a4250487189a213aa437c86f10e214821bac375211d176e2ed8520a51b022c12e52898dea1bf436e52858e4e1a4a940c0c9226f073489b50818392420293dc7090dee17f292dc14b24b549d60e0817ea4b707040c05191837e4642929c71d2409492e4078c838f86415a603cc830912301a90ac607056d46ae38e81c5235648825d7c0e9175d40be01a902f03cd46b63f6883a96cf1c748954b5b896a2d6c5b3518b846601d28bfc1d11052421c3cd517d88aa32728a5c46917d143e601f807496e3038c0eb8775057215ec5b850c1884a29825b0c04116c14036239900ca0fb494c0f34cc5806a043a660c1d505061e6a65ec08b04b532d63448477218132a602d9200993f331c65e86c918912cc65988a1a992703b43078772990302640db81a701bd1db60bc80a28ddf1db4377462b8d8618aa4fbc32713ed31ce19386c713ed2cc62688b3098c313445664c4381da0ae261cc657102130be2c5825c9807071c39283a120b643c2223c4e109be119c223442f884a322a1e3c42f078e1cca5fac4ef0dd212325e2c4e109c62f9c1ea8c6c971f00f45b0c22d17fd2cd627084df17e9284602e90b2909314ec80347fb88a21d5462c45f78b16171a255c6c901e103ae0758c431952138432384ae821b1814622903681d7331438486ff0dee137c0758c61021a32a465a8c4308ce327c64983f907fa320466086dd0bee12d43619214821b03ac6308cc5021a32a465d8c7316c213840d381af09be138c254846708ea32d464f8b8f031205d42558c81096a28141e28a10895713842548475171e119c64f8cb509120fdc6018cc10b022122086c1b7034e036a075ccc501d6113c25540eb81d600dc01c8b8f05ce2f12075ccc50a560eec3e5881701d61814086862e8f67071438e84eb0c1b436c33b410d89c219bc61c40eb81d6331429583bb0f96205c3e380e30f9e043459a84e109be327c1db907d185e18345c790f91951183630387590a560ea43fe80e70c6218bc0de814b0c1a0ae415b84d509720d3c09487fb0ffe1ea43d9876f2426014c8c540eb998a14ac1dd87cb102e1f3c3ac84e109be03ac64f83b720fa30bc3038cb5195243e45c787fd09b618c287cc46b179542ee3038630a07b04ac0e28717220e13aa075ccc50a560eec3e387e10c0a10cc0748b8f01d60b4c61747e38afe1f8c3f287d70f960fac000883e8957118c22b84ab171d111e22390bb001e141c803446d88da2fa2806c689218132ee27084e317811ce639c87ca996f11bc5e54c7f88ce0f023b2c4df141e1344595448989be138c243c0950b2a0fd2209c0370eca40ea208c489090e104c20890a4988732a43aac4e1095112ae5e58c9e821b043465a84df095625440d381af0eaa0bac0c5475585ca04360868b8f198a32d426f84ab12a204741718bcb1886327c3638453134504366628cb509be12ac4a88167034e06bc081846103160b3c170836f185e2f140738607006a14b4086874f0eaa1d5c071877f106a0adc0f3862f05ee086c93d4c7189c2137c5e34c4189c2137c27183cd079e143400a83f4895732d437f86f7188231c425586e098e31ad416786db05c60b846178cc5171e2f14073860708c214b401a810f188b43e43184c418dfe1bdc4d4c6e305ca1b724a8c95109a2136c4d444ab89c2193432084ab195130e62578ca8985b25cc267897898170df437047658eca1f3a604c4ed105720ac2f847358e8e1cd258fc425163d30068be86cc97ff016c03a4bf581ea11325e5c4e109be2f2a5f4c61521752f2e07a8446978f0edc83e4bc180ba0f3a368c7170da12ee632a871f07422e9e3de8ba3907a19da5ceca0f1417133c5054b958d62058c1a2498b86a20d3c4c54b918e321a6c8bf460d8c1a1a7415c4b8d89ae18a442790db0ce525561b290b692a325544a84b8b88da0f025c0c0f908d242d25bac19f22952dc6192825c96df01541024b6b8d2215d23bdc5590ef52d6e27e84328c17182c307832e96a7411c5a8c07d24b51d2608887550e912d2e0748175096a499421987e10e852126424881d102e181442547e78dfa130a3d1c7e70f452bae35284c295b31b1c50749df82e640bc822498d84f209fc1b0825e91db01f404f479f89621e54396870e8f2b12c433084a887d301f42bf83e88f1f40f40b988350eae40da3bdc305042d1da635386de8b3b16740f347658eb2043a35fc4310c5e121433784ac8c13192c36f45cb8cd6482a27dc0ed057213ec82244f5806a0c9c07382450f2240643d08779057213d482245ab843a079a2ced00d0ef50d5601c852f07750aae22783ba84070ae43fe834f0c6105c61418c14810701fc0b882030105090607986728407113c93641718106113c03f8081140630945aa8b7704060be417d82410b5616746318609006a020461280e716aa0d545fb90450f021d5c088810f037a1df43cc877f102e1de407185810692280c0e9838307260e3430382b90c62212c195832d0d7a05c40c08c0d253223b43b2821d0b960aaa2cec0e7140609cc1728c670c0e4a342ce45ab8a5a1822120cc2514062ddc10180e7006a30d42d5904509e613d42948c6318022fdc1939237057207dc3cf878f048116ae61a8c2516ee039c01a85aa8407280c9468035040630d40f180e70b57113c3c08757022205dc62d4203806a) (ReplayFast.packedGroup 6 0x4c7c9908576a62b03840e484eb13aa136c98a5321945a1a444ba806d19bd4c7e0508a2d0c1a25d40368ce0a63b25941518956a63304a48b852df8a0a140c96f478d8f1a081291fd23f22054b9e1848216a47f0cd48b7502192d60a944b24e778506384270bce17155d38f6909923f0739385e1528a849ae7338c1538aa5078a2aa2671d319144904e68bc84ee8143183405282e502720c6c18e857701411d468fb8a748143151405090208273029416782e305ca18341a485c9263614d498e931f043608e411783110ea217ac2f4813912ee25ac4b382a50cae259488183070a0a06ec0df87d912920d8c94641398b920d2417282e3059e4c6c29a931d0ea217ac6b685c906920b9417182cf263614d498e87510bd633742f485eb06924c6c98e813919ca04e45578e1915151d4672a8e771ae638f46718e17006e118c073804f07ba4b9c08787510e8201ba973c13926421c8c9735321955e2a2c981c71b26054c7e306931b0aee4c76348931d1cd945ae0e1916aa63b17ac72f531b814239ca98cc3c514514c5e0368a22a62b4a24569531383863392988c957054e25aa987ca8b054e287a986c1c1060d4c2e0458298a613441c2775305a60a0a941538a1ca60b288c1518a78a5eb071c67252e78bda20b41ce47d98fb24b960d880d8a5bf41a407091fb81921792726d0f11c97416c3e24ce58e4a465c3e24cdb955e0a9c517460d85c202922a0c0f9089902960528e4a860f183427740a58dfa1bd405285330a8239241838cdb155a0e9c87d819f13aa339497291fa99b715042998e4919b633963258ad299b71bf437a86b506a2452c97389d4860f0c1c05247d98a0a140c3858b7501b24a6406385e4860f150429980a083df1a2425840a58dfa1bd436f81ef19b60c1c0528ad30d8a39d43ec823919ca0f7473340a58dfa1bd436f81ef19b60c1c2f585e9014a0c841d383150376393456a8a971c333fcc27740a58dfa1bd436f81ef19b60c1c70c86c5014215b40528ad4872f195c33b40a58bd617a4558839701493fce4038ba38cae2e8a052c4ef100e20f433b83110cae2a5a050c5eb1cc500060528001014138662f58e66860f1bd496f8ad322961b14183908b15590c1e51685090a0e1c2c37e870906a20a844ea8a8323e2055c0e480c725a606e41a18e19060e03dc1698221030e339405790bf1fe54b7e37a85eb1cca39363628e669c8f0b4c0c34cdb83de1bf437a86df1c92336c7264e4180ba42c266dc5351c82391c11c8cdb07ba390a723c6f51c8e2b4c732ca31054e422c5584e478d86391a0f7c6fd0dea1b7c0f785370dfa1bd49828e6526124bd41538ad322960d4496f53099f024c2456986c31ef94c262f58f6ca60b1bd48454e658a6e2ab455885eb1eda1b147eb4e4b9c9614cc2a08e729c97392c0f78e730472338c8108e651ca94c0e32b85ed0cee209641e88249ccb0f747324e4b9c964c0c9828e72a60f202441385eca60b15dc3488e6ca6071bf437a86df0a6e3fc49818ad322960b441a1819f02ae0e9c4ea835115594c0e29b92f50dea0a9c8458ab10d8e3fb2725cf7f0a6e392a980ca2314620d3451052ff818e4bf60e480e0a5f7271415289caa59b4b3496852f98392061a97ac6fd0dea28c497a8a2125ba4bde51892f51442067c0ab83a725a94bd61a6834f144643ec4d752f380ba0f42978c62925df0c7c56852ed8d3a474a975d0a908054ba630380e705714b9e0ab92e585aa0d0a971c5e3253d4b8637e86f522962b4c18d82d5155a0d0c1a8815713a94b4e282850325a54b7e4ea815725bb0b441a152db8222001c05152d98392036296bc0e724294b5651889af06a2288a8a5cad3153e452c1a690fb15594b4e1498215002a096a968c6fd06820d0c14992cf8122096a966c30510a5182637e86f50c114b2e1fc8d10a29727548fd8ad299270ebc649410d88b604325afc52916bd13ee30784fa9703452c5c05235a14648d28d0c1c5234147be37e91eea353077c8d452c98a4e12aa963c07b0ed918ae292862a93bf00c44ef4b8d8e262e323c7c5250f1d009e01380a4a413133c90452238382488a8ecc71723b115e6358857890a7491442952a18aa64a82438c1c110e1496e268925aa58b00c40f352c3806a079a5d7c455175d4b0601983baa57f149c0784b9987162e62891c42722454aa638e9022a41719ac9054b8b8a7e2e2a221c663088548ae1a7922aa31f07048c748478d5e211a84ec3a921391e6e0ea879a905307444145247807e4aa28f4c26b23d111c62389246a133032484c52bd83b6077476382831d414aee0cf81ab01bd4ae621288c8a56f230c15088a2a56b055c1a34b638a5e117c5b152b380f6160412152b187e2033420e51d78cd6475a957c5530aaa1c3a913c1cb244d0c0632b8300a54f10d495352ad8bf64aae1fe80dca55308dc83d52a782b2131a952c06d240d4a8e38186fd0c4643727c2c3f507fd343e28885090add341e68383dd07b63e12683cd0f07ae341a91dc017026248ea2c6c58d07e94a862c285310a414a7e2ad83d0a53b01840dc4faf839203140dc4f8788ba118c7014d119f0e34446844f879f5e3e1a94dc313063e084a7c3cf871f193ebe1ee8fae9f6b3ed41eb8fd69f5f0f647d74f8787b63e1a688cd1507ae344259dca03043e087459d529989c603240dc52958386)) (q (ReplayFast.packedGroup 6 0x477420e4183885203f2028c50b02860c7c028850b014207840a1850315a2060c11d82ab084a2ae42f19190855707d438e831b155a071c277880706221ea42b641838556109406e8ab9016e03244ea80e10306073455642ab86362ab40e382aa8adb2a4c909897485571c7418386571c3d060e0e387250a664c5440787c303060e72102c4b1086a12ba028c50b0286028406e842b00a10296251816302b6112a028cce7045e15b410d85050a061bf402885e5197a032407081bb033e07340e48e170e36029415283070cae051e1888a8a814b29e489789c480a314d429985230b920a042f180c7014a03840dd82ab0bd20144858800b009a005c0a38d191a0a00e40f387810f9a40ec41f8cd3089e04820a3c02b03ce1de43c0877d0f0a1f343cc881b05520e140a38e931f22081427c854f0b46405442286b72479051e41f844f096204847e6903b1bd101460288d0d1a0a33a401c859d028d014601581e70ef21e043c287cd00a20f647d684b1089e20fa155cd171f1e00ac0f38fcb0f0212c43e682aa99cf14142818ce7050217940f0823b0a06464699c80c926463442673c5050a061bf467385e5197a0324070819f0392271489781cd14f144be0e38ce506920d2c1a28a7699cf148c6734f898e3a050481486729ab300e40188d589d4715fc5af4e9f8e36408a746c03903cd304e60987789c9718a433c4ce78bc60a0410d81e104763454149820900563b1c94f81e70ef240643cd92cb1f712dbe1a492e08fb316042cf8819104240643c1901703cd051e2a88b6e8287051c3ec8142972b1d6c37487f98f4e0c0a3ecc1cd268d060e1a4835103062b4a377c1bf082b0d4442241438142050c1118147082a2ab41508a830bc61bba3eac7f90f751bbe55c8975084a1c9428286f50e0645c4994812302520d24549818322960aec968830c882b088c15393050bc62a942148721262217240e2917109de066c40388030fa21f6c1f2841507720f9c20345eda33e2a9a2ccd19f24da0f920a1c6490bc628b451281430692288c99493108287051c32480c7145a178c5128143085217b42cc806b0e424c448d08103031d17b62f68648828710a451180d90392255c0a183492651050e37a8609028519269828a2c8bdb178c5128a232652255a2ccc60925a90666018819917c10a5e01880010333497c0f341858296470c8f04147828e028414b821d030a0c74187897515a24aa45494185828e47e428180a1028e0a5c15180b7039a08740c289c5150e4b7c8a8842b09b63a7a0c2d1f7028f028414b82230132051c0cc8aad0542071c3928a8303060d240c2839d13aa1f043b5859923220d9454f45998dfa1bd426c86dd0c922b020ccc2a7260a060c0c289cb0e421bf437a912f154e467c98841838dfa1bd4371414781420a5c111821d028e2ab456982a1038e1c9454185e31572060c1a4839d0f82202c0c289d5084a463a0c2c5030309060e1508a830e4a071c56980990a121bf405b89d506a2136c1ce87bd0f821ea43b5919124462a7c0cb814506860d1405982ad25a60bf46738a9301ae1f620a3c223043a026429185c9054e4c1455885e30e422a9421480b71396463c0e08803100a20243ed8767104e17b42cc86ef0692060c911925b006a06640a39045082a1f541f546ef8b924c142f18aa508521c848c78809104e17b406385050dfa1bbc1a786c515322e540708e4b1d4214cc7514e4b8dfa1c2437a92cc972b067c06b834305aa3462377d18f100a1d9c04c922324b605245558a99172a4b4c746429781320a5c05b89af0dea07341d38349145a17248fc831d061e0d645188a2f143e288438a86570712052434e86ef24450a5e51693050bc6289451187230a06392c1a482e5030a26bc0df839d0f82202c214918f251228c20c2c0c70392029c0c28363052e45ba732c69b1025392e37a8a2d0c124c142f18a25085202dc0a1c9af1446399496a8e4b231d04fe0a18193027d3e0e0cb817e9d330dbc87d42978dfa1c2437a870325ce0a5a0c1c4db231e41ac0c14d0b8cde15da028cf830bd6342c74c80511f113e0e7c18e931a0a0146028855104094d361e880cf05314b8e997806725c547ee2828503212247ea9a5c15b1ff14d2638f916aa68f1414281911123f747ec06f5345863e12c29a1c3bd0a894d0602c84a2a67f12c490584aea67b195c99dc71d060d337e66f8e5f07ba394299cc0670622086299bc163068d4cbe0338214961b109458652e780c64b9a996c6fd0e121bd438185a5052d384e66f82211c254c2e065930a9c7b1c7c0e18e3ca3bf16341ff51dd80ca125c1e947d98fb206c48ef47d98e161c2438181b923ba0c321d1c3a31bd918366ea8f871c110e8e2f58e06814b072405b87d88143028405283a30c1a0c6c1a48aad063e2b4403589750e3e070c1ce87bd0eba05040948e1f86222a4a306c0a1014a4cbc2bb80a50c1a02841d1932d0a0a140c8fb8a8322a238541418e1f266b47fc12d53338e264cc632b812921494cbe18e932d945a0d2455682a11506178c55c8aad265225d2995c5a503714ca60e1842519c94c9e03a931f80b6016418643a3814a0e8c98f53258e3a4c860e284ee87470e8c96f531f814202941a48aad26424c7a991c0dd07f21072990c31f06222b445498975174f1c7c32b81c3174e0e7298fc0a10c1a) (ReplayFast.packedGroup 6 0x122e46688cf0a410b262ec856b23ee1ba424588db12ea2ab416490a28fbb00ec03a42c98bb228b403685e315721c0c212872522e2048c094812b15262b1c16484a30c2a1f72245d1f72622178c215848b054e01b40e28d19100e1f4441e83e307ca0f0c6b99303155e1c848b8812926d14c0e2f191f7154a1ba42b5867503064c0c987846326be2a9a245d1f708564c442b5848b145e4d84189935ca6c347dc988842b091628bc513936126d30c4c98742c98bba17842f1870325c60f44881830d002a0b2412e448b9446070c68c8807107a1bf437a85c925a64c4c33a85970d8a4da2096c65b025a1bf438187ef0f52122a9b4c3490c4a1b7c51853678caa07141835365838a38629b1c1c50216441c86c53618bb228b42f18a25085247dc51181c30e46031c0949171261201ac08592fd135d4d762ec85e10ae6178c37a870312ae28949ae8a1f0ea2071431a8d190d26201c25287ef22ca28a29afc5cb076e10dc85151c7886e12c2753c2231cd51ba60ee81db220519e633c8e6a8917122c8e3842d055a188a33cc21d1d4d19d633c86e90ce94d7645188a521454d6e1508a7ca687136c26789cb155602dc0ac8188a6730d3434e86290d994c3699c842505422a928f9c71d2619166621289cc8ad715ac028859912f216cc2ec91f912d647cc89152f1811e096a2b5c0510ad616cc37e86f525e214cc36e52f180a215ac2d985fa8ad74d0c2cc80510bb24d4c2b592f10bf54d4e5438a3105422ac29a1c051268647e49a953599d3a0a0c76153538b3201442eb935326af109455e535380a216d42fd856b0b322b54518806d01fa0c3c54b5339884a29ea8b5c1292549413e8279206882f04b420b5157a2ae05fa3d8c12b22d51dc63d88770a37346e491c52f78d3a204a20bc3c50cb6105a966c4af26a612c22ccc0512672166402885d925ee4d0c96652f78b3201442eb85d90a06073488592f712ae25b44bb8569084a17ec29e9350a5ef01442cc92f7268715a498a52f78bae28bc55d806d0e2e10948b88129061e2a52966ca2f155e0a8454251fd82523ed2676c21d19d93ed638b91709cef119c2514599a6861662725cfb51f5116662cc80510bae1764725912323fa0a8473b8a7aa3fb175c2ec8a251cef109473b51c383ee1a74966512392ae0a844b24e77838e1ad437e86f526464c4c4038349069a1ea49a382a114424bdc8e183429c9701442eb87130b3225ac55281c5262e448c2128aa909de03f48fe8307100e200c54581970dd61f4441e87f707c6392c1e18aa70b9610b421a8aab099e12e22ccc0510bae1664389896d084a4664187894912ce070470c4599a5e201442fd85370a0617640e6910b234e1c4c2eb85d90b321d44187842514f6408c5464751884a28922ccc713038a13bc40388030fa220f43d7839726aa46641ac830f0ea2271c544806d0b3239dc8c45355861e287a811c1f720454d4e21a85caa6a3398c10e8ea0a2174544885534fa3b2289a70ac221044638528ecc1c5171a18a437591d8a68f29e49898349069a0d4453b89c502ae0d0c15682bb232229d29a1c051267315ac98a47358e6a028a808d0110ce54c8e38e84eea62b16d42fd530ba20e13a2982c13706194c0e212871d23414bc62da8050a5c32e8c0a48762a3330dbc8cc46d1837a1c4c26d91b90da14b7e18d931ca5a310ac981506ba61645ba050d06b09d5014602880a125a20734282850323ee179406492df268e00ec1fd807500ba107296ac3d71ca54b4e2158142a5a30c6c05052cd8712196c8e99224a277072489d52cb8e2e135c27547dd83861c9421293290556065c094812b15262b1c2e591d7062610b427788030fee201c41e83490dfa1bd456884b10cf210d43708307159a2b4c37586c70971105e3ee8416a4bf04a415540a1a5962ab40508050a24704ac7c887f5a09e0502050c5bf01421fc656989d50fbf136c1a88e4c8ec310a492f448d9552065609483c50cb612343f887f50fbe1d84891819502814b2e21585c900a2165c84f85c912d610ac92fc1c5028548f698c8a8a9f2304ac7c851fb85762552428c19710a1478615d895523bb06a418651c3855a0aec50f919182520c02897ce630446345284fc1c7028540ae38e8e1e9f230f147c7c65509193a4e3dc87c49c3f07143d64d198e4213ba68bc129027934361a88a969a0b2a3421492f499cf427c68e46498c924c1455682a115052dbe4b58965054a25d23c2c42525e91d7e01c83ba863302cc09941438e424c1c27740518a16050c18f805085571c948b841278c9e4d0a050c1c9016e47ea028c1270a16050c028806b12ea0c6c5568ad10e3e070c11c80a103c20aac5498657025245ac0a083490ebe18244208ad316de19cc9788545077a2b02155c50b0622050a0a3c0c90555049e0a3850b0142050c028831f0a061c0c18c85e325e610ac39182a5024e25dc0e383070cae0c861888966824f08b411c806b024d080632b81292055049e0e187230436078429191a10ada13bc01a81230252049c40381e70fa21de43c2820107ca3a9c1dc84b1095e485c2a24319854a0e5403590211c2e10ac07e831114e9051e028850b028601ac0a38321063217a64b58a8b0b3b04a42b6c721085645c20a3c50b00a2051c18d8142828f142c0a1806b12d62abc21580fd028d0aae044808d2532)))) (q (q (q (ReplayFast.packedGroup 6 0x4b62cc877306ee189c164856b0fe2175c0968a97156227645438abd071204a4060935702d504b638e85c911a60e143ef89c7110221fc094865721ba04b415682c306024bb44e4412d90fe220486e863d0b924d7495189d1087604b473289d291a71c740e289cb119e136c99145998ee60ddc31382c90b322e3454482c923561bf49c1811d03921c740e2856b0b92387c8a583b7076623042e5834d11a61f1432a92410f7146ae45b8311256d452e0e481149c3f1c742e488c3118e4d0c54c90dd09d60afc401935d23e12e360e488d911b60452471c8e111c604522ccc77306ee189c16487f10b322a2618893528b33175c2b586fd0e062a243ef888110fe437415f863d26ba188c4e8842d0b3246aa544c71d038a1bf438188c3118e272c86e84db057e18f4275935d0c46201c554842d0fde48823f8c7f115591dce38e83770c4e0b242b585c92296174c2eb934f25be4dd412c8773152e2a1c55e84b1084a3b0c1418e1e8ee707143b9935b171a195c545834d15111dce38e877323b2195c5538a9d1d274904749537582ae0d8c9b952df8e3a071496f9375171a195c545938d8fbe271a8f8d1f115514d3e16483770dfa4e349c18311269d4d6e553834d15394d3e0e29353269e4c049c2935aa69f4d3c8ec935ba6b62a9a9c6c37705920c440e2935326ea4e1631484d721b6213a9bacaa726cf1f7c4e752f78ba61bf415d92e1a6e60d048e1c15f04b5452e0e286fd0dea2ab45698ac10fbe47645c689d50692452c32b938315250dde8fc83769a0b18e4548c6fd0dea4d1a1bbca9112ee1c742b5885f0c4e25d442e90dd0592259437a81cd074e17244bc830f12ce195c1bb831b26ea0b3c9ae895712d2470c4b8437792ee1c744b78b8d1a0a070441d837712912a4654892e123f22b52970ca91061e2a54094856b11be189c56888dd21ba0b2454286f5039a0e9c2e4871725c22b0c18d9375059e4d745178aa123862b22970c71726c646644eb4ff383620382548c6f5039a0e9c1a48627059215ac2e481c50e3a0c3c9c285d7152246648fc9375059e4bdc7f98a9713b22a1c55e8aa3071204a406092e09fe7175c38e81c5059215ac9b38ff309d64e2626d8598a6cf175c4e38a75151a2a249c584db071603040a4935d240640c297bc71d0ee64bdc96fd2df13b14bde32b83890e3a47645d192f715392a4631386f5039a0e9c1879385069247e4167938926ca1c742b5938b26ce4d7454853658e3a4d929c5c8bd117643729c4c71d26ca1dca9c2c71d038a2a4c8fc836f15a6275426d8ba32647201c2754115816e037406f92bb022a062401e922ca61306c406f51c7a38e12820b5c71d038a4c8c97a9309100605ac39f537b8c764dda467c7a91186231c54590dd0252233c1808aa9055a4d728b2caa722ca2a2a9bbc5b90dbd4dd637a835926e6067c1d353738ba61bf41a1834503be0b0c12d801f21b94d1e2dc86dca5f72b048b28a92a5bf2a5c562916582524d8a810c5b90bf5189e164862722ca40828f8c655248119f60d4867ca2cb0b2431392dea20b0c7c3244e19a70a2a9270bc5170bc9231637e836323e24df40c34627859223142f38649063e189a540d10509d5231618e86268f5b07145c64773951e476454b469995020a9455546278592386470b916526ea195c38d82c90dfa1bd40e2862726e61a6497d842b2646201c41e837d0ce61894370469985921c6c0949363240a189c9b9864d038a4dea313c1c50cae04a41c4871b05921bf42e4842b26464c243d688071006074c3d4883d2482204418093470ce61a5c34c80e7054a07ec31388c50ee54dd653a82a51515386637a81cd074e0dbc1649375063638629bad16505921c6c8fc831b26ee4dd40e284db09d6201c5d18a750546287a9c3c5850b8d4e161528a7aa707055c1b1938185760d0a9bfc64d25114dee37e86f50dba17249bd537d8b1e32f286dd0db0ce94dee2cb92d2a6f31bf437a86e09f0706f42758807100a1d743b38f8302794dde4d782a313894dd651882a3150d4dce55882a5150d4dae1888648a6d3154c2b75311854a27128b2c2c906224592902ca7d054a2a9a8b2c5e7061e192270cca85054628ba2edc5df0bb50bf6258903285930b2417e831f0bb225d40e285d915a21c742f18ab90622109470c8a929ff70b0c1a14f9193aa0d445694d058e2618a433943778dea17247fd837712d249044bc48cf907a04b4312920491931bf437a834906a21b7c4bc42fd85fa0c7c1644321814e424217ec72108560b2498881c71a32201c41e82fd06420e5c4bb42fd919e10ac98881c71a32201c41e87a90fde1ba406387210bba17842f1856b11923e4468292f5025245c4035839715760bf497e916513ae2b249b18ac326bb1bf438184370c7a188a17ec0c7055a0b0c17e935d26d53e4618882c89a0b071c68c8807107a1bf437a85c9152a341484f83490cea165c31286c526d1232646488cb0a423e441cb9371876e0ecc46985cb11794c46467896b119e2abc21582c9038a4c8c403883d06224c4296ec2e125b94dbe0218120a6db25bc26b8978a6d707d488153698dbe2a5a9b0c8c3118e14829afc3b70766126a9aed0cd251a4b62988c721072e2a2a981c1df076e18842904d738132100a467c31b0591233642e885f0a41232e46e88df0a41232646488cb0a41) (ReplayFast.packedGroup 6 0x4bb60ee81d904e94b4608e818ea44f48ac824906d8e2641b28bfc63b05e944062f58ff093fb133c4fe50e7838e13ba621c5c10a4108663858709242e440410c4b338e3a195418349eb81fe112a304c37b0c11278e1da83b107fd0f2e1e58068935b0a0c8bf49ab8afe412a4c3c36105e92606976827892f7397c9ac8ec31f6e37a48bf8fcc92a7181c62146b986f2044c0c3416d82da04b42de8b330d7205b23b1c3b50762100a35cc2390bf505b6188812d0ec602d40e4816d25ee165c59989531c224b7c83886f5025a489c2e486b9133a265c3c283490319254e89f876382da4bdc2cb812d0b921d8c18a91cf25a6265c4bd89528ec705b43b1898112a626ac4c3899d0cae1c740e08425060d26060b692f70b2e172418d86b88ec705b497b812d0ec6254c18d899712f71f7c2e289ac8ec705b497b8597025a172494086b993024b444bd416d825a07ac873831b13c62ccc99192f700d604b42e483110b8a1c744f581290cae0e240e292071f121d6c3ae87a71022201c90984eb0d722c7450d8aed26920a140b6876293c70c6c99192f713c604b28dcc4db2371278e2e289e2a64704b40f5932321cf0de405a827503921bf47238a8921cd391e0ab8e4706854c8e18d92f70b2e17248e792d2a61b07ac97dc37904fd439e38587091a264bec873530b82be4d2a984c72307394c06116830ca5f7024468952f7825a07ac952827904fe4bb61b08bdb08094b9609c83e2a5c317ac7f6493f83be03ec7fc4923927e248c15288f6a5bf144c28c85e4a59f1c7c1ce525f8766497a952c0b9025927ae5798afb0fbe27aa92fc3b51c22488e064841c93c7278c58d468b818a01a2162c2c50d15485e0318c38a3e33f248edcd1d07b63ec27f4cfc90bd63fa2599ce930259278e4f187df1665473e0e381c1038a25328e3cbc708fd46de76582831d49344e2c7825e9a0f341c6898f8b07b23eb28d5c53326d145c629a9368a2d3072405a80d8a2cb156c1e641a183424b924c0c9811355385e2818e1692f72614152897a94032c744ff834f1601278e4f18a00930326641528980a29710d40b29298a247019c94f51058e06128c45283b70bb53fce0d08ff29f0707740ec82789d2702e406e4e6584f60d0c12f4e1f8aa6157411d4a198a624da24f1c9e3054a286270bc5050bc910fe37e87030a36188c21f80229c23144470b4c398e161bf438486f5187134163858709010f022404381b880c301841e84ce98b1e096a61cd0b90431302e212891a972b067c8db4b8da42e12ba56ec42516152a8621b84ae9523042c26e87171f052a260d0930893a7136498548e382460c3246fc4d1029640c2469c06b0281233e1db922f1279028626d80a1244523162148adc914b471c25147f180ea00ec06f468b8342067c37e87030c460bac08045dd8a3a146c16282c3239e008a245c63b26f10b2631d862282d717742f08703076e4c0c85181db061904b60b5831f025905ae09682c902d6448c18e896a82d722942ea85d70ba604b4164856b118a1fc4345848b0c6e05ac03688cf05422a2c09481f722e22e5495248cf94f2497c53a416b838a288c672834902d62a4498048c99cbe087474e48c5862604b2245c48b26c1230667482231c212296164812d0fe244123b9c425078a1dcc27747f1863a04b23edc5530ae51dce8ed91688ea300641e8468ba61a1d4231cd2ad1a21105e0608425082d189e34583968b330ff4688448b8916148495b88b6891722e415088a486ef088c67543018a1e14542f2416b8ba61bf416192e0825b189c164856b0dfa17241bb812d12ea259442e885f12ee25ac2eb90dd038e25b4180816b1292122c38e838b12f2109427788030fb645a41e183c512e210dc95385cb12e6259c34d8c3882d7217442f90dd02d634144bc430192ee25bc2cc8639060225e231cc96b038e1c7426b884f100a208c99c937512d116664b7885d10be43744b5894909b205ac4bc8e4d0c7625242dc88c882d71f7c4b5412d86ee189c164856b0dfa1bd40968ad111ba237c86e816b13ae16643b9863918151dce2eb8abb155e2b549ba8aa1069a4ca22ccc16b13ae2b0c1808aaf15aa135c9ba8aa1069a39320b5caaf11ba237c86e816b15aa341446e88df21ba174c56190e915420d941619373259e438a0b5c7df155d04b609686fd0dea05ac1be85990e7f1934370459986ee04b40b5830106fa189c16488d911b6192405b923302aa054c7fc8b748917072405b85b91522102495d847903110c0605b85b90bf6102492480dc82d704b41bb86270ad616643b9873f11821c7437e86f50916147431d816b0601122e2ea85d309164e2c0949363110221fc86e473f870a1c740e2862705922a0c4ea8a9325f604a4326937906920d943e28e3d153e1ee414281490e7d1dce38e8aad1186231c4e590dd1a0a45922ccc627059215ac8d585990ee61fc4460c64d152122f683981f3007e03723f8c6fd0dea0c041a492f726f617542e9848b21ba220487488c086031c743e287c110160c042ea85d30916437486c88808ee70b249b54599955a231c86e83018c762a420b5c34926ed04b63b983770b3204b40e488e30592072408e83010ad6189c0b5871d0b9223148a588bd0fe22302462c71d117622fc3f8c657069a3a4a180c157118905ae38e81c5155a2ac446793432645)) (q (ReplayFast.packedGroup 6 0x4960948124a68301749a052e38aba4b8a8b9c5f322e5266625184ae80a301444cc400f801e005c03a5375803601d29b9c03f26e501462dc8050a6bb3bb478483d71df501460288998a23f154c29a8572a1a72a3c0fb8a7c844f089c3c487bc8307289450f8a2f12ae060c51640518b8a01420a3d3511e190046008801900e901460a3805122e604b478e4fe180ba48026fbd26d1f39341602e929e962327ec2688b108bcb42a42004051905a01421ccc56d0556295a028c6fd0dea014437042c9a1a637dc7f0416b87ae3d72028c14700a247fc8b98d050b0a0d941bd8371059e0b8c12e816b076214ec020900700ea113c23383f700320b2485186490bca3c8a0b5c14700a234140b5837106f619248b984010832269a0a0c141223e0e6220cc55b08324bca86ac05b21a905ae2c2836506f6051c02891ff04ba0b3c1b885bf02d6440a891c6fd0e06128c0d484c682d717842f192f30dfa1c2437a885325ce0c4c89184b1095e4d740b54a37946a26c41a58a369fc33f8422c8e089bef115c2318df6a1a737547cb8fa89b3705d496d4cf799ee366c86953738a7a07ca6d1d3731b4611746ca537388c2117c77a523f85420a9c5734d05817201448fc8147007601d402d882d00b23414324805d22e60ff44d34d0580a2035c682870b01aa1c240dc923f26f14dae168830c9d0b15741094af182562bc2670cce11d0925664b0895b054a2562519ca3f14660a9452045ef8bde41629b1c2bb21c54c1e390930709d94d862a985370ae54d6e16a830ca647287c4ab80fd145d4b7e09489d38382042c4e952a5a5ea288a5dcc1c317714a860968ef6905b193432084b08bdf20b42f74bcf810a2f3a70ac82b15592a7655389cf06962a72028c05101b926fe26689be99db07740ec827699c338546768ce0a4cf28e452982a514d1497e90b8322a43f14ac73a5217860a0bd2795c52d1e5546562938e72a27b14a42978fa6a1ab157410a508da11a14b42978ef49dcf3c842318d9c9d0b33f4718821f1d0933de869845b08c63baa67ac8170c1318143184051828e44f48ca80510c1204b467a46098aa61bf41bd860921aa19042ba4cf5a32a154c89e81470dfa1bd490b85750c821b7250cca191dd23b9c67a4a1994323b9c1eb8cf69433286467c5217a32a44f49bf80510a6a15a48e1c4b117193b9e1ed83dd1dcd01468ca913d028e154c2b9857700a214d43488b8ca32f33ec741821f1c594656952919480a318240285195a27a1bf437a907f008e4dfc803864b0db944f62dc8147227a45ce2a985310ae544f62e283fd025a41fa891c3230b9612ba84fcef124da38c283fcf0d19fa0f747784efd9fe62e54070929900c13bde90f8cfc9cef0c8c16793049c3f19049424cd59baa0f7466a4e119a063d6c1ee8f6c828f051c4cc4c39825a2e367848cfb07ba3bb25a5c0b9264527ae16a86de8c4318844f54b1b80f6499a0ccc52d03312c36293907e94330f6477b49a988ae49b24d3cf0d1de20f5c77e49998dfa1bd44d441ed83b207b4011493786ca0d12452c4b1113739dc25740f38e3e03cc1d0482ba38627522eec82b1a31122e6fa84571ba505560a584d124e9051e0aa8239028d0c062158b0c828f051c0aa831f0b8a04b418080c71872193400f937906ca08b48b7430182aa171418f812d028e178c2f092f30dd216fc38190a30c760c0454488a5095e3c72180c073018e1ba438586fd0e121c0c05580d71ff2177407c862282ab051c06386e90b7e17142dc80dd07fa02ac50c815505af0ecc68841558bc6428c245836522de448c6884147828e16e40e4837d016e48cc89e815502a62dd470892df1ff1051e2dc814701ba497c54492bb11360c0496f92a1063e05b478e85b925be0c7c0b68071253e1c0c03985c50636165c3858709096212bc326937909460d249a78435245a06e40dd82d7155a10ac4cc42d78b920b5c1cc8b270f821c7c4058a0710e224dc5919329134d226e0a380dd0472051c95d8a890e164a640dd85b924be16fc8a1831b0b2e0c7c0b6889b1e3924de215909e9137172425884af0c9a4de41a482cf26ba176c44d92d3123d226e97a90d10856226c26889368bcb3abc7818ed71e2e36846a5860f005e2d2a164c6fd0e060b220a3c14705c20ba49bc41478bca08e42f280d501ae16e405583fd0b7e17142c2831f02da051c0b6807124be1c2c384870325be4a7c7fc80ef01f23c742588b8d0901051e92f8b1b028e30e62588f1c828f177c326937905c6051a2f2c5b907f616fc2c28e1f06221794064841d1872286618f8a1898730c7c61c823aa0b31c8c1d042ff8cae0bfa3c3c0e70f0d17be39185ee9b3741646cd505ba32e415a4ccc5c91332473c38e917315592c6e1b291051636077c2ed4b1b86ca0b0c882499993322c6c0e2842b09271c848b942d7a39e0b5c8e784930f821c948ca42d78e3e465c16b44ef838e1c94277905b22b5470e1a58a9e9873485c61c91bea2974a5c311431981560c62882d0e3238642da61cc1db0aba30e42f280672209124e8e783a10e462b420a3c0c90e161c242418481095e051c07c849322954d6605c8402a69f12c421c84ae971b12c425781311719455e34e814922ae1b3a9a5c24706c209da824d18f209246229a1c0b904fd4ce631484d723a94c8e0f592f786f609fa079c0f30ce9) (ReplayFast.packedGroup 6 0x31f45fb823f0136318c5018701071e1be41c9821d175609b461a82e9064e319c36f86c515b513c6130823f01360264154d29104f109864f482a916aa0e4c1c78bdb189a08fc04d8c6309e230d4130879889e327a427882a9047e026c1a4827f05ce0d241c781a5035a0e4c1c6818703d628da4f4c4f105522d5411f809b18c6303450187010df206940d68393043a2eac13082e7186a2ddc0c382e902e6319c36f86c513c913c604d8c0d14061c2c37c8391071a13c415082a303ee17f457944f185522d541c9838f17b6313404d8c6309e21e665d592c500622d42278c09b18c60aa45aa823f04c230d43cc84f118491e661c7839124de0b7416d8c5518ce1e3c5bb44f189e208fc1308c3507260e3c5ed8c4d0136318c2bf83ad1406074c38086f907221e641798c670dbe181c362904b03d607ec5214799986a0e4c1c78bdb189a026c63182a916aa49cc2bf83ad181a280c0e981a5035a0e441c68b77030e00bc073817311da1d0c3a68733104207e42cf82a513d113c604d8c630a4a0ba463342a9981a280c11f82631756087404d8c6307260e3c5ed8c4d0afe31445af423f813608fc5e8838f25d508fe04d8c0d17ee31f411f8c3505c608fc61a8c6305c22eac8448082847f0e4c1c78a77071a29e438086f906920d341938a8713d6309204dcc0d071e06940d68393071a13c41a4809b17d62fdc63e8a7914ee0c9c1a58c25138a0b4c9d98080813713c4606809b04ca09c45fb8c7d047e0b44612423f96aa0d241c781a5035a0e4c19382e716ee061c0b989da813713c4606809b18fa09ac5aa8bab0062280c10e81e30f021d2c11f817918b508fe5d5803107260e3c63e8bdb17a6313204dcbab09e20e3c1c9823f17ee2f6c1358c4d16aa01f45aa8c0d140608746478a03043a00c40f1877d0f321e043a582a90696026a647c38f036a06941c98a3518be08e406c423f981a280c5d5821d069208f413a80990102020c612832705d6319c296860703ca1de480c80e306a608fa278cc0d1406323c59e8221009e30d465c8c7d17ee0b845d5802b05c613c40414c8f981a30d465c8c7d14060e4c62f8c8f248e2eac10e82391439323e1398c8f16a935061718082997309a45f54c8f81322ce263eca0305062fda3fcc557046e14dc2b98575060f1cb42fe41938e3a07dc1cb83071076064c3fc4c6fa25a34a40bb8d4098bb02e42024c1b83aa01ec3994b5d890212a2253c685094d2d1e07593f916ba2d1c62e83f918fa138c64793fb18de10341fe8cb90172306c2f58ab8a7f7138427193f4a7f32d1c62e8b5d07fa49ea821c7c91036410a83ec42b157132a61188ca896bb32045ae4b4789c6323c1eb83dd01d631bc7208b469e8b14b483e8608982703a422d878d8c0a10ca279c4f31b6e115c6d744f388c611647a244f180f6304c27984f10f1a090a609c1e718261de427c90190485304e60981e68bf31cbc2fc53f7a65e034c9e6464389b607048ea46358c8618d429050a78d72429a9fac557079905760b0815ca7b300ec9ec53f38e5a1ca432853f18c9e14829f7c1630d620d0a9f6c5df079210829eec3b50a724f720aec15d004506c620d841d0e0606c425151c18836107437e91c0a7d702dc20044cb82c6132a356c6cf0b2e100a354c6a90d5a14829f4c5d720394f9e29684530d8e18229a3c729268d4f962ab93e3819210829f0c0c9214d198e2aa86630a414f7e064901c808f011c80353dd8b1214828c5c03f23154f6e00b8120a7b3023401153d78c1e0ada9eac45124d94f4e2bf83ea8b5714bc2d553d18e4213b29e6c06727994f3e2b485670a4115ae2b59000a79b158c1e85087a10e41129e5c6791e394f2633384a0a3c70cdc8f153c18bb240949e0829aa78f14342828574a4ab14b492a532ba65640929e2c0150196085c8124b25878a2c92504c3c514114f0e30e86190e1d4f06065825ca77f156410b46138c26184438753bd845e437a9ddc72d20a50a3e060828ea7730d440aa52958a6215ba82dc723038e10ac82d4c438cbe197429045af8b5e310a910c6550ced448633084a50d251fbe09586550e3e0e843de875d0fde20f494a922108b619ca7c7c12b1f1d41868909060a76f01b42b653b58e4e1b729d9c099030d4ec637685f0a75f198425053ad8a561ff43038c44a757341c8f8925d808e497205dc1190176063a9d4c58907e94e9e2af870ea74b4abc2b75165a37e0a7c2f19164a747187c01190f700b60a7a9d0c71b0be14a4e29c92930b8d4e7e287856e9dcf3b9c77647518a261d42030c50f00c1368e241847d0c7a11326cfcda31dde3c942318d9ea73b140c28685c686ff0dfc2e286e48d73068c0d580b525f21ae408c922ca737161c2e353998c9a1b922eec71b085617729cbc0bd031d4e56320837b0dc94e4e0e3905aa7231bf437885fca71f15a42b386a2a717155c2b945718a6214342c390830ae1302639081c1181126c64d889c1054a26da9bfc34d136944b60ba81791b252bf68968d4a93f327e457e834f161d29164db8a5b069e29124dfc9bf14d6133c5334a1b869a286a9bdc29321a9296639087171639231615188c4937f13644df4a3b94760a9452c478f805e1e3a8cac52f23292c362cb8b0c926f1a9c49b53778d4a132291dc66324754b1629492c4a65f158c99744438262110a1e3c3ab078d))) (q (q (ReplayFast.packedGroup 6 0x2045fd832703c20ab4501838f035a0e441c9838d170a0bd40c581770c4a27bc4f389db046e0bec0e3872505060c7c1d0824113e90536175814d0056040c65286f9001230f40408bfb064e280c380838f07260e3465786e10d8e2b6c581898f05061c94521414d994a002461e808117f60c9c1758caf0c0e203429686c70efe205c3da863109b20d5a040c081001230f4501838f07262f6c63c814d00622d5c1358cab182a14a410e81e50efa206c2558ca4829b0e4c1c78bdb18f207a40a68caa83d30e4c1c78bdb18f2002461e8a0323d22d5c60a821d03c61e043a58ca502e301f43b6414d80120ad461e4081871e0e4c0408bfb17d62f6c5e88cab18f209b45ab4081801230f4501838f07260c9c0b88a7680130b8c004809b03d232ac04083ad03f902060408b5705c22ef40f48cab19722fec03d800901362e1401a8a0305ca32bc414852d0ef205342c181fc83d307ec0408b5705c22ef45c2803514060e3c1c990470a521de416c8bfb17b6096412b8c790af601dc1d6814d03d10b661708bbd01022d5c5018171211107ee1708bbd170a00d4004809b140607ec65c8bfb182a087414181e30ef240643cd81fd87ee31e20fdc08116ae0b845de8b85006a32ac82385290ef209e4501838f07262f6c1728c79195e0eb42bf807d02990206004809b170a0b845de82e5195e20a43bf88170102181c4258ca481030ff4655400981020b8416c8c2903fa2e140fd8099001232ac040926917f60e3c0d281ad072630f40c38173064e27244ed81eb046d0b66168808083fb0b9c04041fb801232ac0408b57219208d4653408183f62ef40408ca516c60bc45c241fb987a07ec04083b905d6020a0fdcca5177a020401c852f0e0206b482293d516c61e0464d8b850e9611c496384c917be2fea040cbbd195e02042978039101a1e043e68ca5014711749604081977a0ee45ab808301020b8c61e4081801232ac1c991e917f602046148039101a0c9c3bc901921360fec63c4081a4e2326c04089a9195d02069388c9b07720204297862505be2e1430b845905b2277c61e4009801232bc0518c2905ba49c416f8bbd19362e1422c926c8147002465780a305d22ef2051c0a317f6149c01c90450efa206c0fd8099077207840418009195e2d341788c3d0d9232920fdc0a317f62d5c0fe8bbd05b607ec61e42dba4c240643bc904683fb2d5c01980a317f6002465781fd05de30f40b982f3170907f650192650e8640640b892b2814707f405142b5a50e32920fec03300722d5c6618bbc814707ec61e8393071e2f6c63c8009195e149c0fe82b516ae028c1798bbc814701f42bf904722821de43c090130e960fac05184b3069e11c427d8c9a856b0e4c1c78bdb18f215fc5018cc3177a305410e8b5f0bd632220fec1fb187a0e4c1c78bdb18f20ee45c281fd0132330c04141fd96ae01f40b980a30e9a20849648ca483f700240f4c2e5195d00260f48c3d0012118c1718b8483d307f45de80390012115c64d92711852181c31285270b2e0ea450181d30e020e3c37c839306921b140f486df0ef21df4071881b257e31e45ef8bfb0b020c9c15a877503f62b6a0fec00908c60b9c5c240098a4e0ea41c7839303fa2fec5ed8c790afe0bb45ab8033213a01f43e387cf0f96404c3ac881707d60fa42058009170a1f842bf8a0303a60e0c0a68c2924e2326c30280e90862182425b83c70eea18bc08786551f1e1af42a587f2829b038c0e9860701ce1dd439981ff242900263c18a0303a60e0c8238bbd05b630a430387750aa2153c2a58c6b194e39045a1804f001203b40a6862f0c621c4c35b86c322f62052176ccc324da2ef20fec2ed0b02149c5018383170a2eac84e926d17422ef40fe8c2897572e142c085270772280c1c18081185240ec5d0c0e70c0e00dc1d481d30f8e1f3c3e580e30eea1d640298817242a0ae42a587fd021e18bc3188149065a06f499942eda4da2ef42938a0317420eec60a8283202e406440c82ec97431f2440d82ed8b0240541768c3c83fb160429383b90752280c0e982db24e202045c28c9b006601ec84e80e90c0a1f1c39990190eea07f49594b7789c246725aac50f0a0e15d25a9c0c722752d4621a922e8c37186c1664b378b7a17f24d0c1c903151efe38d87bd0f7e20f441393b10ced266e153905a8edf0e24094876e8fd7280c59b82211741119627584650fd620121cfc719029613541cf495f8cca0afc186486d8d563fea0e5c31b12de072c1b989a08397257c8fb897f054647dc4bf85cf12de0dd44d1886d0396253c60484292502266a59ec1cd229d2bce36a870e90db072c435c4db129d1ae674290af0bfd0dce1b691a6839725bc0e58373016a21ac43686b901bd0ad630383270569290e09f81c3236928de07693d68fdf070c3f749eb88024ea420449e98a26142c2b749b5a6be127c0dc80f524591e66293852b1fe113c6018927d208909b60188b5284c31434282856e847f1bf41a140f3854e03ca0fcc1f90e6508de501838f072226d40fb89e68137280c1c78393181a08fc1308bf718fa13c45aa8081184a317c11b8b3d0442026c1368c35064e08d451a4237846e026e11f809b04c209dc2788d40846f1e642788081184a2d54606826118fa2fdc11f838f072609b411b8c35064e28d23ccc4f1010230945aa8c0d04c2) (ReplayFast.packedGroup 6 0x31c008800f23fe0e4c8fd83eb203a1cc425889ed093d27d68e4929f053d27ce02e90f893db1c3c25e835a936737dc73549598c2a1fe629c847c8bdf0c4c7ff43eb84aa0e4c4aa87310e1e478c35593f105e90e660f4805d23924a7c1f4435ba786112a176c5fd0bfe155c87241e987d617bc94083eb0bde017403a803f23fe1f740f48399265e01ac1e1837305da4d44593871d084a10ac4ce8ae520460c3c57b42ed93e60bb41b6926a85db07341ad83a70e221bc41878e470ff24c644b082ed128d1fe652082ed136517be1f5805d00ea00fc8ff87dd07324cbc4fa858907d616f41cc83eb141a1fe438e8959038a162403583c327c226c42f792e4937f0aec18645ef8856295c2e287df1325162602e8075008212563ee840887d707a49978495104217ec2f7932f0732125441083eb025a017403a8041007a004400787dd03d20ecc06483e32266162454485ff039226fc191895f147926fe39485030a1e4fb425790cb089a368c9f989bf144e37cc7f345efa65e0e6424a83eb00ba01d401e87dd03d22f041e8855f0bdd17e624784808bdf208409685ff0e524aec73b92f90f051256096805d0fba07a41c681cd092a286c2af8a32892b0fac09681e900d60f0c2fc8a2d12ae10ac50043eb873204b402e8075007e1f740f4932f00d60f0c24a85ef13da0e340e685f907d64c742f58a018e42071497243eb87862b444ba83eb0e3a07149e58ac725ca125c21292bb25322ae24f6c5fb1041125699781e900ba01d401f8399140229c41cc932f03d2017403a803f025a1f7424a83231476208401e83c91cee16e49a992bb028e4be421289ed154929c61cc932f03d204b424a8323104200441d9927925e604dc1f1895f0b1228f698a85209477157c3359278892b017403a803f0fba0e3450d855f24f212549e54a1b839a32ec51d8a1b0a0628ca51dc1cd0a1a28ce89992f29437286c8c085c694371cac579908e93eb27d45e04a0d80ba01d401f91ff0fba07a41cc932f13ea280625793ca93eb0c8c33582df1cee0aec93541938cae064a176c1c105d927ce21590c093df0d3491c47f9947629c20f4c399265e01742bb85571c824f1c87289a924f215d43fc90010e221ca439787dd0192037c0dd81c900ea07a49a989ef05be0ab415d878313da2abc4e59227153127be9a9878313da2abc4b58a7920462a2a4f6c2a113cf1f7c4e247f189b60704870409381260fd22d7c55f0cc249e22a7c593066e097a1f7cd3f043a34f21ccc3ef07321cb44d486910bfd0e6602e8399019216bc324854f27161414298853700ea1f740f445af839a1fc22a7c399019201741f790b300ea003c02086890a9e12941e9855b203a143c1f691d08a9f0fbc344805d00ea010485984a9091e279c1cc83ef00ba1f7434780c901be069432493e1062601743ee92bb00ea00fc00891ff0c9232ec2a7805106f609fc2d7926a93cf0b242a5454f80d62564519859d13dd0e6602e932f1c8201d401f806b063a279c0a38959073204a41898a3287df153c18e83ee8a9f01741d9872d135217fc2fe85571c8249e406483e30b12153a4d4c5d71a09153e39687dd00222a2406f93cf0a9e069430e8b7687df017432489a901ae01d401f83ef2716141429881e887df01744d480750082072406b8649265e27b44f985b107de4d624f9c075007e19244f981e983d20d8413f49f380ea00fc3248fc90b8a10ac9e589ef9362264c3ef8a56935326a406f80c91c82037c06489ed9f92279e212830108562b9415090c0935302e432448a79162229c15288ac932728f453982a514b5161e2c285870e1d20864108648931f04a490345af8d4e0ecc8cd870f0abe16ba410c12d07d11fd62e185b10a4111f685185210b161b9a238c48308e211f23f9c379031d1f665068b130fbe2cb22f6c9cb0bda25aa3dac5850b1644c23c1ca230edb26bc3ef8a308ed328043b489f306a22c223b4c34b14351af68f183a50e1d196e32d812b0fea458a35bd13d232a394a31acf8d0bd63e9a317cff51ed9185e39587688bdf39cc10e8ea88af705cc000454f8cc2127a2a5d23f15be0a8c589408f8b16023a27dce53043a3a5a255c607057111c630a93dc8397072c4c943538de61c0c2ff4245864e0d4c122408f985e0964047829e8817162c13585c687d704ac8278f8e87d3031c14f43e381924fa20fcc69b029607e21e3c5b90bf90ea62c5826b25190e0e21582ed9a32201c3e882ec86af18d489042f38e4210ac83042ed88560f8a16fc66b26090b6e28785070add0b6601e8bfe856b081c14f42418252498c8c84237854a17ba0fec5a3201e426a0fdc149069e06020c2c4d5030907e60e084d127a246bc25c41e9801a00ec01f915282e308e47e4414d8a52087414185eb0fb1020614192b280130024614808105a62e12040c081187a32940048c2924e2326c38086f9034a06b4081817708aa062c0a68bbd05ba32bc370847f15b105360048c2924e2326c6528455010230f40bb80e9006a04443ab883527ce0b54657408180120b3c614400981022ef41738081177a002461e8a0303a61c041c786f9034a06b41c88393170a039c652818b02ee05345fd8bdb24d2330c63c8cab0dc62d5c1d6807d0d9200bc0b889ed13ca07e43a1414d94060e3c1c98c15064e0a0c4ed4081829a32940d28009187a)) (q (ReplayFast.packedGroup 6 0x21cc42d886310ee1a6c438838b0b9e200c40884338cae28ea208c3b7076a130c1d887170a36142428b8511038a13ac4028823082224e4465869b0d96165c9ac4411838a436c27542ef8c4a104417742dd8c4a1a5437884332396050c16e83490c1e190c42d460f8c4a1a5416e83490de21c5c0e284eb100e20f4307864386a2422c28f460f913a1536339854987660edc32a8657141910ce37e86950df61c5c1d983b5076e05140d481ab0946108c21984db10b622744428895112207141c5812b0caa0aca219c3b30df60edc0d484a30de21a5431282dd0822147c8788351100e227444a883d24a510461a4908a8567174415942ef87620ed41db82dd0d2a1a7434d86970986244c49c889910e60d6436881051eb23d8c7b987e308650b6600f86250206183c16c81030a990b6616c87170a36142428b8511119a235c0e2869b09d6201441186cb0b2e278a00fc44f003e0b6408e85490c1e37141bc82ef0821183e16c84cf11ae153605e87f28a930b642a482e9082115261a4939688230ec446b84cf122a374a00fc44f02e211dc172801e85bb190c8ea81c510b5007e38b83b3076a0edc00f8dbd1b762dcc6e08dc509b627b442d91cb098607140a281a903561bec34a86fd0946108c44a84111121007e38b862507620ecc1da83b70c1e050c6fa8dd31bca377400f83250a92216c44c81c50d3613ac401880510460b743654549876637741da8de50762374c1db8df50e2e18940e084eb100e200c402883d10460b7436586eb0d3619c449c42dd97121aec2bf852724da35c416e8db303ae324c2a4854d1021007e1d881431ba61c5c312801f0a2e2c24433888b122607140a5835110e20084402825f0ece208c6c6817d0f162c0a584c1430762374c00f8517069a008412f8d8d064e36cc16e8915a4da35c2307c71707660ed41db84cb2396130c0d486fb094624541a7885b113a183c44a49158e2e245443389110c1f195409581c5202103b630780ec96071b2c34e869b122517c639182a50be12bde21485cd260d2bce0df814b02fd2bae34d87190d9928ce0d7870e857314bc74640ed81da0c9c15c900521351d8e04c8762943733d440e493382ae0cfa0b8c933143605c448783b307ae08e47d8417182e2243a50dc90f00264dd24f9cfc907ae3ec2499c3b1121e006c009807504723e72494c1d1006201f48c949218a5e324248ec02b0a522d240f3491b8e2e0282487c3b10766341a1bbce13043a0dda486cdf31f42380422c8fdc91bf172c49948c7921a172c49a48ab884a13a4403883d003614241d8851100260ecc1db856f1436231c03a8ce7095e172c46f88b3072e22aa46fc3b3076e12bc009801b00ea0084879851f039a338487a82e101720e9c0d08a32918f0c6c28f488f8182237a3f8c5ed003e0ec405b89ea8a3f0ec41da88c707d702e4200402180422d4c8fb8929123a243c34e888f0a3e27cc49083eb12362bac05c842920921fc411e859705512bae8fb88c6923b47dc4638b53004247dc28f892913e6248444783eb12360edc1da84cb123a091c1b080b904f6070421485972411147e5a9802123ee24a444780c706920d3c48788c722be091c14c86fd06820aec28f8ad983d629c605c827493e700845a991f71252223c4f9834f121e447446349f396a600848fb888f0382446c11e892907620ed41db89f3231e4124402890f0ece132c48e920924b6165c6b949f3a3ee0fac605414393da27cc450402196a6050c2f6908f06be007c28b837504ba44c438480c722de07341c98021076214441d9816503724cb4973822d2541050e5a9888f13c60fac48d81c10b2e10942dc89210b9a050a520c05122bd0d76028913084970d741254a3d8616085a51dc30f10c928ce37984a294371c743908940941b22242e5889494031bc41d349f389a224f2249c5cd092527b626d84cf11312566123827a9073047424045ed876a0edc57543eb8bc60ecc1da80d308450e667ed8f9b08ae3f9a17ec5b913c50b660ac91ca84973fdc87d415382a6044c0c541e9849626a40f4839319760e647ff8a3b05fa0fac387872d0bda44541d282d90811162656a87df13ad0fae4d485890b260faa2f6c24b0bf60b660f4824b13520b642c443eb9352162430f83b307d516268268471a7ee1b9a16cc24b135207a41c98cbb05b216bc396870f0b0e0bf430f83b307320fae2b191ff23de097216cc1e904960b642b190ec874b01743ee42d9849632ec4d481e925e647247ff8a3b05fa44642c583eb01a6187c8ff825d026e43941c9805d00d616241a48333066a0cdc0dc82d90e1e0e9406b901d0e2201d40e4804105ca11c424784810f3d11c623885ed1fd637f46b18f471f3a20e4726458985fa07a497991190b16092c8ff825d25e6472483c89a90c3e01741d987dd257647bc1a142fd849616f40f4824b0bf60bf488a805d092915161a6933887d746fc8e48bc085fb16f49dd424b849607a472091c9222e0c4c2bb424b83d227cc1c98cbb00ba0ecc03a87dd0022031c8fb803d008245944fa93cd0ac64b8c7ff911914760c4c1f5824b05fa09fc97b82e50e62151438785210c3a40cc24084b085fb09a490b87f912b218f417e43eb80ba07a406389f51ffe0c4c83c8a3b0fba4f3488c92e30ac6459403a803d23fe27cc65d83b30b1230bc95d813723ee) (q (ReplayFast.packedGroup 6 0x136449841ff869a22fa0e7c87f069622fa0bdc17b116d06160ec81dd04ee09d42cb8099030905ee0bd85bd01723e0a0bdc5bb039e05ec1bf888282f7073c0ff88e90b76152447588f50e46077c0ec81bf02920d2c1bd82f502060e743e0876b02f507fe0ef81dd06d2438a0e7c8fb0a9223ac1b3888306a206fc2dd81df03b210543e0876b039e0bd408181ff11d2058c47984d515e507fe2a488eb06a206fc0a4817b82f6026497641cf91f60d9c44188f506c223a4430854911d606fc20a87bd107a1c8c0ef81db039e239416f831311e2488447b41cf8a9223ac0df84150f721ebc8c4922b0d3a05243dd88230f821dac3de87a906a21c8c42c81cf055e0ac4094854d0212136c0c086cf206a01ec95988570f26196439d81ff060515362a488eb037e10548ae87bc86cf23ec1b388e90d3a1524475834d0b7623d439181df03b20de42a682f5023a218447781c3108a1eec41184d70d9d16ee2a488eb0b7623ec2e88351069a220c1b388e88ba307640ee85d111060de405a82748ba316ec47d86250a9223ac30788f30bda1742307c54911d623d42dd88fb0c4a1c8c0b188e90d3a136c36685ed909a1f0c37745d189aa2baa1b3c1df03ba0d9c49945bb86f607640ee85c504ed15360ec81dd0b2e02f413e4549916e0db445b854583b2077453843b5867e067c500834082c7058c1da451f802603241c881370cd64c0494c893f0112037a28dc71d072d145e00990a68a23195c094875d0f5220f409e91910ce6040c90e45098ab208c485e44e786860cfc2c98cbc899712949d744b7a44246b47c744338e061bd434944178cbe1592208c71918020e6a207c0130d561abc9e743eb98de3b821dbcd4f1ed605d46df43b583be07743588346814326ec52987df14d5007e17091a6803702e45444013803e0c7c00d801300ea02821d9c5d1082d0286487801f0d220282133c26723c50ec61238ad887130d8c0e480b721550dd635383650c7d0bf62e692d285df195c3d642d78cae19ca0d8c6fb0dc1064602885fc82e327bc86390f082ab1a740e38544803f05c400f84b0804317149cc401f82aa0b5c47c8021036221e40e2801f0a36142428b851111963394520839502aa007c0c8892485bb01441f442d78502055400f851b0a12145c28888cb06ea147c16b82a1054a22cc4a0816d05b31ca42dd42d78362007c1ba851f056b1c949c941b182aa007c1d983b5244624b421482fd128105560aa82fd003d05561d983b7056a172c00f83b51a1e06c416b871d0bda055499284e710e613443f8885a82ab1c742f683b107660ed41db880710061d74688806b05b221cc432815510ee21a41c485cd1f863ee425b881085b317b41da83b7131e24147e18fb9096a3f3a16bc425085624aa15ac01f0c9a0ec41db84af08f5066e38e887083230ec41db864d1071055628d85090a2e14441d983b70caa195c43785cb10c9050e06382b48247136c86840bf8ba21dca050c3b105ad007e0aa814305b2007c05087df0a3e02fc49c84db0e2e07042758807107a0c3c1cb8904817f136c38b81c109d620143b383b107660ed41db84cb0902472c2618103028a06a437d817f09460d3c81e8910814302843ef851e814302fc1a484db0e2e0704275880510461a6c367859702961d8c05040bf89b61a6c38b814b05de0e5401084db0e2e070427588070eba202c4078191024602fc3b7830f11cd048e26d8717038213ac403875d101e0ecc1db838b017e40c43b781230256422c37984a3061e24020c8c39500420b748d388da817f066c05f80b911a60642177c3950042146c28485170a2223e4465838b05de0304940892c85df0704275880f07660edc818876f0256237c48442dd91720e2c2e788150caa195c9b8415582860b6426d8717038213ac40287671016007c43c82ef10e61a6c0a582dd27720554010851f0692218c8d3838b10ee173c219881485bb136c0e082dd06920d4442f851f2502469c455886885bb1c5c0e082dd01410bbe1d883b5076e132c4338481069e0524081817e85bb026426d8717038213ac402882307620ed40b986ac85b3007c1d883b705b220e442d42d9803e0ec41db82d91072227216cc1c502861c5c00f83b107660ed41db82d90eb61d743f68807264a13ac240811d0a9227b426591cb0986470444581a90df6224492084a3081e3e3c44a42d9803e0ec41d983b705b2172c41c88950256481c03584af121d0b660e283b1076e1204081811d027a04a4444414390f60b644a281c5003e0ec41db848102060474450910702850b661d983b7025604a446341438e3a07141d883b3076a0edc4389325127a233c8e584c3122e47040a281a90df61a541c3892f07fe10042518429075224d44a1812b0caa446c15988fc803f0ec41da93eb003e251443d86251142050c01088fd05ba210416c42dd8e3a07141d983b5076e202c438893d2396130c8e0814503521bec4978b99094604ac49a42d98e3a0ecc1db82d882871c740e283b3076e050c16cc67324a6195c46341439082210c40587c310e20e74467834b122d007e1d883b505b2007c01087df07d6220200fc01f05b21c5c31283b5076e0b74261814305de147c8e790f1100e2014407883d10461f0c208889d12720d445754411882a1532177c3b7076a130c22787170c4a0bbc397841110f2) (ReplayFast.packedGroup 6 0xb841b7885902ce32c45c38bbf18561184296803501ce0444817874f0436038c19182f724292166171884c90af135c2668ace90ab1b0c3638c46909b06bc919473f8dfe1bdc39f484581d61a445c3484398f612d464e483989062cd423d48239316252c1a6894c8b6b16a42da8520902b17149ca481389be014432087270d4a1b7438788118b5a16fc36546378c8a18dc290451786f2145a406c38d0e5e4f0a400d32f23ad1ffe30385250d8a1604318882f2032038c12247f9846a3f7a3fac52b08ba1b0c39c883e8f631c7c3d847f3800a0d2427788c28f7705643dd47f18a62171a032c06525391fae39091348fc70d648d347d5812a165412d47bb8392430a3dbd0b90ab203aa3d6c0d100451eae05792f88f430d1c0dc8291221119f621a867d23c91e4e997841f27991e46289850b0ae91e2e68f8f9f07ba3f2a3b9ce9d19d60f7474a476f8a2615642ab806900451d8e345802288fb156c9d34013802611f23b0c0130ff11cf600987f48e77004c8e6435780260d5a39bc01327b11aa600986a88cc7004c331415d8026057238ac01327451b4600987368d9f004c8d246cd80264e3a365c01318850c66009831883db004c0f646bb80264c2a357c01320e11ab6009893e8bb7004c2ed411580260452351c01325451a6e009922c8d2f004c91a411b8026046a34ac013214519ce00991ee8ce3004c8d4465f802646ea32cc01322cd195600990dc8ca7004c42a46438026421231fc0130d4504ce00981328c1f004c80145f180263fe2011c0130045148600985208bdb4aec04b45d18d8616822a6c1d903b6153467045bb806a16ae30392548283070c0a04583a3da153610d80108a93131c4f545458dfa17fa293c1ad14650ac60e082b08a3b070448d45198b9e17c20b1c163114d0e7e1a8839e89eb1cbc59e44bb8e364882179c1c505e510fe01c85aa882b4af40bd44118e4a439a1e3cb3b0fd5028e29580a2873b14bc90f437f8e4a29621b4c36526c50cb695b817a84cf022c133432b80260a040bd90f6865300bc6cd42f9869e455a158c71723710a3628e843e824b075c092428b80622c6a144c3631c8d0a1e2e68760850b18545c0427d8b8a2d2a120c1bd20d908662ae821883ff1c7c1cb411d823a06220e7c5270b35001600280b7000a067695d9232830b4c94288880682c705ec15082a3123d00160b180050b8a33b40b1c18503be077400290e302f6076c14288bf10fe05240e0819d04fa39fc196828b0512073c45d8163211e230a0e7c17b05120a2c1c581f70562228c39281fe833b21fc0e081df03ba001487188bf029205ec1c581d9039e0c9c19488c3063a217446e871d061e22ec32b851104820a34409416382f60e2c0ef81db0e4a456c3e087b9033a058c408428582f60014096908f11860a9446c8729078d07fe18d88c2830b001484781ff03be077400290e302f6151446192b7030907fe2a281ff03be077400290e302f60e2c0ed88c310fe073c0e38725029239ec7598eab050a0be40ce87c1073907fe0ef81dd000a438c2a288be830b073c755400586fe077c0ee81850a8a238400281ff06a20cfc0ab887e800b15144708185000a147428585190a26233418888bb063e237438c81d90386211428887bc84fb05ec0ef81db03ba3acc76782831d11053e32b81290716053c0ce93310f560a1c181418586fe0612002c37f000a06162a288c2800b15140bd827d054200141bf851d0a16146428988e1117e07fc38c839b0f821ee40c281c3119909f62a288a283ff07fc461418582f60e2c0ef81db03ba39fc7558ecf03ee0a2c144832b117649040ce81638ca6238a002c37f02f6077c0ee816306820cfc34a814502ae061449388b51276227c150800504fa134425d427d99061ffa002c185116a0da4485832502f607dc1bf89270542077c0ec81db03ba001473f418583be077419f8157028a0da4192837f02f607640ed818504fa10440fb8415111a0a842a480059c1639e473e909b0b06021427a8791203235d43d0877905d60014743454982f60a840b18897099e20043ea9146800b0014406441586fe07740c281d906a2230c13a80b91185104647f8351110d09f6456835110f906161bf817b04fa10440fb8185114509f60ef81dd067e055c1a0869506d2058c0bd81d911fe22ec48188a9110e0a840df84d504f910460ed81d91c1a077c0ee8e7b067e055c1a0869502c60c941bf8411082a06160ef81dd067e055c0b188ad115e21f438c81bf030909f61cf827d230510561bf832502c6077c0ee833f02ae076c73d814502f61054446889705421c641cd87c10f721edc3cb828f099e1cf48a3441583b6136c748441182f64adc46188d510fe13540df839f08222e44018852d210e42821bfc1df03ba151418d837f082a238438a854d06821a542a4454d86fe15144708715082a0c6c45f869d0a9305ec45181f70b9e0e2c18e88dd10ba195c8e99212882b151420a8369117510562a288bb02f60dfc2e785450716077c0ed82df11c222fc46887150d3a0c5c46e8655102620f4910437fa34e151446c436983be076c0ee8341067e1bec8ee427d8b2e026413e436782561c5c32a8f89240e1b1c54042fb843e33ca17cc2f9062222ea158c32d05f20bec852417b8dd205ea157c1df03ba4ad213bc277112e1334449427789a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe40d986f705e2191c382869306261424217803903661bdc17886470e0a1a4c2ac831f0316076c37f83bd0ae6069c17182d3196e1b7431185b4834f0bc432381a703c106be2ac857283170bc40c582e303660b9424183bd007206bc0f3d3bd01d506be0c581a7863e0bc417181b305ca120c1df846d0071062e17881a7035e1cfc0f38489020605dc0c583cc891306cc5c382f1023e06cc01c80eb045e11b63848c8a83cf06cc61f41e183ce07840d982f109c2137c8e382f483cf079c37143cd89c2138c5048a1283cf079c244803908da0f3417883bf045206cc0fa8bc50e130f6c5ff8b448dc706cc64546dd90aa327a244c1b3177d11b60f381b305e20ee424182e7177d079e01c870d0dfe1bdc0f343cd83660bc45d682e70905079e3db80eb0a661a1c8fa41b38e1203aa01cc4e10072079c0d98bbf079a03ac3848be718b214bc178844f0dba3242217c42f18a60f645a043cd807203ac0e882f108e611e423693fb17ce2e1c64e8c6d00aa00d41d780e9079a31ec24483f917fa2d6403d81750e690f369fd8c6d096a1b74371823907991b8e27084df09c6297c1e28a6c8dbb087460b41e78d1212ba0dbc58b0db609a42e34039836603ac01c81e70a620bc40db81a70e1220e428780e1047215d433782f11072180c2278cb118b221645df444780624952217c3d707b62cfa1e6cb4507b6322a0f3c447007303ac27084e30072079c9fa8c7683cf00e40f380eb05e20f3421793fb16f611d4636447ba7a6001c3c6442f89c2138c9fa8c4a879b00e407584e109c60f3436193f518e90f361e6852d05e2113c3af87cb102e0ee401c80eb085e1b74384847a8dbb13842718c7127ea309a217c52d217500e61e681e701d610bc36e86e30e120eac17888390c061ce42a88bef17ba00e43fa47398a5a0744178844f0e721d7c6328631105e1dd42bf8581189e12245fc47398a5a1ce2371c1b301d6079c1e6842f07560744178844f17e6331c6348551161a1d7c3e387091072180c371470989c2211236ec0eb03ce138438486dd172d1c2607581e709c21b0c5c986dd908a06cc0f383cd085e0eac0e882f1089e20e430186dd161a1b0c5f98c690aa21d7c3e386e38eea15fc2c08c068dbb331c36382e3188d10be178842f172611d4656442f85e20eac0e886f70dfe1b7427084df09c614a4217847508ce2e5c5b48b830d86154430286e3164a2cba371cb83096a2df424486e316d910be37b86ff0dba32c41d584df09c61b0c5f38b870aa232dc64e8605085e2c94421848917fa1b8e2c0904a885f1384271842f16410f360f381b305e2113c5e68b9b17922d94292875503a620dc3718bb5079a0eb43ba882f0c5619bc27084af177d1b8e5e68bc90d861d5429286e318822ec2371c83703a61b8a0f3c1b303ce2f345cd8bc90a4a074c36188370e1221345da8c4117621b8e1d586e2909b2f3438481d317920f3442647098c0a181c3848bba879b138427185470aa20f345d8484d875a20dc5e685250eea2f5a41bc57f0b022ed42448b9e83cf079c294852d198d079e07581e7106e0bc4227926d18d2119c658483782060bc4270883683cf040c07582f109c2079c2168837908a11fa0f3c03503ce2f8c5f78c7117aa181c41b884a83cf040c07582f109c2079c24188458d2212ba0f3c0eb05e2113c0f3821b043a307c36188450c6619bc93d8576908b00d441bcbf1106d079e178803503ce1dfc3be8817103621143618ca108ce32b2422c2f1089e18c427e86070b46138426f8c31178e32823fdc1e50efe1df440b881b0ecb18c427e90148eab180c3028b3517751c266388ba4836706cc11981b7034e03820d9c1b301d5111e0db81a70e1106ce17881b7034e0b9c17482e105a21cfc0d9866f0d22120c9fd84470e130ff406f4447835e069c0c5844719621c245ec8c23186e30ec62381d30c0e0eac2a885250d8626aa384c6c718f60eb45f38c2b195a31b40e986070a4a15fc371c5512095111e178844f07ce122437187090a4a1b0c319883110362d345fe41b38e0a06cc168830d088e0c8a384c6ff035e0d0c26f8c47186231cc60246e38dfe06bc1a184df1866312464f89f7180d111e37b81a705c20e9a178c0eb05e21b8c10d84470eca19042bb46e38eca1bdc2dc87090bf9129e00593da85e3129c3aa844705e21d9442286ff0dee06bc16a82e512aa0c6c3718c3f0b8a2a72253c2f1108a137c4dd84d114cd0bc622384e105e211543fd80eb094e14fc9288b868ff71fec178c6ff0eca1bdc42686e3088e2fa442d8c5708be0bc45c1485b888e2fa429f885b24a22e0a42dc44717d240348be484d888e2fa40db81a70a72213442d8c5707fa0f0406d485b888e2fa4426845f170632d464e484d888e1fec1fe8c81036e069c5ac925701b5111e37b86ff0eca111c36e4765908a216c426876490b7133426f84d389b2135c50b4447908a216c223842510ba134c26f84e309b2281242ec4df09c61334502444790ba321c5e58c9908c2111a42ec4531931216e422884d0eca17144e78845109a1d942e284df09a22afa426c84509be136c5054447888e2e1a422c84505ca213242cc52b21fa1d7a422c7551089111e5cb845308ba2e0c2238b78908b213417082cf10b62164422866f02ce32c45df8c2b08c214b401a80e70c0e2f0a42dc84d059e) (ReplayFast.packedGroup 6 0x14344c647d381ce1f4a434c4a509461bcc37d87030e0e17f438748658a5a4b0a351c1750a520a5a082c2390209166e05585f0896b2ecc2cd447b8d863d1223cc5eb1d450ebe01888ec85b30eac1d78ef8820b3904900805b2492113c16c810507fa0fe4351886508f211bc25a8efb1d06154423d481584b60c1c9e344b5a4020064924805700b6218c29a881508f20c74324872d096a17f240ac5750aee04b42aa88331029219635182d9248e480472080590c16016c6b78d9d1bb635f410e8ce28d47480472080590c162112082c2d92402390402c860b00ae016c431853501be07344328691020913960288380896b11bc16986a283cf174c0f34307a2ea096c674850d060e15ca082d20100ae016c43184b51c82016430582d901be06ec0e6924700d604143f4842509ca25b453d8aa50542290a432d24700b600542ba93c7095e155412d875b102b0b4c98f8322820b255c512810514511d6e6b78d9d1afa34cc6c5821d05150b6690084b500ae016c4318015017244dc95d82d90eb621842de85350eee20542ba93c70aa617f4378878c902b16f439685fd0dfa174c3c647d7a0be0fd23c6c84f05c239923bbc5bd0eee2634396878c8eb702e490080572492390402c860b00b6218c00a844f0eb611d423c846f1a8e3c84789860505ce1ddc716866f088d1d6e4228d9c8c17492429a84cb0eb615d4233855509450b669008057226e00649248115096a0b64305478d8ba617f23bbd3c70aee16f44c644b5a402015c02d886300b2006400a92491c8212d46cc8d7b0eee35b410e878d1bb2338c50e84cb05064f1c12d8d888f1b113c05c8d2f0f1a00c433786471be237a492a84670c0a379a3bbd249022a113c7ef91370f1a19bc3238df1017234bc6cc8deb05b21f5c3bb8def04ca09bc6c48dbf05061b1c0bc89e48eef1b0c29289930eee0a9c1518ae08faf179c2de87d71bdd1e362bb85e70b7a37bc4328de885b3014416c88150aed12d61739201249211d4237847900b6113c72f8fcd1f8e3f0443384b50d6a0f1225ac52d1e8a18240018031105e356c3f083f90f1a12d47db486791923c22432c44f08e6119c6f88deb0ba2379a431d025223e0a7a3e9cbe118361d0a1e2c8631c82480402c875b00b601ac1dc8f09119221947208fad2402016c78488c900d60ee41f283c50fa629944dc8809231d21964de8a6f07ca45e48c74863a402492400c811490c30c0415082a7084a2b9242fc35110bb10942158b288e9300bc3a48000823b04741c041ad835a005c00c801506ea204c0b24591806216aa113d1cf0c16109453d8aa5044e2a32293c59107e913c60d6920100b2015c72092490eb611fc27884c18982149a0fec58103f9089e0fb8719044e0e8242dcacb157a2a1c1d98a968fcb1aa426445d18a4a1b0c50d85d08faf14943bbc6c30ba22ecc319440f871e103c2a0418b81d205d4017818b0e9e044223dcf1f1e263c047418f1b1e42074c23d44898c0a149436187770eea206c417859b091218aa23dc5250afe0eb425a86050eee14043eb87e508f50fce34d8023089a02ac0ae83f3012d21561f984c49087210c76f484f859e0b4413f48439d6a3da47228e8f029a3de23f6ce831e4238b477d8d471e0214b41d58055125106667f38e691d9635840cc87e99d4a39a410e8f1a8f4b14d49f185d70fb51d6e9e493af1085182e2128a5114ca1f7c4dc44b9934e341483f43879dfa28620e0d02702970fec1f1413b88561042092d24b26490426215842527c62982082c42502560f1409d875b0eba1fb44038bf480a71a7c0e0884f10061fdc83183ad029612e440287670f5e201c3d483870e3a496c93a8331065e182c03e8109020a049492c90310fd2014c3d29213146d214e867858b0805057e129815f231a1b9a426c53b0025210e29a8574907314c49c548379e52088c692406380c6017c0dc412fa45204bc2264471a5c611c4997448b891620dc6fc845d1b9d20de22884531bad122e2458e04901b1a9c1af86e08f4318f43b0470d8e3a0e5c814898e866b1764397838d039a031c19a870d0bfd0cd688d91a70bb21cbc1c6833501221af4617825d21fe19fc9e34309871a0c2c18486bd012206e23cfc5bd22491dee381855f27be0f423aad39f0ca11cfe29481e4807300e43d0473980722032032c03900c911f601c847c8b0f00e42c3435b80720d6a35ec0390d79180601c86008e6b00e44da461b8072186a387c03927491c3601c932a810f00e4043470980724f0a309c0390c2515c601c85708e0b00e47d746ff80724aba37bc0390f3d03e601c80f88cbf00e432f46e3807242fa36ec03910a5193e01c90828c8700e432145a9807240e2077c03901dd150601c870e837300e40dc411583920452278c03927861502271c03900ca0f42075c5eb01d5027e0038003013d138601c81db0da61b5c2d690b90a41137e2878619061a4c048a844898bce342a236d1bd207510be02d823122990f560b984f0879b43ac82343bf8a1e141c2b942f190da14820f3c5a90bf9078634893bc807300e45a341b78a7206da0d9c22f0ef5069e5e085648317404c3f08b5a81d7088c48e4039807207d40d98bc500720bc40c580eb077a079a075c2f1007203ac0d984e109c60f542418839171e141c9de8ce681d71c3437f86f70f6e03ac32791f48317)) (q (ReplayFast.packedGroup 6 0x27cc7ce48e9806e349a333c6670ac91ec64ae8a5114c61ec452e4787806a1e1a207c6cb081d04ce099832291bb2ffc46e48e78a06143c32848e59faa3ecc1ed8d2291c733c41ee8eb891c3073488548ab87020b3c45548df8dc61f7246ed1ff0266225a2c9c8dd003109662c9825891bb44543d244bfa78e4cd2032c065097e06e244cc947136e4ca44dc4137826e19ac4df444d889a35a231fc2c10be116ce19d861a855f169c2d9863f1131047695d85b9068e072408a82af02391e8e3d18eea8a5314a479548db9c4238ac3d18e3491af035c46841918e52064235ec12924fe484a00ac7d5080100361c986bd001a005400e93bf0e75235612e93c10ab24f12321c4670095104e23184128acf159c20786430701234e29b90728cef1c6c33b48d181aa03bc2f848cf972a3fcc07088bb01661a6a466c531252a4e7436c86d50e1d046e061811a91970b3c171810091932cc426d84cf1429231e2ab93c8917f045c01147a392a61e8c92c484ba03e212a45dd34f020122e636586928c6f161c31b48b7839244cc37986f1151212c425780df254e030c9d481150ea222ca45ac4db13f922ce258889b080122be4c2899512fa0ecc4c841898d5e0622368c0a70da122b6937848091571ac499b48899cc64b5472c45ad8b7e16b43324883815602dc011838102b6222239cc72f071a0d6417184b1095e120421a873911050fc61f8901c868f0d1c1c048a985c208ea1a3c2cf068d151637885448f771eec35948a780c60842450c1c90311227e5a78d10913b04b43988540913319942a0475f802a1d7a44bc2cf0619225628790b4912701248044217850205ec1c980c7039243b40dc8063042e04cc0578a8891231edc10b488d88be122a445c48b08c63e92444c2c1068d1d7e005875e910f2ddc3338520910b2a8437b488389221acc2a0488188fa0f42334c36507520372332c6690cca148243fc08f05351e362d6878c90fb1b5436c854090f71a04347854090f301449c34877834a06d407040978be21a6c04b4845908a353a439c5f9095d05ae7ad816b1ed921c6622811090df001435d83448e030ff41fd93df0e01218e160810090c34d3c4cc485b9a063d741ed8f6c908b3dac7af8dbf03163d9a411d01d0e0120565ba92f88fdb1a9c3bb42578116139c12b47d38a7a17da2b0c56114791e3630585c68eef19043b0c7270dbd1d7e00b87148aeb14d42ba4701a79a3442360c05d279a27d2354c3930a721d842c685c68cab0fe480e461d85961482305c6cb0c85163636b86128aeb155c583452f845a454225fc497079d12260e680de885f052c9e641d5917a14dc98a4089825a06ac0cf80df0112175c5ca85fb00320ffc2c68e41097e1764217924726fa17542f384890d220752293c6c30d923b92244cf131d5a38b478d8f1f1dda114429790430ebd07568918575025a14cc16c84af1e263ab478d8efb1e3e3bb47418f2108a207542c085510911137e3548526871f0e3c1b283370e621bfa226ce271c5e38ac0c58d38844f4e742b740ad815a101404a827883c71bcc38185fc833300bc3ab874b25b5041693e81e280af119c257804d9512128a00ccca9020a040c9248e410a6a08e4900804d002a005c02b805910c6182c0cc80b9226e079c00c822707ee45cc2de85b1108a11fc2bb857309e2143c226913904be0c4c1668d5b1f6e3b0c79e802f075a1f4a113c2392402015c0cc80b91952218c00a8535044e137a2d4c2e10eed137e29a8ca90472480402c8057033244dc0f380b925764924720860b10c60054082810304fe09ec26f840489e3218408444df8172121c2ca88450b5211fa00cc535195208e4900805900ae066489b81e701724aec720860b10c60054082810324920064278884508fe137c13f827b090e16542d4c4bd0f19137e11c9201003214d46548057033202e4431801509bd13c600c8c5d0331137e11c822785c21ddc4378572803314d465482392402016402b8199226e079c9248019022a02e4720860b002e0414081844f07ee16f4422847f0aee15cc287844d22720c4c166822705c20fac5038ed31a8a10ee0738748844f0fdc72082392402016430580170a6a32a402b8199226e079c4229249020a040c23f85bd0ae6143c22691390aee0c4c166866f089e089a1e2c6c90d8e3f62113cf211c5a16ec76a41999c8208e490080590c16211429a8ca90472480402c8057044e037c0e681e7034a06ec924801910c600549238e410c16005c082806b0331079e3438575064615549ad4199822a14d440a810308fe079c2ba8577064615544388199061a0aec1fb85b9059e0f149a9843b1d1e3dec7b08e45135a3ad221dd0cd0d82208a1e2cd470fda3c847168edf000e14b41ea41e78cfe1a341e2857303ce148421d861d07ea16a420243c58a1e159c37f844d097a1a949cd8404844f08e49008e4100b2182c00b81050206492429a83f901ae211411385770ae6447c343867f0d1a143c23f84f1089a1b8c38084c8844f492411c8e4124020164305884507fa006408a85351952015c4318015102a491c082810300d621c42b3872d0d0e17f40f3847f0caa4a2498184df078a0c74944812d044e216a438c5750aa615542fe88330e221ca419191cf061a0aec1678843219a208c5438abd017e2b2a411c823205a27443ef8aa890df) (ReplayFast.packedGroup 6 0x4f1c3c8833505da4e440f1911b21da08349468023058e19c41a482e3119622ec68393cd237e449c21c836283c7015c05d81f703ce086c0ea8ff301ba0bb419a93c70156078c99790991a0e4b347c241e383ee086c0f380dd00ae02ec05581d51fe60bb40f183350f2202cc18c830d095e12c416a82d3057a008c2fc868a85db086c3c893c716aa0e4429885f521ca437c33282ed0dfe0c644df92cd0d650d9e68d8e6904463c6a1b1c80104b90d5e3eb8520866b086c7ef8535222a437c47c8318815f029c057802286330ddc8cb41e783ee079c02d821b0176164c24a81f703ce156410d80bb21c90a3e722926d1ead079e87681f7248e01ac05d80570722086c8ff800f002212fc0f381e310660cd401d80d70fba02dc18c88dd00ba1b8c4df8165259a475c1478842866b02ec0f3821b03ee0cce2c98408856f388c9368eda83cf086c0fb80bb00ae17d4176830f0bea015c1c8821b0176439437f911300224f1c2988665001e47fc9238593056e00ec06b87dd016e0c6446e86e3263e26fc0f3816505a64b3424191d710ce1fa4224938915890ade02b821b002202ec9e3866521da12fc5aa92470b2601ac54492bb112e0c344df81e705a61acc4d092cd017643b402b91d70eb6120c147825d1c8a2d8c7ab428fa39e0a3a0fbc1f70bf603741fe8d11043607dc15b80dd0bf60fec3c942b783ee086c0ea8ce083ef086c1a981f7056e00ec3ee8bff00ba159215bc21b00ae02ec1a981f723fe143454482b717fe158c020909911d622cc96683f4856f4aec10d80bb0bf615141a981f723fe4dcc2b293cb1fc212bc47a848f0a910a3e86682b7051e23fa15bc96b15620d9c554425d9c9a19ea0fbc21b0bf6151402b91ff03ee085c8a88bff22361ed401d825d25764e0210bc21b017615342fd937300ae4f2c25782df057e16d20fbc21b23fe02ec8c0854d06a615142fd805707222374020803d00762a2495d889722a2446c3da821704ba0ccc17285b50c4622140fb92f311d507de84c9127090607a42698f1a838f23f44b540bb8626015e02b821b038e0adc05d81f7234e0cd41708371215e0d5c1bb84b1095e469c39782e50f224f1c096856b05da3fcc331889b0e710d5e0e3821b017607dc8d3837105ca015c9e382b7025a164c39c821b038e02ec0fb8335039a469c02b811900d60d5c85782e110cd0d5e2128362856f071c1ab821b23ee07348d384f500ae1e4485782cf05c60b9417082b7081e233c06e440f838e015c10d8357234e0b8427a82e505c60b3c8fb90af056e12c4227806b0b260d8c21283a59c5249b47744363957625b43868a8c856f086c7418e2d1e42367476a821f0a5a20a430380e719f61de43c0877f0b2639040718757102e3b9c7768efb056e331492683d701f90d5e10d81c70645015e0e380bb00ae04b48c081f7843625ac5458aaf11de1c3202bc21b038e07dc8d3833505c20d5c67080572795064e0c9897723fa2b520d0ca870e2e068202bc5fb06a646044d489a707fa14ec02b83c086af1cbc35c41f784360c8a0e3c31d04360d5c2b488bd038e43b405d8a79151607dc47783630d22086c4338ceb03d2109448143638d223a0a1abc72d0436071c05d831d0bfe175c09690ed14f22a2c55281f7084a3a02183c67f0d2201440048540817702ec0c8c5b9032102ee10d839501760c8a147c2a1072a086c18340bb843602ec0e3c72d03b61ae488d85d927761ed48869001081e235205dc21b072a02ec87681c70ad222f414782a1060f279c9a9428f8d0e1a442b4821b1e423a0c716821f19f647fc0088307051e23f43928c0314861b1c0bb89d8851f1a4467d80090d0e19fc2b483950e5a3b7c2b382e31156175c3b680190905071e10d839521da02ec39685fb0a8a17fc2e985d5025a175c25c83fd0a764ab495d801107824cd41a3835711f63b8a0d0ca7512ca01b498c40bb81760d240e4821b227602dc0d580c5034203720c3c69103920014004913b016e06ac06180dd030e054e007865e823344cc84c83a522a902ee08c80050392054c89d80bb0d3504661b181c71c9a160c480936d16a644ec05b81ab01ba0a3c450806b02310a3e1ca821b05424d4c5428a7d02aa29da0e3c1c70e5a072497a914f257204520e3c1c705421f1472687bd0eba4db48b58b5314e9071e39681c9038e1f143e087b910161e5c3c28b53229e0a3c9658abc8b07160c08a4909869e2a62482c9d706a22b5247dc8fd00da23ea481d099154904660818a428227044c08c802292031c7c38c8ad491ff23f447dd0570f7a1d746018725148623ec90348fd92f20d444a448fb825605dc4e8428f94fa2acc869828e87371c7c1cd48f9895e19ac45247ef944628bc4ab8a290fde289a47bc03d001e048242bca030f6d1db642b88f712a201b43b648f7980623be98b896a90af300c616885711de2a3a400d20d10ae2b12367c80105bd19ee557896b1562476455346718686094c338418d800a06340c7803d0d9d05760ae84c489a7133458888f71739133626684d2831711540c5444985ea112448646378cf618da0d0d0b3030d046e5878af516320ecc57040db816e072483781a116ea036c382811a91ef13443ef8b2a91eb0f2484c48f3816e2dd445048f195c22774548897c91df04a40a047bb8f760e02309c6130ca123b6956907e91d7))) (q (q (ReplayFast.packedGroup 6 0x30c2f640138dd2004a11bc1c3046d0c56006887885af1c7c16b430d8c3e1cea184c46327590c1e374869685f71ba4329418d8d56063200cc7a50031058613287d282bf058442a40cb8196057a177c72b10190bb638e90d8858f07d442b414f8d3e053a159c71b243108de2e7823685630a9c46242af8b0a15c2155d2170522083c3d04289920a2aba111c2cb0685061e0ad818684333c7c76a8f210ffe3ab210bc51510a5085677a8ed11c4a16ec6ca416592423e2a029c7dd001e0594371400d801a0c4c02942059d4e3472031c9870d6500e6011869b0bd90036006916100c600e42c9879f001907de06e827923fe097a0f6c455111a3e620a9c1c92576037497c91ff02a5061e0028187068903ee07d81b883cf47fc0078075095e1b8c9a0820502c907060f681e6836707040d941ed85420d441a58ada83cf0a844ed834d13c9070652283510696293a0ddc889028e087427d83d71d3506ce4e1937f136d0646160833e831b0b0c1a0418997b6100a0c3c24f0c3a0d0a0b8c8ad05e90556307849e80a7014c01cc0390472018a0a5c09104bd04e67d2888b1f2a122a029c00d00a60dcc19140698c1e123c034413781f20d6a08dc2231ce104664ad87df128d03f64cf89a513060ecc4c4408984d2099417a4053801a014c74940639d260032029d1ff0072142487680530dfa174c2f9806280cb046c45787171f6a4c645784063801a02e42d492bb109e3992029c72d166e003201cd1610019007e4438540801b007c029872f039a00e4006822d045e0c548bb8b950432460201cc1f51406016c5ca8062803f014c00f822f0bf608b406e842f0c71007e02981db003e00e4518902100ca156402880888073007c511895700a607d450181db0fbe26bc0e48119144a4ca4212834d056a2884096815700c603f42ac85a5036619cc01c40fd8a8a17fc9c1872d064500360e691a70e5e014c0ed80fd0ac2446c2ec80c7221a0c2400640fd83ea280c885914d0a8a1eda044c3910e520abc2fe40538322014a032c01f11461ca419186cd060d014e0298313061e0c4400f89571446070c5188a2f0e2643b450e8783039204645129329017e0d3451481371441014e876805300ca08d411c80dd172a47b418f831b239e047407e81e3011103f605580990192070489391b30e221bc41a3834502722ac44e58aab15320d3c895408981122a2c99e8aae8113240497a84110b120d2440781850f86271c3778a9680cb007c50e89571462052c18e8a230fbe26bc0e48119144a4ca41a4818680a740840328053003e0c3c044405380a647b2032d02100c9021e1c581290292240432b869d0565019602990ed003e03745ca85fb0a8a02648f4859700ca06ec0e681c9068e0d14043831f07f60f8c264811d02aa0e1448080fd150e2a5c4ec8abd159e04a444741559562272c54c80c5869e0ac2043ca31144626bc510871922b101962fd90ed00a603748f488770a8a3fcc5ca80e1010e0314032823b11520c7c16882e9063607b4173834502020ff405b934f1eee3f8c2418a9c81fb48343ef8171139101962fd801f143a052c39685ff0baa04b443b80dd07fa0e1a029d0ed00ca06ec0cf81cd039217ec02985b9003e0226188878280a717ec2dc854501fa0c7c035811d0112078c1f19099224e1f541e1834710de04e45458ab1155e272c54c8aab116a196c177834f00a504e62c481390fbe2a5c551834b174d04e64e389d913920d345d3411d92d625e43ef894881fb007c3c140658bf616e403283130622007c518801f145e15141878a23003e228c3ef89af016e04541448a2702aa2882044c08902522a2c9c68a9681130aac54580fd155d01962fd811d07fa02240fb85fb023a43b410a85b90156035489d81e701120fec1fe91e90a8a08cc8c085ff0df2078c09c86f7095e113c032818d1111019605580d500e601c43a88065091e220c3568189031b49b47c641899c72397472d8e1d01da390a09cc8eb1f163f1c72f875116c623446f4411d842a0d4c5449315023a04b44d48f1d095e128c63f89a6823b17ec87681e700e6085406f91330b72030c8ba8a8906a61514038806b230217fc38881890772212408e818d239e078c7e488a5078604e41ef4189a1da079c2a282150bf6037c061917500e644cc2dc91810bfe4aec544835303120d1c002869b042e4d3c2a442bd884a25b210bc8eb1782127c22089ea831317ec039913325762a2459c8353116e23ac3a88bc10e6a062210ad0ed063e079e00f8a1d02961cb42fd81e70bfe04641fe81f7825a12e20a5c01f0646052c27a8a2483cf151400f8b39257644cc3718a2502961cb42ff8075110204b40eac041134d052e00f8957143e04a41c58a2f0646195c3f191f92332288451889af0d3a1c4c0de8149056502ee71182fb1cfd02260a585fa80af018c10a401f8322022405d81d50bae17642ea80570722086c06e8b951fe6079c0e688e1003e138c043831919c223e496685f323bd079e0448ff3017607540968057043623b419a81e725c628620f3c08903aa04b447680dd0436234c2eb9067016e078e2128aa5157a1f7c4e6408983aa176410d805721aa17541c881e301ae237c10b85f30111078e0ea85d9043602ec86a85d5042e17cc19941d58176015c10d81f703ce075406e8b951fe602dc05580b3061e) (ReplayFast.packedGroup 6 0x9d42c583910a763f8400c92bb0a2e0fdc91182f1086611d41f58a071e190bc61f4841705e249aa1c8c363089e01ec337908d056e0f7c77a8e251a8600c42d58ed107220b4c1f1c69109050f7e9368d391c6a00cc1dd87cf0f961d3440b8001249a05cc71082d31ad10aae13a858b251e1704393805111720fa4155887a86c7113c03d81a10cde0b3c171826905f2085429d8fe107ee006433782f9042a3c7463f8d4b1e46368478b818b1e050be69368d391c6a386c6b4803308da2f8202dc07b0626003c0d0805b171e142485e9243053a462c287855d22be09a416682f50d123c720b1c6e902c507067908eed08ba3c6a072c59700d6076413782d104ca145c19f829d0b8a440c1c5837f01ca26c40d982f881cb0dfc1c580e50ed207041518363233e25f21eac38b06fe0d241b080e513620be626c919f1c9a256a072c38b06fe039472688f105460be21c5c54b01410e0e0ee80ff24de093401141d593e2283c1a689fa834301ec0ea81a086ef04b4189831d0a120e2a0eac00d0a624e2c00c801123fe1f6c2b98b3927c64e7440989ea834301ec0ea807b06264aec59c800f23fe00449b9800d07061c9c02881a107d245d449b861b06ee14ec7f084170f190dde3208b3907be1a041bb83d487bf387c2d789a6870701ec59c8011001a4e741ef83830a760c549cd887b1e390f7e3418636870700349ce83831e390f564d38a1105e90e0e03d831d001a01ac4d383c300ba2844979928307a644fc67b84a5239e0e0c3ec43b38a0e171a1c5c3e90c910756096800d06260c7432483e9217a4e740d0c7270dba1a9c5b0840121520a72061ce311de23ca476b860710b101ee03d80c3039a0e3495d86e32315030e006857700f60c3c0ea81e9076601ec8fb924306da422c37986f50aca00140e692bb01be030c1c5926a832706840c982a315250ece0ea800d00f607a48fb830f248607341c6806b25761b8c03a804106d304b41b48385837604220eac07b039a47dc0ea836d21161bc41c280052576037c061926b06860b0434d804109620e46227909e870b01ec0ea836d21161bc48fb81cd000a4aec06f80c324d60d0c16a82d305821a6c020838483ab01ec8fc800d273a07341c692bb15121b8c94c92f303aa01d21c5c86d0e7903164e08a73018a29321b8c695053d0da60a3932285571a9c93542a183661da4969899b0b9a27e2072c54b01ca0a8c153836913b9039617c838b05421374576407b80f60b4419182ab01c90afe25e84008557462c257866b263d01ee072807b05560dc42e182750b1607a4191800d0aee4cfc15f437387160d4457682a114e50dc619180e5059e0dc4155837b06c201ec0f4832301ca00341b9438b93620a844f043738b62076c39884af09624b342e584370d660b1c39e43698a960a8c26e8ae086c726c415189dc866f3ea42308fa285f3265c4ff8b1d160206f408584dd05f10cb64648e4c855701ec1918391001a2084324812d065a016c18587b5018e083c89886a906e604b4171887d0bee2274283833680f70c8c1b182ab00f647fc2e1800525762a244af81b124d61a541f441b185760d0c37d89be80f70aac1b18323001a47fc1c5805107d245d41b4807b21660bac169931f01e71bcc0d8407b8aee3b8c0c790cd1c2a36846a58e311d5e05cc03d83d50516272c4a4852d038603ca1c5c2ab06c6001419180e502660e2c1698370826747fc1918fe1008204cc47c438b85560d8c191800d0aee4e7400280e51512257c1c593dd08010e2e4d392831b423ca47cb909e85570e2c2e28363071609d40728323001a016c85992170e6212bc25882ab265e482a1c5c323060a016c1b18391071642cc90b917f06650e2e191805b06c600349ce91510f6a171c29c8373a166485a1b1c2cf06c60394191837185be12ba1b1c2e305ca0c8c1c880e5001a0c2c5b0837706c6170c134909508e2269a1b1cb6106460c2c1c8800d273a45443da85c70a0e1cc41b1837316c20c8c88c91ff259a27aa1b1c05b07a617e4258429da48a016c92180c705390396006857706460d8c0728005071614e417482d504ea162c332931f24020dc478e42ab8a7200141c8937b0556184a1c5c0e5000a0d8c19185b10b8619941c582d1263e462a1c5c0e506c616c419185c31e3a07a415f4119a33e04644b142bf800a19948ff800f057e00f4169931f00450afe0028665242e0bd415d82bf24d614842f0856481cb0d8c191826f05ca0b3c17185b10b86039402080110cca2372072c32305ee03941b8c1e911d5039684680e486c70c8c1c8800d26e60dc4002836305aa0e2c2d686d70da6193431d8541066604b416f93cb0fdd0e2e29c832307221cc494985c725a2161c3c1830b27950d8e9b98371000a0c8c00683630b5a0ecc90b818f10424f2c1f589ae86c70dc4191800d0e620d8c9b98323072200342c385c70a760e2c1d9c03d05a64c9a1c5d21710420e167168eed1dce49b21b8d37306460bdc00682e5059e0b8c1c3830b070a01441b8438790424f2c7168f211daa1e1c6ce43858e620e4417b85870b8e148c283853b01ca04b444e8649066e44c2072ce2d1e423b546ce8eed1dce00d407292d686ef014443e4373a6f6150419bc3370f750dc61c8887d06c70c2c4108f1c86a70b9413f434186da0c8a19ac6e910990cce2df84e08633)) (q (ReplayFast.packedGroup 6 0x17841ab40c3954e416c560400780b619bc02680c3248e1a44343908d049e001c16981c10365001e127908d1dce0adc1ef8ef31a8638946ca80070799093e84682cf05c63b9c10a926d1a7238cc71a8e2117da4272061c0c303430d8c8c540c38186016c337804d1e3a1a240d08a11134d06ce15b83df1a86389476885911de9068635b83f4800f001c4ef41958112300c2f440c385c60b3c17282e100b619bc6cf80c283271bec378869282674d9c562405b809a016c002800f032a064c13f803f0342062413f804b25a2462c02c8005007e2ffc17481f104f600342bb832302664dac37986fb0cca1b7c1278fe90ed23dda0d0c04d00b6064c13f8005001e00fc0c481a081fb03f45ed41a1809a016c0c9827f2316016401f8bff03e209ec42783232452257c86784068327065402d81a1008200fc0c941a1801e00140068bff0d3612244104193832a04b40f4800d0aee016c03581a1061e47dc8479243070a064a0d0c19503d2003402d804d064620841828118832b003c02d8005001a01ec7f0804100ea1a6c02c819509120c8a0cac57711f23c7208cc12d0c9247ac20181192261062634d848882573ca46d08ee31e4e352c3c78f16823342a407ed3ef090d02266018aac80b7004402d811902560044007811900821a6c07e8089001a1224324411981120b84026811906c2062413c411981fa07a404482e1001a01ac324830f248604620c9c193264504662bb836880b703f40f4800f23fe0044006857701120b3c1708349009a01ac0ca804117fe1a6c08c836d06820de41b0837b04f21b3c5ed8d13047a108c8e7867906fe016c4d887b1084a1e148248a5a823304640cac0fd03d200342bb88ea82570db409940fd8022003c09580410d3603f42448011026504ae07e82e305ca0b840068577213e113c67b833b095903f604482e1009a03f41b0827917b63c7c7168d4704da3c0207ec0fd02330104008800f0d362ffc006857705c60b3c17282e1001a122419182f7070d03f6006857705c60b941708ee7213d031633c80bf9fd228b2044d1f706460224020807a8113003c8ff86e90e2a1c0c46e407b809a1022032c4511fb9016e5258a47017e28d2026c05b03d201ec02686890d0e14e432383c111d5013602d81e923fe00440d0807b009a14ec00c804107822ffc95d85b100ca0b8c173847508660bc2032c011001e0134020869b00b607a429d83f7083a01ec1e0844f0342171428b92bb17fe006418e8597001a019413782d104ca440c19f8089018a31fc2628845060210ac19640c5886613c47b44089a39e0a82032c011001e0134020869b00b607a429d83f7083a01ec18e83c10342145c8e78a890996113c2e285b125762ffc00c831323fe19bc2cb800d00d6019417885c90dfa13240628089136206543ef80fd14de29cc095856c81134d4404492d306e60c02062c275048e0dc430181190366031444c842b076d04669a883ef06020a9c3b48e49088e3e02032c011001e0134020869b00b607a429d83f7083a2a2403d83c1099606842e2851725762ffc00c831d0626165c006806b069209a41b0910300ca31fc2628089018a0654072c42b25e902269a882b1065a0c02032c43309e23f22026c07b063a016c0f4800f23fe0684006804d007a0b8c1738075251e09d402c858b00ca14c434887db0c9e1c5412f833d0e0a23dc9f1844f09e2397c9368f8a80cb068402691ff00222e3c03d805b03d20e4417382e304ea162c169806504be170c95d823f05e101961f487030dfa10cc2f0846b0c461cf2026c07b0626003c8ff81a1001a022416882cf251e09d415581a101120b4416782750b1647fc032807b063a0c4c02d81e9001a01ac026825f2486171419c89a1037626c41c5837f0231013616882cf04ea0c4c0f4800f048e0b34937850f0cba42f41f48433009a12a2044c1a1011201ec02d800d06260a74881806b0b2e068403285c507aa01ec18e831300b6068400692bb01c90f5618e82f506f20f520caca5514ae256c5288195147d019603d8313001e47fc0d0800d07c60b44167928f04ea0194155c5310d1a1f6c2d9864e80cb06841f182d1059e09d42c591ff251e113c03d831d0626016c0f4800f002219bc006806b25762a2428b84cb111205ac4758e4b0d1e14b420782ab037606cc0f285c3048e21b43bf82f11362205c2ed86330fbe0c04032440fa6f6490c8af861a87c701ec18e805b03d206842cb840f04de09942e292d107c6473c00692bb02d60cfc3b482a125a617249f1440f80f60c4c02d81e90342165c00682f504d20de41b0837b053a0f8c207443ba5ea0192207c44f0cde222472581bb24da03142158ded0b763cba1c8c51711ed0d8e02e89a68677123c4d3405b80f6016c17cc6890d0e3c7202dc00f0022068403d800d00b600fc29e826f05ce0b448c5869b00ba0be41e0851707ee113c20e83eb140e35146cc843b1da50be64d3869126b9016e1b1805b0a760f0202dc36300b6003c8ff8011034201ec337800d072214c42b986910d1a1f6c1f482f9251e09d493586ff06760cf417a88f70392197a17cc2cf05c609a477382f904290e4603d81a100220d8c1c8866f0a2e23dc207442f94a629ac1a889ba881f42341facef11dc6367c1ef439185c609a47788d9f05f10d8e02d91ff0022068403d800d06c6) (q (ReplayFast.packedGroup 6 0x1efc08741ad873a14b47d440658732019422e81ac80cb01947d041bb8de61bec381801e83671bec3818707003d06b62298f92834311f4290419986a244a20cad26f0d62188201bc037005a33320c2c4d91805060e2d090510e7d05a622e86c302d104d61eb8cd081a304d4068416982d220fa0b7c1c50309034606883ca82d340fc0e741638e1211120abc53521bd054e29a92508297114c2e84147801a15da0a0d1fb144104e637f8520826f3f2468e83dd1f3904ae29a81ae823f0d641c740ef81de4dba087c1c320b1031608f88be814b14d49c54093818e4bc2044c5150765016602c81d5162e0d3c57f400f801e0f4a02dc175033101660ea835106962c12010c37b0041014e214849280332b145538351139d003e849847c800f003400c800f071a016c0034019801e001c3ee805d1822303c1eb8c1d0032026a007c00f00a60c74052400f80a60c7400380b9001d00ee01a847a801f001c3ee800f00ba0064786800d000e03543ee805d001e00ec5ff80d700b21b8c029819524ae02dc1fc841d00ea006479183fd1e4e1a3c340808909520c4c0d680930a4e4d5a049c00d00d60d240a04089894a128c1e080890a0e385c049906a814b001c006805b8fba02e402d400f800e02e4029831d00a6003c348800d000e1f7402d836281271294052400f800e00343ee805b001d014e09c8093000e02e40298fdf000e0ff4006857700762ffc062810e80a7001c06b87dd00b201748ff84b108ce229437986fb074e3a641ac83f90986014a087c00d026d024e0878007001a15dc3ee805d025600ec09688eb095e4f8c09c80d717fe01ac0a380930de619ac1d382e10376060a049c0070fba00342bb805d007604b447584b1095e035c371805901aa2ffc0f384a316a210b423482ef029606ec86481f30a0a024a0a5ca2d146226bc08481f91455051e05b80068257001c3ee805d001a04aa09cc0070172001c09c80b7095e001c3ee805d01ae00ec5ff91ff06464b3416f82bb00a504e600680070fba016c09bc5771e3904ae2bb89a682330034410410f8172001a07dc17b11460a8c46c40f7a63a25d2050c0f701f5024e1ff84210125027e09c848b08c207b2044c4c1026d0136306804d066d01ee2158a6880f304b4898864880eb10ac212899c80b704b43af864880ab2f0493c85df27bd01363068f8708be3fba020c7270dc100fe7b58d5d02e637aa017cd6102e637ea012c5df27c500462868505042d003e02e935c800f0134006805b063a001c0f4800f0d021a3c344869100f601045b091ff00ea01640b18b3925761c14008812d00a2213c154858f080a0094025827f131a0d242f1802f007e051c044403f940e0c0426c8e4c805f1f640509351054e2b72012c6fd08ce0ef426386230bb6121a008cb3927c60fa4324884f055200fc07e8404801f016c18e8007009a003c17482e505aa09fc096802f001a07a408c400f800e016c18e804d001a003c01e82e305ce09fc0968024801f001c0f4805b063a01340068011089e01ec00c8041086647fc007804b07822ffc1868505131a192201fc54107d2153a008c05b063a001c0f4804d002200fc17082d100aa006421981930eee012c968800d23fe003c38a81e925764f8c27883431ed23fa43b44055802200fc006805b063a001c0f48bff11d64d841f484830067152c9334011801a016c18e800702c607a4189804d00d6004400c8041086600bc13f827925ee0d841a491ff001e01d45ff869b0e2a01645ed93af08464f2c084843a805f003402080258c921d7c03a4011800e07a402d83130cde013400691ff001e0094427827f04f20d2411e80110a1204ac02a8033013e35ac0178d3a806749b401988e880ab2c340a581531c1e35ac69d8ba91c9e395c71b81d300aa039c3a4816907561544303924d02de20bc41a80e30e661dd43ab92d7095601e42be810f02521dc41984153a08a1dfc40b8fa1249a3cc20a5d26d107e1f2c40b8e6f249a38ea095c12b1caa3eac79a8d590b5504ae9368e6c802304ac7288011013f00c401a8d2c804b0c74337812d06ee192438a86b7004a04ac72890450f021d2c0088dd51aae027c16789df1eb504ae9368e6a8023394c79985ab1f51001e02d814b0d22004417382e105d2001c0f8804d02a631fc09541538022016c0a586910341052e003801103e2003478e938b00324d72061c1570295022697a889912b62a4452d4011801a013402d831d000e4bec13f82e505c60044348866f109e02245b08361069238c4061844f078214140fb91c91e1a0c048778a068187368479485bb1dad022635b89a7001e017403a80250112113c67b9283091e2252044c21524da0eec71a8bed1c410046003804d04fe0b9402d866f032a093a003c05b063a0c4c0268007018606cc3448011001e3f7c006806b1672054c044847511ed022617a81c1023a0dfc044842b20b648f2044c08918de27520e0c6a10eed06ce00381959fc2006478e4141a40605045458aad091a2a92061c00d009a016c189831d23fe001c7f080191fbe010403a8bff0022003c34d82e505c601ac78e868100b24aec59c8705032a10140d983c10952030c28393410896204c1f681e31b32118478841b380b21c1418e812703661f540e086fd00a20d1a0e0c87b082e4f8c26f41b38ebe45bc88191c904aa) (ReplayFast.packedGroup 6 0x7b600e82c1185d06561b28051075244c20c5c18b04ce1c740b7819481db03b40c583690b9e099c9d0865703d9099e15a8aae84af0e6c0e18bb90f8229fc5cc8ab484532a4c0b78ad084331bf4133913083b32a1c55882a515a5053e7c88aac81830474144902b138e34345454087a5ea2abc54592a912d500f60ec822901ba00f4138853d06220c7c18d82e105a20c54043811507fa0fa45ca84e7001a0fec9ef814f20fe00340608386829f4ddc9ce87e481830d0c0de8e11219a385438d838514f22a2c54c8aa5155603040a7408781ba00f4138822906360ff483f804d06e500f606e81d905c20c4418f831b03d60b445ca838f04ae0cfc227838b13420fe40438ee304323c9c233803c810f0e1c0968b9509ce00341fc834327be1b94043862f074605dc1c64087837a2a0c5568a9315a22a7c569808715710e2e83f8115172a139c00683430dca384470a838507150cfe06e82e103d60b445ca838f04ae012c19f438f83d608a406383e920d61bf496e433f85a207ac18d82e101ba08a405b8b95067e41fc881800d06e60e1c1a1838f02160e8c70a438f9b8e3d6c2318f80871b4b847e743438686272a068c0d1095d0dce0068372871724245584387801a2dba1c2c2a5138a0d2c53b437789fe13dc2d14373825a2a9c56083e9054a29f21b8c4990abe18643364369801a0d8e4ba931315590d7e37a86fd0dbd088611088c086af0d841268274868b4aac007426d84da3ee203cc00d00f10d0e98889d48683136426b89d8867b4814560406783b6019c011433b95f210a457d42efa0aa0bbc8c34339954a27341a58a9a866f059425143318f323ea42928fa6807b00f475787ff1dad0cb61ec8dd8865706b42fb4329801e09e2102c2051e390c362948e3085f7066c09d842516450bc626d8a3085bf13ac72688030fee2aac558914913950b2600e843902a90afe3148a968343161c0d042ab88ba114478c40fd9a8a3bfc6cc80fd1e15046e08d8d20853716f40074187803a061c12f42959e2a115c79241d38d8a074a145c6e906e1078e2ef81e284e70d7c30b41738b1e05ca137c311000d08e6006891e83ef003448341e9801a2362034c00d1161002e0058068812f01cc04b41e78ce20d120e9c5250ff506ce2668b9c8037074c00d40bd817a4dba0d5d379270d041614f887f035642da018c031020903b615a8a7881134e740448012807f03b401f41ad8b1644148c34195856a25aa0c5c2b5151505ce14a92f082d70cac34a86e682cb1bcc0d94121a03a10742ef83d281fb062c78340ed85560eda066c4391195018e6fd8fe708b63f6a01eced91e323ac40768f04801f3a4c00780258472001a007ce93000e02e401e82e5000a0b541758e93059a14e4119800f0b8a09d42c592bb151245142f8810124ee185421e8521004a27aa02ec1731abd00f6749800f059a033407e803d04d23a4c1169102807b3a4c166800f007a02f496884b111d500f6066870b1d2608cc01e800500e2035c02e816505e900f6066858506360c4474982cd0466003c2e285c3007a03f417a82750bc2091c981817102d60b2402c403d859a08cc01e806301fb05b44d34063800a1bf4381869500c6113c0f389b2819b048418d83111d260b3411682330436003c066834904e609a414d88eb27c612c4227848101fa05ec4d38889124606b40f287810eae1d2c0ca81e9054a109c48c41e9920e247c5d38874832b222449081e91bda0ca46aa40fd81fa12ba066c0b9019a0484749823305ea00142d885c306360c44166800f0b8a09d4039807115120e0c25787310366128a0b2c09901aa196404180a082433a4c166822d0466003c01e82e3000a033428b8165095a0484333826e81fb199c0fb40cd91d6003e749800f01721064200405d8152235a007c00f032a3a4c34484af092e123c003822d07d201cc02e918b096211dc05c92bb08020b9416a800504ea040406680fc84ef10ac46441e99aba39841458ec4832b003c7498007063e12bc247805d231612c424081658172001c1718117000a09d48a285f082c73ba4032c9211c51003e007855b1d2634142f1852f000e0c7c0f48f1c80c71bf438182d32295007e7aa89211c85006e0b28e5e801f3a4c00385c500ba003c29c801b23160c7c00f844f1365007e32888e724ee184424f83d2801f3a4c003822d00e601748c585c5063e0c4418d8065090602e459c92bb003616c42e187311e3a003c0ee817b000a1d441bc93df236e0fb413b400f8172003c0ea801f0e12065415f8062801f017402a8bc107da03340b18863001d01960038073017201748c582e3000a09d428b8065228a0312032d29700ca26ca066c023019a0fc2166c31f000d07a60f48d05239205b2037c02b00dd01860308b4e8577117449042b1845e06ba069cfd71f520f746924061a2320182067d165019e034c1e7406180c24f34281934c8443088410e8cdc855705dc0bc8d2e85531b4c36b870e854320dc73a429d82ea05e46e3427b80c24cba137c4430e79093e7758ef508a63bba097c50f178e04ba10bc1dd04160a4c305421587060bd20fcc1f9265d018688c93cd05f6018414c41f986222d3a0fbc4370e7907ce8978f0c83db209433b40cd819a1eb20f3c46b05a6188a0f1c3c90ccd07560d9849e83a73f1c7e6845d1f15073e0b98d648383))))) (q (q (q (ReplayFast.packedGroup 6 0x15c127814d19c1015e09680792262073402b4261816e05c2127c957025a28b42cb80b707f603049ef82f1037a2bdc512423f83d6001a11cc6951a2508a686d9324844f47ec1914221849e0aac14a41ff87d60302017c18f005e030209cc7290a661b4c2d385f30b1a04e20fbc6e523c64ed20c5c22120cd03064a4800d13aa03044ec8717038a10ac990880f0f86062c4d782f3032a27148fb89ca818300340c589af018207144ea87211a32201c407875d0f8645ac0ca89c7139607dc18b89d683ef07140c589af0e42030468c880f0f8606544e5880700da1f441f288030f5e20f435a933b056619d49db91a10dd6165c3128197061209cc37289c906920cba0c5c18b01820c7c4eb8411100e20f418881ff138d07b630380e710e1065615383a083170c6c4e540c1801a03020b8c00701b905be00380e0829b0abc3f840638172018a099c2690bed022604484a8825f109483e411d885608e208bc42b03ed03fe19e838702160d0a068c09b124201fa04fc5330ea900f62288354803f0c2c109401b863e00f4043801f0035022606383e9051a0a2a00fc0dd07f614c405b80ab1d260b8c18a93df003e129c06e90b109624eaa00fc00501ba010c7f9800d022e1a6c3b792948037021c01e80dd172a3a4c11782e706220b8c169831b01120374749821b001a098465e801f02a612c400d401f801a3a4c06e8005016e02ac0218ff3089e045c06286e50d361dbc097811d0ade14d400f80d1051d022606383e9047e41aa029ce1500a60ce2043c0dd007a021c17383fd07f602dc11d8089094e0c4444f823b0416107c9a283d12755022617383fd0156010c11d811700ce3442043c0dd063600f417382d305c60c440818089062208ec0fa8087268a04da043c0b9016e473c00683b9010e04cc08e8019029e0a241a087210d7a0afc2324089847607d40028b95016e02ac05c8043022e1b9406280670412139c1368f1d08ea3bda01ec31f007a022407f80dd045e003429880b903560fa48f48b9507fa08d4188831b05ea0534856926f02e2027c1b991c2829b14c4006822681ff037401e823501120bd418d831126860014117821b001a09840a680ff18720fa465e801a81ff003413082db016614d48b880471fe615bc1f4847f0aae231c65e80ff0d160fca0a6c00d016e473c05980ab2686001425884af089e1b94307814d032a047409782b7003e04b40648ffd27be0dfc90783e705bd04be08e91cf001a053c144837f031610ac68c816f056604bc3648a96803f086c00f8301164e281c5d387df0675065605b80992686031c1f4906b239204b45a88194829b14d4233856f0aae21a2017c14d242200ba0a6cdc31aa205d47ba406381924724031412f801a0e1c0e284ed100e20244138229025e1444545851914e904be55785191509022618d831f1d2600f400688cd01120372076c8db12423b443d18ef4811300f47f98b95011202cc0558e93069208bc11a821b001a27a4076812f25120ffc1f487d50037006c3b9878b19be2e340a688e2825f12c425784810872123c3b140ed801a098405b853507f2011c8b8856f26ee435c1f493df0aae229465e84a108fe04bc076834303da25ea044ce93011200f208fc8c3054a07a2044c00d13d23fcc5ca80b7059e0c4405980ab069208bc11a811f0112120c0994089917602243b1411f816e0e041a4800d0a6a0fe48b8856f27be44e41f485550aae047c45282fb241e25ec726830084bb1bb499d4193800a4a140c988110ec107b62158425155a2ae4726914318c1030621589d4810f0ff43724063811646ca01ec0dd007a021c16786e507fa0cfc09b403d810e0b3c01e80b7102900f606e803d0636021c06081ed1d26099c00c80b3015609741a0806284cf02cc055847f04bb03fc8f88067047507b604382cf01823dda099c25d0cf60d04099418b801a062c215814e832b062c21282668183021c01e80dd016602ac11d81f51d260b3c18d831f06224d140f681f90b322e5406e800d01823c3477b83f908ce10ac79184c511910306006812d070e0d0c9f1819511ca03040a741ed847607d47f981df001a082401182c1238a4f344308703226207b41368f0d1dc60c0482d8e1484db003442d88e51c2a03062f580c084af09b46af41458a76003a076c00d05f603b49bb867d060201d459381452406095a19fc0891a210bee00680ed140e0c04593839b0f82202c17d426d9cc609b47ea4267957a2a944e6839f156d022618f88732689021e044803d047607e47f980dd1d260bd418f80871dee0ff413390d7114a3c72133c23b03f2037417a80871dee3c34479834906360e0418d831f001a0fe49119139164e0c041cd87c110160034503831b06020c7c17d8b26810f23cc06e823b03f23fcc1a4831b063e0c44096826703ea021c68891db0e02435c4524267847607e409693e3001a0c6c1a1838703ea0d2418f8311032b00340438301164e393426d8e3d0675022601e82f501ba086411d92ff172a031c749831b001a099c0ca8089068e14ec1fd82931045099e01e82f501ba08ec104820b1fe62e543748e9306360c7c18880ab0166008c465826706ca435c8e2823b0412082c1e8823b04121ba406e80b30156008c7f9886123e1099e06e821925fe2e5400683470e620a4c2a087090cda0dc421c84912755) (ReplayFast.packedGroup 6 0x165c055809501220bbc9ef8227007901d600980551eee015e01c8beb01a2006c2fb831500ae193c0d7811680af00e45f580d1003615da02ac039008219a42fb404180722fac00980d10a7616fc02b8b8c807304cc003831104d62a24003807100e6170c2e2826904ca004c068858b00de003c1fb83c100820b341e0802503ba1cc403a847f03aa031402a92b100723f2203ac46f04290106039802503ba01d4845928122221bcc37886f50592069c0c3401d800e08b416e4013815e022c06e83a90d4e007406380130b8a04b414f8393011201043804089803a022c04440af8116004c00e839301a2015c135905c80af006c02b408b800e004c00e80c703ba022c2f0812d04d60924848800f028a17c463f82c50669022e00e8053818e01bc14f40418c02425a009c0cf0b7e007406780d1002607741c980c70752022c1fe8053011241a45ca83fb0166107c020815f07d20efc25c404183ba162c08283a90d4e00741c980d1052621f402081e7064502261c980d10035014e00380d70d7617c446b81b9026203e45ae4013803a033c2e283930186162c0ee8597222203740b891cf0436004c12991c5015a014c76e86d50db213942a0887f020a1e54115853b089e058a009c01d019e03442df817103ba03742f885c5185e01c40398a892576031c1c9858b020a004c3608861042e057c165923b0111004e35383930bc602bc43e82230025033e00e80c3019e09ac82e800f0a760fdc1188c7f083e02b407e40ed815a01bc8e440cf8bee14ec06783a90bc9033e2fb853b273a162c3f88161003a03440ee8253064a41fc4d380070be2033c941821b090a0b04076401da3d2041c00e85f70faa14ec2004077804a0372018c0071d2500768f480dd059a47a40a2800f07ee077406e8c7f078200c437886fd095e4f7c00e4031828a003c8f481070b1603741e0844f18fe030c134823107ee0584068817122da077406e807102ba086c59c82f50636059412f8077020a1cc42a0816d07d603f4226803104ee35220b2c1dd049a18fa083c5c502ca041c2df84af0b16096c8ff8025230e47a406181dd045a0d940d682d3058614840f180ad008505968c380d10d4e0d940204107a3d20372082c1650d9612ba061cb530b16030c8f4923104d20e248c340d18a720624205858b0bee0414003807103ba003c1fb925717162ce454480d100aa1dec24f40d1804a488c08380d11f91062629c858b03ba062431d85208313171429c850f0dae1b4c163815f036e0b541954105826606dc29c85f717d618ec16a8051066604140d6415f818e0a2a099c26b01b9045e353887f04b103362ed93de815b00e4006812e80eb166c0c44039859a001c116823303fe01cc05c8a8901a200e425883c11092140c28292f309421c0c1f480ad131900e603580d1000e01cc13781ff046601d4038800d01720ef401c831b04fa1cc400e8b8b086a11bc1c1848705ea04cc202401d877a001c03880b91512099c23a801d0a1e14549798336803b001c13e822d046602e454492bb167200742f8815f06ae02b412886b302ca068419b401d803a232c08082c124d608e41f4403981722a2495d827504f20fdc066803880eb003405c8a8900ea142c00281170ea2401c1a4812909962c9c9a4836d0601099e24f849d0abe0f420ffc0b905361022068c00d00d601d4068826703fe0b3459341ff8602070c0ff42678636001a0ffc71d205903462158b1e815f47242b191ea813737c4057809b1bad02be7008df11c12009466c8535001a1a442b7855707b63782053c21b000d026e1ee8cd9004a382203fc18f03fd010e01f80c0807b473c19c82fd1c29002e04c826701360bac14782e700fe002c61082bb1831002e171800b05ce0264133828f01a2113c00484b10d2232ca005c26701360a3c04c82e700fe0bac0028a03087e1e043e681f5036a010c068803d089e1174651800901ea4a5c25884a9014e02bc166800a851f0b9c10d8007078d099e1338273836a06940b74267863e002423a84b081db0884076423188ea4d1447b41398a7204e4154421f818e05ba10ec0cf23d505ce20d8173083907462958630837f06f40df896a803f1bec37982c7003d06ee47592f3026d041e0dd849a81d716f47ef409d8a7e11cc023406f845a001a02dc05b00dd01f62ab8533251501be6778ebd1d8200341ee83db1d6e3afc2ba8eba80b70094760404f9ea200946808f4104e6013c8878f48809f3d0402d844f009e34049248f3709e63d243ce83d71e71013e7a082731e9a36dc0758f3b075a08c4745804f04ce38fc10f805b089e00d40e8925d1a9a01f40ba809d0e861d143998741020e01ba075c2311d16099c71f821f07ee0fe4075405b80b63b62075cd4d1ea61a8c7a6405b84623a2c1338e3f043a016c4908f3680b736dc01282311d16099c71f821d1e82340402d8f3b051e35341fe8f530afe03aa147c3af0e961e0491b405b84623a2c1338e3f043a0fe46a683f71ea64b143c083f91a9a016c7a642319ea208c479b853503c23d22118c28f0462001a147cd0107ba3d02139c3dd1e6d09b629b82350aae2daa133cf411ea208d41278d0107ba3cdc1ed8f391e921a4488a424f8466001a0a6c2330035015e096800701ba0fec1fe80570b1647a43f880c710460fa202bc00701ba432443b8b95273a)) (q (ReplayFast.packedGroup 6 0x1afa014c03d07da1f9a005c14d0013002401481b5034a037c1fe800b01c209cc10d870b006e19540564037806e00a42338473089e00045db8c95191a325c5bf803b190900de0da81a502de4d1400440299672026400580010105009e00689608003023412782e900ba3494174805d011a3f5c000802905a20ba402e804f01ce013401b808d004e0b847d48f811fe2012c22781110ea6206c79491010b421b247f7405d809a00dc046824f004e000417082d105d201747d38f4f1efe32fc691900b0096039c014844f02221d3c3a980e30e8e4ba41938ecd0af6359c00d907480bb0134046824f05c20b44292805d1a1233fc68a8d030096181c362844f0c6220c440d8cfd0bd6410202ec08d009a000402e844f08c2012c7d1405d800200a4292804d006e023401382e105a20ba402e81ed0d86026a02ec0290a4a3ccc79686c5021a3d0c3218f46809b00dc046824f00020b44026903b0f9e1d643fe8cff07ba3cfa026c2e9011a0ee412780d2806f023412782e9010a034c17382e905a20b840008027049e023404280a300ba0264198846320761f2c3e48817103600dc796804d1e9d00de81d87cb102e1f3c3ac87c701c6118c073860725ae4ba401b924d082607447bf8713037a1b0c1cb815103f5017666483dd00ba3db201bc463006d0216046800105c2012c2278093011a009c00082e105a20ba41fc80d1010a05dc7c08f2d1efe18bc0678f64810b3c8c7a58fef1f7e3fb404d85eb0c0e15fc04240d19eda05dc7e740cf8afe1b0c30380848147028c0008177011a3e8a051c08d049e0b84708409b9efa3fbc3628fec8127024c0bb81751aa5024e0e78f7c811b033c11a8537017241ca026c6c50a4a1d9201bc52b01ce181c1014027809a009c1199372804f0ba401b8026809b09c40f58170807f41fc41c8a18806f21dc0a64003801a03fa000c2e7000200dc0018e06806f093c00182e105ce009c0f5803700960ff49688d371c060a74060403780060b9c66a8dec8007000c11a8027a19205c2001c2e7000237fc001826d0d22009411a800105ce15dc013803707b6335c0758cce806f377c0758dc8804f37bc0758dcc800709b401282e700060f741964003826a334a000c0010772000c2cb84088003000417380031a660b9c00080031a5a0ba404d8d291a6a34bc2f5814b0c8634c2000c02700060ba4173809b006e1b1429282e1009a113c318883510621d2c40d803f0b4217ac1f58000807f00fc000404d80960b9c6ea82e7009a0094667826d1b920f6c6e6404d85ce01346e88233047e3f7a026c00301b9009e00182e905ce026c01b86c50a4a0b4427e86070c0a34ac6d785a3103e1d2c3e6804d213a369c2a18db108ce0f046658db302f2009a026c2e905ce026c1688607089e01340258da6809b13f417482e70136149401b86c505a2000c3038d2b0b46207c3e680a31b65011636285250b022d3440c901901c6024a001c00305d20b9c04d80370d8a165c17086e5008a098c068804d0afe165c6cb85fb011a378a026c04501a2098c170859705d21b94173809b006e1b14168804d0c0e36442fd8dad011b17ac569404d85d20b9c04d8525006e1b142d1881d102e011406882e10b2e1b941318631011a0132068c23520ed02363fc85fb15a60e8c6d0404585d2000c173809b006e0b44022844f00960232049c607048902363628525011a024c0fe83271b4e11746d940939b9611746f2408d9b1a11746c2404585c2165c17486e500060b9c04d80370d8a0b440498045011a03442d08d811b5636b440c9019202633043cd8bcf1aee0a04206932f1b51034636286070ffe02142bf8d86811b0ba4173809b006e1b142cb81eb046a17ec5694045812617ac6c487ff1b59000e04682e905ce026c16883f9000636cc6d3845d01a1000e17483f9008a0b9c001804d046a02e483d400387f2023400140d185d20b9c04d82d1000636d46d98da71b5a08d483b80251b22360466585eb0b0200b40b4400385d20b9c04d80370d8a149430387ff0c6220bc418881b0b420ddc2d184f901a2380c6c78dd50fea098c0018b7081a308d483b8d7f0bd63622049c0931b21021629284b50c6100de06782e105ce02146de824f05d2026c1688da50c0e0fe46dc80370fea3712042c2e705c2033c174809b0a4a15fc06881eb03e2098c6c98d83010a36fc2f5859f103240648098243179e0a0c2068d7904f636ea068c2e705c2033c02280d120f6371a068c2e105ce08d46e340cf849e0372061c429264902be23484b081271ffc6bf40918e5a414c94d404183e20102047c00b11ad022e10f910a8113070c0ca407582b6064202bc5b70289004e006801280ab072436840418dd205aa01ec3ed27bd00e605c8015801a005413f401d83d6003405a930d06f2005613a80138072004c2fb803d01a20054003822d03560fa404791e90faa06b41b593df015a0b4c0214015803a0d948c340138072004c29d8503007a00942c58093000e01c447581bb045a018c4fa8014807b010402a8057012248cc01e40578026034401c85f700aa015c0c98beb0036162c0499175185e47dc113819f01c100f601c85f701a201540798beb0036004c02b8193062a162c0498075007a45d461791f7044e0c8c0cf91e10e02036201ec01301a200e42fb805500ae064c5f5801b062a) (ReplayFast.packedGroup 6 0x3488f408b801a029408440799ede1b0c7b5405980020164012818b04360ff429a855921be024409540598172086c1fc800d223e4f7c097403b8aae03fa019c079063a00cc03c91f7263a00ec0fa805905462a14954810680b301e48fb803b03ea00cc98e8a2f25524d5201dc03300f247dc98e803b145e0714215933b0cae4d5201dc0330bce03ca019c033001a28b2019c07900b20d6403c80590066092c086800d27de232406083b5063a2b440458a930cae15dc02787b323e63ffc01d82bc806700340868ad300f20c74568808b15260ab42bb804f03ea00ca086d08f00f1022e187807880b3022c06080b7000e01e45ba8058820f0c3c53a40bf861e2a4a045c00d153e052403c8171013247e4569834f0a3901e6006811900f2045c324800705220a0405f81310116041c556810d153e4bf4060882b21d24bd400c84a5043a04ba086c10d25fe0302086c00d0fbe2b4c1b287ec820f003404580bf0c920a0408c81f5023e0a9c0838019094a28a409d88070f520c4c9128a1e820f10ac083811f054e003404581190c9201e4148800725b20304189810c820f04c42158099016e041c060411f9446022c05f842b0d2204d2045c08b0856001c006864925fe030409881c5023207d45568ad10e3e047c5498ba31c7a1af4403817721e1047e00680070c924bfc0608aad0fbe2b4c568817101322e5408c8079052205bc07b820f0272047c5b385050b2a1f94566408b801a04c432481190252083c0998369011604e6006819f0392053c8fd8e14826704c40948133254a288c00680070c924bfc5ca80c10f060d2c0a04135800e00048974133825a003432481310252479c08c80790522001c07b82a719b607145998aa90152030468c88070f121f440438131023207d403683e524da0892098c00d12d6255c15389748253003408c81f50252336c815930e82532a4c9b28ad0820f042c26c8106817f001c0008129001a045c10280be8253001c0068119025204ac2f78d068253003408c855920ca03e208fc00702e22e548fd928c822f004c03c40eb81d6086410841139fa21b147e9411189de2ab201ac03510ca1e043ab87790fc23d1460984d5206d043e05b837d033903ee3f980f7823e05ea06fc0dd01be03240564089816e44fc05680dc810f021c187800d01ee042c0de808702ce0c4418989d309b213a40cb8805101e1d9c3e1817f01f60dfc1448783029e02249c28ab081f703dc00680870622274c0cb81bd09b2042c18984e9100a1d9c0bf83490c920464107807900261b9432480fb02ce189431d864b0a42095411490cc81ef021c187800d12ea04b44b58387054e050c4ab4087810e0434087800d12ea03dc15391f712d5043e043810d000e042c0de89d309b2065c09484e9100a00343b38a9302fa0a9c15180991516415453a4087810e13644e98129037a042c27488070eba04fc035801b0c4a0c7c1148a94810f259c26c800d12ea1fac403883d025a0c6c18f896b070e25dc1f482d7045e01bc3128086821b255c96f8a1e820f1c8442889d281ff14cc342808d801a15ba03dd1310036084a02cc36f246100e610d826080670bfc3898626803302341ca8019001a0074019897f15ce03f4087401d80b200741bd80010071007602c80c70032001c8b4807b011a003407f82a7003a268c4a7810d0856066200ec725003903fe1ca87d880f7016400c808d1472031c003916901fe003403d92f481ff26ec1ca842f069629045244059811a0064513800d15821c8c4b7801d81fa022200cc08d01fe007400c8059072a0dcc1038a8f03ea25bc0068ac11d3e0c7c56140a980aa4b6202cc059001a0be405483e923560396000823a815308bc0f78f1c80b301bc1f491c9249e009425c4019803a03fc046817b003200340728ac08033031c1ca83490152016400c81110196041c038801a82230e5400c81c9018e41ac84840a98692031c10480a903920c84083c1070d5e006a083c1c902261eac02680a1004502a61a4839500320d7400986e4803b03fc0468395003a041a02cc0c707d20a64009835e803b0d241d880c7003a07ac02c801501520444041801a8223192c31d8306820f09f4083808c821b21ac4d14107803a0e548e7800d0fb203f4984410583d6005207fc31f011a0e540068ae915ce25fc07f81c1067a1c8c0e18e9300d608041888ad681ff00342158ae681fb1f04405813a81f30034012801b0aed023604680f9063a2b7c553831f000e02e482e40c386c22562046c1cb018647dc18d81cd011a47dc2cb8a7d06da033e05c80ce811b00345738287011a2b8a061c66f0396003456f8b130e3603f41888aef072e3a7c42081f5101647240618b0a81fb072c0068a530aee01b42588d1d04de0c8a07ccb1523ee2ba2079c577009d002636d80050011038623380e08013002409c40878012021a00dc009003503be00480ee81430024050405580120152075c0091121039e00488a681c7002440940e180120d6a06cc00901f1034e7e38fbd1fca39a423c8f1a81a306cc26884d909b62caa067c00104fd028e23991848137070c8d1408f811e001a049c1bd1a2d0236064816e810b1774215825c81070024002808f01aa035c2f880a100990176004848f0509013e10d800700023382026c00105e900ee8f587d502e500de302845b01d2))) (q (q (ReplayFast.packedGroup 6 0xd6012802f8026006a016c00d003a0762005c009001609e2009c02d004a1a1c299808d0aae004c683402d85ca009401a803f001a00b406082eb00020024009802f07f202440978f6902ee37a201fc00905ca033a01ac6870a6602342a993e4805b0034343802505ca001408780db013d005616a810080270b94002800d00fa0094342853301fe0ac42aa80771fe602cc055868b10c2008a008c01104f1003e7318fd71f8600d47e74009801a005401f801b0012003c000823b07fa004c18880610079005600783fd01e5003e009803f00ee037454492bb046600b402b800f002a0fdc18c831f05c60b94167806900563f2445d84150be101a600f80dd00e6401c18c83b9045a440c038806b01be02b40d193df083a05b414683c3019a047482b87bd0fa20f82016c0dd00d6007c034802b0152004c01f80390e42468408180771f9203ec95d8a8901e614ec1fb8c7f005a232c04b406981ba02b4079853b07ee0c549ef405f82363c8a01fc00d007e001c1a240438602217c503403f82e20ff40198007001a00fa013c21100be010a004c2350d0e0034172802700120ff400a4027801e1a1c00440218042007c52b4021806201a44e0802114e60d440914021804e29a40108a2c80d3009c53480690229009e01384d904c22702013c027038643c4601803302e2026405a89c10216028201ec9a71a220b340068d1101e63444475800704662224892803d0c6a029c490844f0961002606980090fe100e603f871d00722b1c4ba81c5096e40b41ed8b3280ff2b4418e8aad013601fc0f4810f15a6135c08a8ac080ff00f406080e909b2136c2688ac115a62b341ba80a51c2a044201cc97500fe0224568803d20ae1ef43ae8125010e072401c812f012601ac28f898f15250226043803d063a02245564039807228b2044c0890569024e840812e810f03040438ad301262ab426d809a8127021c56980c10e2e0c745688241100e20f418783971525021e0608093010e0c745564087817e2b040438acd09a2026a05fc03d0309024e56880c1007a03e408582ed100e203c3ae87c320ae2ab404980be81f300f456080f9152603f440787c320ae0c3c55640f981f2201c07ec19b264a029456640f9907a146a03fc01f155900f601e807f155903a604d8aac807b007404d839501f203042688acd025a02a401e8ab926520d242bc80e881f3043c56984cf159a0564044923306920d8a04dcc0321e2201c3ae883d00660c444ba8a93013601ac00d862505ae4bba074c3951c2a2a7c087834d15a5021e2528086806300c4019407980f23dc2073c0591a0d00d62298034807700ec00340a9803a0e1a052c6a5004219349a38051007a04ba050c807100a1d743b3813d032e05f2043c6610cf90216175801a80ff0c6c0194055a5c23c8a029c6a701f1007602a810f018200cc09683e9041644c400686e90502014c00d864d0c9618ec00e8521010e0954036d1c5025d01568fb803300a6006c312808500aa04b403f83e9041207d4063800d0dd201b45688ad5155e04ec3ef880701821ea405492251591015609683e900de47dc04280dd013201fc4bb8657001a25d40969131047a00cc1f4820903ea031c37480a100aa25c491287a7107612ea050c96b12f203040e381bf0dde1ef43e087b90f521dac3d79225060646244b8819712d2060426e84d512de2d444b94053825a014a03fc12d0066050c03f8085152901fe8fb812d07d201bc09680330286259c54581c3001a2a4c03f80fd259d01fe019812d028601fc18f8a94810b0c7c019407f825a00cc0a180c700fe021497e80c0810b259c1a8810b152e2a3c326801a80ff04b40198143001a2a4c4b38723025a00cc0a1800d152610ac8d0822900d6189400d406da4261e9c41d8e9f05ae2ab200fc001003e02e41b68014803f0c740e6800d06360c3c8fb8007006615dc0368f1d19c22d3c073801f0352229477b406d801a255c5178a2d038a021201dc1df007501969ef80ac80874cbc74284208077035c05580a0806f09fc03f402d831e010a015cf0900563c34348802d091e12ba016c1091e1a00ac50c846724ba0372015c001021200dc0158f1108e6113c01681f300c900b601b802b1e2211cc01d8106805700dc084802d000238a401584751b32219410d81f303161a440ab402b800200b478386051e1a3c2c0848cf91c523ba401582b90fea062c0868f0e805b3c1c3028037089e1de43bf87e1005a11d46cc8f0b01d22ebc2188eff090a0fdc0528f0e805b1e043e68037089e042467c8ee9005a14ac1dd40379e0e07bc78880011c5214b408b8d9900da1de43bf87e1102e00da036c1171b32000471481ef1e220424432821b03e6062c348815700d9045e786800103de3c1c788910f1dd2115c1d2410d8a620782084c0251e190196774800100c9041e0128a1880db3c1c78880011dd200940368ee908b2058a036c0e919f201b420940f3802609bc166806b000e01bc881831b001e165c0798977020e2aba079c10901e610ac159813a821325d43868a92820f2b44542842b046d03e62158e1481e70034545896b0b3a2ab2050c5f101aa0282069c50d0a0a0232052c8170c5619bc257409186ce034a045cfcb1cbe074c7e6405981f2024402c831f01160c7c34880b900663c22048c0910a6a003418f93688123) (ReplayFast.packedGroup 5 0xc01580ad0192009c003807100e600940518b8b07f202ac20e81210ef60b940028154804b000c01580ad0192035c016802700120094006803d1e3a017401c802900aa02dc907403185d6009a016c027000600944168f1c804f000c0158009004e00c41fc802d25120192016c03f000600ac01280090062003401c8055005a02dc01d801f009a22ac907403f800600ac0188007045a018c0564031800600ac06f8027000600ac0048025001a072401c80c100623c7423a8afd00a900c60018007004a4d1478e402d800e02ac016402780ae001c0558027005b0b8c0414027804e015c00483ff01aa035c0038071004a120424180d90e6e144c941803c804f015c06a913b01ae000c000802501de367c84f402380063b8a00ec0030055003e8f580268007000c00e8011001e03b406e400f807e000e0018171001e0414001800f01ba00241278980801f003401c800301ba01dc0078009049e01bc6af931b00d21de480c8fd51d42095c04087d51d8d003e006842b0071000e05c8033000600bc00180b9001e00cc0fc80e4801f000c05c800d007200cc01e83fd1fd2027400d4003816e02e4060801f0152035c06a8025006601c403980f7001a00e409680310156008c04780d90012093c1d1931b0006042c490863507f2057480e86991c32109c016864d001d00b601684d51f9d00c610d8030807f02e400e4035806a08ea008c0b901ba00240128fd5004a00440008061007e357c7318fcf0d4637b2008ce93000e07ac00380b9004a0ee4006804b001208b419493590022025420c83e91319012e1dc803c8083030c123934b0162063403a804080930b9400d4045a392263201fc2e3007e012403091b100fa11d4424807900d600fc03082e300fa11d4025804500f2443c731807f1126148c8878fcf02f20a5a03fd10f1abd011603c807d08ea46c4024804b1126141c291884907f201147ec901b1fa23eec03f8ec903ca1de43bf9013102e2f949f384b3218a3f1203fc07d009211d44248fd10096406c8d88fd907f201e444985070a0a148c0f2877f102e4f9c0438fc4808b01f41fc8475236201e402588930a0e1414291910f00fe399c1fc8e5b1cc203c440e8817008a38740448e5d08a61822044c3f908ea021e07a90c5227202f49464045808a0b4c71c407f8e7e1df440d85a30afe3ee203cc07d08ea01240258849221e390c03c8f6f0c5e060a03cc07d08ea46c4024884900f101f6004800100fa054c7e4407da362113c0458f6880d70f1408940618002086c01f80a703e6062c29a855900c101a68238fd480c300342b9403f807e015e0048408807f02e401580331f1a)) (q (ReplayFast.packedGroup 4 0x834008804127de21b406580330056004c02c925f018a431411080188057005c00f800f064600a41828011108e00141078003172a21b429093ef12aa00240008021024e034402f4011803a0034008806c8053031c0018b951fe6005c00f800f0646001c0d880b920d5009e0078146802f001c05c801f001e0004191802100660b9417182cf05ee00342bb80090006486c150805f1dae3684303884b25ad003e00380b90066001c001802d0052009c1678007004200b41898033000219bc004801d00060034027921b061a0a8476b8fff001e075c303803d07f2017c361862d102e21741898fff007a02ac0ed800100660024186800300a21c9c07181f721ae1a4c075807b002e151c07082d90a0216042bf805a804f001c010802d003e002400e800d004e00ac0298776805b004c34486470c8a011c012402b800e0084013831300660004004801d000600ac027921b05423ffc00786c526ad00ae00180298d2201645c64027862600cc000800301763b8c7ff80130d22039a010c00d004210ac00e4025800604da008c0031d25002e00191ec800f0374001c003004e00242024003804a009c0038003001608b4004824f0022165404a80450159009e05c8002804b000c05c8003049e00241a94003800600240008027006200941728036804b) (q (ReplayFast.packedGroup 2 0x3c01a8b951fe602ac059802f003600f403380150006003c00d802f004a1a2405740058006003c00d853f000a00bc004801d001a461401193990c7a0334021400f803e003c00083230042000c7f98011004e013c185932f007a2294102401180062e5400b8005003e003c0008323000e00241408029060a) (ReplayFast.packedGroup 1 0x2c00080030092003a000c005001e0c6c00040058006021400740018002001c1fc80b30009000600380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30786 : (runProg 6 (evenMask 217) (s30786,get4 s30786 0) p30786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h48 h52 h72 h76 h88 h90 h92 h100 h102 h104 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30786 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,Z5146,Z938,Z938⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6338 u52 52),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7166 u44 44),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4128 u22 22),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1129,(R Z5322 u22 22),Z1129,Z1129⟩,⟨(R Z2187 u110 110),(R Z6620 u52 52),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u92 Z3107 92),(R (R Z7313 u88 88) u104 104),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z455,Z4448,Z455,Z455⟩,⟨(R Z1364 u28 28),Z5660,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2524 49),Z6817,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R (R Z7541 u44 44) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R Z4964 u76 76),Z695,Z695⟩,⟨Z1550,Z6146,Z1550,Z1550⟩,⟨(R u49 Z2707 49),Z7069,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R Z7731 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R Z5196 u22 22),Z976,Z976⟩,⟨(R Z2028 u104 104),(R Z6398 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7202 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4188,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1187,(R Z5361 u22 22),Z1187,Z1187⟩,⟨Z2240,Z6668,Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R (R Z7380 u52 52) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4544,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u92 Z1438 92),Z5827,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2540 113),(R (R Z6878 u52 52) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7560 u44 44) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5039 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1631 u28 28),(R Z6178 u88 88),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7092 u52 52) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3559,(R Z7762 u44 44),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1045 u22 22),Z5244,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2122,(R Z6518 u110 110),Z2122,Z2122⟩,⟨(R u90 Z3004 90),Z7238,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4268 u22 22),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1267 90),(R Z5400 u22 22),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2340,(R Z6704 u52 52),Z2340,Z2340⟩,⟨Z3193,(R Z7465 u52 52),Z3193,Z3193⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4724,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1495,(R Z6004 u104 104),Z1495,Z1495⟩,⟨(R u113 Z2576 113),(R Z6948 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3352,(R Z7617 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5070,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1762 u100 100),(R Z6218 u110 110),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2797,Z7122,Z2797,Z2797⟩,⟨Z3618,(R (R Z7818 u44 44) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4062 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z5289,Z1107,Z1107⟩,⟨Z2155,(R Z6560 u52 52),Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R (R Z7274 u104 104) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),(R Z4310 u22 22),(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z5463,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6761 u52 52),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3226 u110 110),(R (R Z7518 u88 88) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4934 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1531 90),(R Z6092 u52 52),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2635 113),(R (R Z7027 u44 44) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,(R Z7707 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z864,Z5099,Z864,Z864⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6270,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u127 Z2850 127),Z7144,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3697,(R Z7841 u52 52),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z949,Z5171,Z949,Z949⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6350 u88 88),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u49 Z2927 49),(R Z7171 u52 52),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4140,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,(R Z5340 u22 22),Z1141,Z1141⟩,⟨Z2204,(R (R Z6634 u44 44) u104 104),Z2204,Z2204⟩,⟨(R u92 Z3113 92),Z7321,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z470,Z4464,Z470,Z470⟩,⟨(R u92 Z1375 92),Z5706,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2528 113),(R Z6845 u52 52),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4990 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6153 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2732 113),(R Z7075 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3510,Z7739,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z998 92),(R Z5202 u22 22),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u48 Z2038 48),(R Z6430 u44 44),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2977,(R (R Z7208 u88 88) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u72 Z276 72),Z4202,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R Z1203 u8 8) u22 22),(R Z5367 u22 22),(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z6680 u44 44) u52 52),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3162 127),(R Z7395 u52 52),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4552,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1456,Z5836,Z1456,Z1456⟩,⟨(R u49 Z2548 49),(R Z6887 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),(R (R Z7565 u52 52) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5050 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6193,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2782 102),Z7098,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3575,(R Z7767 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1052,Z5251,Z1052,Z1052⟩,⟨Z2133,Z6532,Z2133,Z2133⟩,⟨Z3008,(R Z7245 u52 52),Z3008,Z3008⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4282 u22 22),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1274,(R Z5406 u22 22),Z1274,Z1274⟩,⟨(R Z2345 u110 110),(R Z6728 u52 52),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3197,(R Z7472 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4905 u22 22) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,(R Z6018 u52 52),Z1500,Z1500⟩,⟨(R u49 Z2606 49),(R (R Z6955 u88 88) u110 110),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3376,(R Z7626 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z5076 u22 22),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1808,Z6228,Z1808,Z1808⟩,⟨Z2806,Z7128,Z2806,Z2806⟩,⟨Z3635,(R (R (R Z7824 u44 44) u52 52) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z139,(R Z4092 u76 76),Z139,Z139⟩,⟨Z1111,Z5295,Z1111,Z1111⟩,⟨Z2165,Z6568,Z2165,Z2165⟩,⟨(R u127 Z3062 127),(R (R Z7283 u44 44) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4322,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5492,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R Z6772 u104 104),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u63 Z3233 63),(R (R Z7524 u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z676,(R (R Z4940 u22 22) u76 76),Z676,Z676⟩,⟨Z1535,Z6108,Z1535,Z1535⟩,⟨Z2684,(R Z7039 u88 88),Z2684,Z2684⟩,⟨Z3454,(R (R Z7713 u44 44) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5116,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1894 u38 38),(R Z6278 u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2874,(R (R Z7153 u44 44) u104 104),Z2874,Z2874⟩,⟨Z3706,(R (R Z7846 u44 44) u52 52),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,Z5178,Z964,Z964⟩,⟨Z1989,(R (R Z6374 u88 88) u104 104),Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R Z7181 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R Z5346 u22 22),Z1167,Z1167⟩,⟨Z2218,(R (R Z6642 u52 52) u104 104),Z2218,Z2218⟩,⟨(R u92 Z3117 92),(R Z7349 u110 110),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R Z484 u26 26),Z4492,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5733,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2532 113),(R Z6853 u52 52),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R (R Z7551 u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z723 u110 110),(R Z5004 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6162,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R Z7082 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3522,(R Z7753 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3845,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,(R Z5207 u22 22),Z1006,Z1006⟩,⟨Z2107,Z6444,Z2107,Z2107⟩,⟨(R Z2990 u26 26),(R (R Z7212 u52 52) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u72 Z285 72),Z4242,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1248,(R Z5372 u22 22),Z1248,Z1248⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6688 u44 44),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3166 127),(R Z7410 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4654,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5867,Z1471,Z1471⟩,⟨(R u113 Z2568 113),Z6895,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R Z3316 u112 112),(R Z7592 u44 44),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z751 79),Z5058,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6200,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2789 102),(R Z7102 u44 44),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3591,(R (R Z7788 u44 44) u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1059,Z5260,Z1059,Z1059⟩,⟨Z2141,(R Z6542 u104 104),Z2141,Z2141⟩,⟨Z3012,(R Z7252 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z344 79),(R Z4290 u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z5415 u22 22),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u48 Z2352 48),Z6739,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3203,(R Z7491 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z643,(R Z4916 u76 76),Z643,Z643⟩,⟨Z1516,Z6050,Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R Z6987 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3413,(R Z7631 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5082 u22 22),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u100 100),(R Z6238 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7132 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3654,(R (R Z7828 u104 104) u110 110),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4100 u76 76),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1121,Z5310,Z1121,Z1121⟩,⟨Z2172,(R Z6590 u52 52),Z2172,Z2172⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z7287 u52 52) u110 110),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z437 65),Z4346,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1333 90),Z5602,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2509 49),(R Z6788 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R (R Z7528 u52 52) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z683,(R (R Z4946 u22 22) u76 76),Z683,Z683⟩,⟨(R u90 Z1539 90),Z6118,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2695,(R Z7049 u110 110),Z2695,Z2695⟩,⟨Z3462,(R Z7717 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u90 Z908 90),Z5131,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1901 102),Z6290,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2884 u52 52),(R Z7157 u104 104),(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3721,(R Z7852 u52 52),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z5190,Z969,Z969⟩,⟨Z2015,(R (R Z6386 u88 88) u110 110),Z2015,Z2015⟩,⟨(R u113 Z2952 113),Z7187,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,Z4172,Z247,Z247⟩,⟨(R Z1176 u88 88),(R Z5352 u22 22),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2229,(R Z6652 u104 104),Z2229,Z2229⟩,⟨(R u63 Z3126 63),Z7360,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4522,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 Z1429 92),Z5742,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2536 113),(R Z6868 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R Z7556 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5010 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1627 u28 28),Z6170,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2755,(R (R Z7088 u88 88) u104 104),Z2755,Z2755⟩,⟨Z3547,Z7758,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1016 92),Z5215,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2113,Z6502,Z2113,Z2113⟩,⟨Z2997,(R Z7220 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R Z4256 u22 22),(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R Z1260 u26 26),(R Z5394 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2318 u47 47),(R Z6696 u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3183,(R Z7448 u44 44),Z3183,Z3183⟩⟩,⟨⟨Z576,Z4704,Z576,Z576⟩,⟨Z1490,Z5966,Z1490,Z1490⟩,⟨(R u113 Z2572 113),(R Z6903 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,Z7604,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),Z5065,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1712,Z6210,Z1712,Z1712⟩,⟨(R u102 Z2793 102),Z7118,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3614,(R (R Z7800 u52 52) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3915,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1071,Z5266,Z1071,Z1071⟩,⟨Z2145,(R Z6552 u44 44),Z2145,Z2145⟩,⟨(R u63 Z3036 63),(R Z7262 u52 52),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4302 u22 22),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u90 Z1321 90),Z5447,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u48 Z2361 48),Z6747,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3218,(R Z7500 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z648 79),(R Z4922 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1527 90),(R Z6084 u44 44),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2624 113),Z6999,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,(R Z7693 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5087 u22 22),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1822 36),Z6252,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2841 127),(R Z7138 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3668,(R Z7832 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4116 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1125 u88 88),(R Z5316 u22 22),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2182,(R Z6610 u44 44),Z2182,Z2182⟩,⟨(R (R (R Z3097 u28 28) u44 44) u52 52),(R Z7293 u88 88),(R (R (R Z3097 u28 28) u44 44) u52 52),(R (R (R Z3097 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z447 65),Z4364,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5631,Z1355,Z1355⟩,⟨(R u49 Z2514 49),(R (R Z6799 u88 88) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R Z7533 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,(R (R Z4951 u22 22) u76 76),Z691,Z691⟩,⟨(R u90 Z1543 90),Z6132,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R Z2699 u100 100),Z7057,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3488,(R Z7725 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z934,Z5140,Z934,Z934⟩,⟨(R u102 Z1957 102),Z6312,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2907 u88 88),Z7162,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z939,Z5147,Z939,Z939⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6340 u52 52),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2912,(R (R Z7167 u52 52) u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1130,(R Z5324 u22 22),Z1130,Z1130⟩,⟨(R Z2188 u110 110),Z6628,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u92 Z3110 92),(R (R Z7315 u44 44) u88 88),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z459,Z4450,Z459,Z459⟩,⟨(R Z1366 u28 28),Z5662,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2525 113),(R Z6836 u52 52),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R (R Z7543 u52 52) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z697,(R Z4965 u76 76),Z697,Z697⟩,⟨Z1553,Z6148,Z1553,Z1553⟩,⟨(R u49 Z2719 49),Z7071,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R Z7734 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R Z5197 u22 22),Z982,Z982⟩,⟨Z2029,Z6408,Z2029,Z2029⟩,⟨Z2961,(R Z7204 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4190 u22 22),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1189,(R Z5362 u22 22),Z1189,Z1189⟩,⟨Z2241,Z6670,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7382 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5829,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨Z2541,(R Z6881 u52 52),Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R (R (R Z7561 u52 52) u88 88) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5041 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u92 Z1644 92),Z6182,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7094 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3560,(R (R Z7763 u52 52) u110 110),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u22 22),Z5246,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2125,(R Z6524 u52 52),Z2125,Z2125⟩,⟨Z3005,(R Z7241 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4270 u22 22),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1268 90),(R Z5401 u22 22),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2342 u110 110),(R Z6706 u52 52),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3194,(R (R Z7469 u44 44) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4728,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1496,(R Z6010 u44 44),Z1496,Z1496⟩,⟨(R u113 Z2577 113),(R Z6949 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3372,(R Z7620 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z764 15),Z5072,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1765,(R Z6222 u52 52),Z1765,Z1765⟩,⟨(R u102 Z2798 102),(R Z7123 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3619,(R (R Z7820 u52 52) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5290,Z1108,Z1108⟩,⟨Z2156,Z6562,Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R (R Z7275 u52 52) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R Z4312 u22 22),(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5481,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6762,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3227 u110 110),(R (R Z7519 u52 52) u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4936 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1532 90),Z6102,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2636 113),(R (R Z7028 u44 44) u52 52),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3446,(R Z7708 u110 110),Z3446,Z3446⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5100,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6272,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u127 Z2852 127),(R Z7145 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R (R (R Z7843 u44 44) u52 52) u110 110),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z950,Z5173,Z950,Z950⟩,⟨Z1977,(R Z6358 u88 88),Z1977,Z1977⟩,⟨(R u49 Z2929 49),(R Z7174 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4144,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,(R Z5341 u22 22),Z1142,Z1142⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6636 u44 44) u104 104),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3114,Z7331,Z3114,Z3114⟩⟩,⟨⟨Z472,Z4466,Z472,Z472⟩,⟨(R u92 Z1376 92),Z5725,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2529 113),Z6846,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7548 u88 88) u104 104) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4991 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6154 u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2733 113),(R Z7077 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,(R (R Z7749 u44 44) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R Z5203 u22 22),Z999,Z999⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z6432 u44 44),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z2986,(R Z7209 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4204,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨(R Z1204 u22 22),(R Z5368 u22 22),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6682 u44 44),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3163 127),(R Z7400 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4640,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,Z5846,Z1464,Z1464⟩,⟨(R u49 Z2549 49),Z6888,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),(R Z7566 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5054 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6194,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2783,Z7099,Z2783,Z2783⟩,⟨Z3578,Z7768,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1053,Z5252,Z1053,Z1053⟩,⟨Z2134,Z6536,Z2134,Z2134⟩,⟨(R u90 Z3009 90),Z7246,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4284 u22 22),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R Z5407 u22 22),Z1280,Z1280⟩,⟨Z2347,Z6735,Z2347,Z2347⟩,⟨Z3198,(R (R Z7479 u44 44) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),(R Z4909 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,Z6030,Z1503,Z1503⟩,⟨(R u49 Z2607 49),(R (R Z6956 u52 52) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3378,(R (R Z7627 u52 52) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z787 79),(R Z5077 u22 22),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1809,Z6230,Z1809,Z1809⟩,⟨(R u63 Z2811 63),Z7129,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3637,(R (R Z7825 u44 44) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,(R Z4094 u76 76),Z141,Z141⟩,⟨Z1112,Z5297,Z1112,Z1112⟩,⟨Z2166,(R Z6582 u44 44),Z2166,Z2166⟩,⟨(R u127 Z3063 127),(R (R Z7284 u44 44) u52 52),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4326,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5493,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z6774 u44 44),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 Z3237 63),(R Z7525 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z677,(R (R Z4941 u22 22) u76 76),Z677,Z677⟩,⟨Z1536,Z6110,Z1536,Z1536⟩,⟨Z2686,Z7043,Z2686,Z2686⟩,⟨Z3456,(R (R Z7714 u104 104) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u90 Z901 90),Z5124,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1896 u38 38),(R Z6282 u52 52),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2875,(R (R Z7154 u104 104) u110 110),Z2875,Z2875⟩,⟨Z3708,(R (R Z7847 u44 44) u52 52),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z965,Z5182,Z965,Z965⟩,⟨Z1990,(R Z6378 u88 88),Z1990,Z1990⟩,⟨(R u113 Z2943 113),(R Z7183 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4162,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,(R Z5349 u22 22),Z1168,Z1168⟩,⟨Z2219,(R (R Z6644 u52 52) u104 104),Z2219,Z2219⟩,⟨Z3118,(R Z7355 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u90 Z491 90),Z4496,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5735,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2533 113),(R (R Z6864 u44 44) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R (R Z7552 u44 44) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5005 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6164,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),(R Z7084 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,(R Z7754 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1010 92),Z5209,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2108,Z6448,Z2108,Z2108⟩,⟨(R Z2991 u26 26),(R Z7213 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4248,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1256 u26 26),(R Z5390 u22 22),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2295,(R (R Z6690 u52 52) u110 110),Z2295,Z2295⟩,⟨Z3175,Z7412,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),Z4688,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5872,Z1478,Z1478⟩,⟨(R u113 Z2569 113),(R Z6896 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R Z7594 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z5060,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6202,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2790,(R Z7103 u110 110),Z2790,Z2790⟩,⟨Z3596,(R Z7794 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1063,Z5261,Z1063,Z1063⟩,⟨Z2142,(R Z6544 u104 104),Z2142,Z2142⟩,⟨Z3018,(R Z7254 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R Z4292 u22 22),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5416 u22 22),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2355,(R Z6741 u104 104),Z2355,Z2355⟩,⟨Z3208,(R (R Z7494 u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),(R Z4918 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6058,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2621 113),(R Z6989 u52 52),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3415,Z7632,Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5083 u22 22),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1815 u100 100),Z6242,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),(R Z7133 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3656,(R (R Z7829 u104 104) u110 110),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4104 u76 76),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1122,Z5311,Z1122,Z1122⟩,⟨Z2176,(R Z6592 u52 52),Z2176,Z2176⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7290 u52 52),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4350,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1334 90),Z5605,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2510 49),(R Z6795 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R Z7529 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,(R (R Z4947 u22 22) u76 76),Z688,Z688⟩,⟨Z1540,Z6125,Z1540,Z1540⟩,⟨(R Z2696 u100 100),Z7051,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3463,(R Z7719 u110 110),Z3463,Z3463⟩⟩,⟨⟨Z913,Z5135,Z913,Z913⟩,⟨(R u102 Z1906 102),Z6292,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2886,(R Z7158 u44 44),Z2886,Z2886⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z5191,Z970,Z970⟩,⟨(R Z2024 u104 104),(R (R Z6388 u88 88) u110 110),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7188 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z4178,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R Z1177 u88 88),(R Z5355 u22 22),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2236,(R Z6654 u44 44),Z2236,Z2236⟩,⟨(R u63 Z3127 63),(R Z7367 u52 52),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z503,Z4524,Z503,Z503⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5750,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2537 113),(R (R Z6874 u44 44) u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7557 u44 44) u88 88) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5029 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1628 u28 28),Z6172,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R Z2774 u38 38),(R Z7089 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3553,(R (R Z7759 u44 44) u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1019 u88 88),Z5220,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2115,Z6504,Z2115,Z2115⟩,⟨(R u90 Z2998 90),(R Z7222 u44 44),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4262 u22 22),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1262 90),(R Z5395 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2319 u47 47),(R Z6698 u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3186,Z7453,Z3186,Z3186⟩⟩,⟨⟨(R Z587 u44 44),Z4706,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1491,(R Z5974 u88 88),Z1491,Z1491⟩,⟨(R u113 Z2573 113),Z6907,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,Z7611,Z3325,Z3325⟩⟩,⟨⟨Z758,Z5066,Z758,Z758⟩,⟨(R Z1737 u38 38),Z6212,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2794,Z7119,Z2794,Z2794⟩,⟨Z3615,(R Z7801 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4052 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1072,Z5267,Z1072,Z1072⟩,⟨Z2146,(R Z6554 u110 110),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z7265 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R Z4304 u22 22),(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u90 Z1322 90),Z5453,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u48 Z2364 48),Z6753,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3221,(R Z7512 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z656 79),(R Z4926 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1528,(R Z6086 u110 110),Z1528,Z1528⟩,⟨(R u113 Z2632 113),(R (R Z7017 u44 44) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,(R Z7694 u52 52),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5090,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1825 36),Z6254,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2846 127),(R Z7140 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3680,(R (R Z7833 u44 44) u110 110),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4120 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1126 u88 88),(R Z5319 u22 22),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2183 u110 110),(R Z6612 u44 44),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u92 Z3101 92),Z7296,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u65 Z449 65),Z4366,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,Z5651,Z1356,Z1356⟩,⟨(R u49 Z2515 49),(R (R Z6801 u44 44) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R (R Z7534 u44 44) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R Z4953 u76 76),Z692,Z692⟩,⟨(R u90 Z1544 90),Z6136,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2700,(R Z7061 u104 104),Z2700,Z2700⟩,⟨Z3489,(R Z7726 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z935,Z5141,Z935,Z935⟩,⟨(R u102 Z1960 102),(R Z6330 u44 44),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7163 u44 44) u110 110),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,Z5167,Z940,Z940⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6344,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u49 Z2920 49),(R Z7169 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1135,(R Z5325 u22 22),Z1135,Z1135⟩,⟨Z2189,(R Z6630 u104 104),Z2189,Z2189⟩,⟨Z3111,(R (R Z7317 u52 52) u88 88),Z3111,Z3111⟩⟩,⟨⟨Z460,Z4452,Z460,Z460⟩,⟨(R u92 Z1369 92),Z5692,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2526 113),(R Z6841 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R Z7545 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z705,(R Z4980 u76 76),Z705,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6150 u44 44),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2727 113),Z7072,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R Z7736 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5200 u22 22),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6410,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨Z2965,(R Z7205 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),(R Z4192 u22 22),(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨Z1191,(R Z5365 u22 22),Z1191,Z1191⟩,⟨Z2271,(R (R Z6674 u44 44) u110 110),Z2271,Z2271⟩,⟨(R u127 Z3153 127),(R (R Z7388 u44 44) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4548,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1447,Z5831,Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z6882 u52 52),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7563 u88 88) u110 110),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5046 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u92 Z1645 92),Z6184,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7096,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3561,(R Z7765 u110 110),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1048 u22 22),Z5247,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2130,Z6526,Z2130,Z2130⟩,⟨(R u90 Z3006 90),(R Z7243 u44 44),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4271 u22 22),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 Z1271 90),(R Z5402 u22 22),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2343 u110 110),(R Z6708 u52 52),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3195,(R (R Z7470 u104 104) u110 110),Z3195,Z3195⟩⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨Z1497,(R Z6012 u44 44),Z1497,Z1497⟩,⟨Z2593,(R (R Z6952 u88 88) u104 104),Z2593,Z2593⟩,⟨Z3373,Z7622,Z3373,Z3373⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5073 u22 22),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u36 Z1770 36),(R Z6224 u52 52),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u102 Z2799 102),(R Z7124 u110 110),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3620,(R Z7821 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4072 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1109,Z5291,Z1109,Z1109⟩,⟨(R Z2162 u44 44),Z6564,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3057 127),(R Z7276 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4318,Z406,Z406⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5485,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u48 Z2468 48),Z6763,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R Z3228 u110 110),(R Z7521 u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z669,(R (R Z4937 u22 22) u76 76),Z669,Z669⟩,⟨(R u90 Z1533 90),Z6104,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2645,(R (R Z7031 u52 52) u110 110),Z2645,Z2645⟩,⟨Z3451,(R Z7709 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5101,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z6274 u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2855,(R Z7148 u110 110),Z2855,Z2855⟩,⟨Z3703,(R (R Z7844 u44 44) u110 110),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,Z5175,Z960,Z960⟩,⟨Z1978,(R Z6362 u88 88),Z1978,Z1978⟩,⟨(R u49 Z2930 49),Z7177,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4146,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,(R Z5344 u22 22),Z1145,Z1145⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z6638 u104 104) u110 110),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u92 Z3115 92),(R Z7346 u104 104),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R Z480 u26 26),Z4468,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1393,Z5729,Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R Z6849 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),(R (R (R Z7549 u52 52) u88 88) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z5000 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6158 u52 52),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2738 113),(R Z7078 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3519,(R (R Z7751 u52 52) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1004 92),(R Z5205 u22 22),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2083,(R Z6434 u110 110),Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R (R Z7210 u44 44) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u102 Z283 102),Z4210,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1235,(R Z5370 u22 22),Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6684 u44 44),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3164 127),(R (R Z7406 u44 44) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4644,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,Z5851,Z1465,Z1465⟩,⟨(R u49 Z2550 49),Z6891,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),(R Z7585 u52 52),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5055 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6196,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2787 102),(R Z7100 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3579,(R (R Z7777 u44 44) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1057,Z5255,Z1057,Z1057⟩,⟨Z2135,Z6538,Z2135,Z2135⟩,⟨(R u90 Z3010 90),Z7247,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4286 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R Z5409 u22 22),Z1287,Z1287⟩,⟨(R u48 Z2349 48),Z6737,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3200,(R Z7486 u52 52),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z631 15),(R Z4910 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1504,Z6034,Z1504,Z1504⟩,⟨(R u49 Z2608 49),Z6970,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3380,(R Z7629 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R Z5080 u22 22),(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R Z1812 u100 100),Z6232,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),(R Z7130 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R (R Z7826 u44 44) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4096 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1119,Z5298,Z1119,Z1119⟩,⟨Z2170,(R Z6584 u44 44),Z2170,Z2170⟩,⟨Z3068,(R Z7285 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),Z4327,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1331 90),Z5507,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6776 u52 52),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 Z3241 63),(R (R Z7526 u44 44) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z681,(R (R Z4944 u22 22) u76 76),Z681,Z681⟩,⟨(R u90 Z1537 90),Z6112,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2688,(R Z7046 u104 104),Z2688,Z2688⟩,⟨Z3458,(R (R Z7715 u52 52) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u90 Z904 90),Z5126,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1899 102),Z6286,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2880 u52 52),(R (R Z7155 u52 52) u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3716,(R (R Z7849 u52 52) u110 110),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z966,Z5184,Z966,Z966⟩,⟨(R Z2001 u47 47),(R (R Z6382 u44 44) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2946 113),(R Z7185 u52 52),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4168,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1171,(R Z5350 u22 22),Z1171,Z1171⟩,⟨Z2223,(R Z6646 u104 104),Z2223,Z2223⟩,⟨Z3124,(R Z7357 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z492,Z4508,Z492,Z492⟩,⟨(R u92 Z1425 92),Z5736,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u113 Z2534 113),(R (R Z6866 u52 52) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R (R Z7553 u88 88) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5006 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,Z6166,Z1606,Z1606⟩,⟨(R u113 Z2745 113),(R Z7085 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,(R Z7755 u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1011 92),Z5210,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2110,Z6494,Z2110,Z2110⟩,⟨Z2994,(R Z7214 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u72 Z287 72),Z4250,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1257 u26 26),(R Z5391 u22 22),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2300,(R (R Z6692 u52 52) u110 110),Z2300,Z2300⟩,⟨Z3177,(R Z7439 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),Z4692,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R Z5942 u52 52),Z1481,Z1481⟩,⟨(R u113 Z2570 113),(R Z6897 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,Z7595,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z754 79),Z5061,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6204,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2791 102),(R Z7104 u52 52),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3602,(R Z7795 u52 52),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,Z5262,Z1064,Z1064⟩,⟨Z2143,Z6546,Z2143,Z2143⟩,⟨(R u63 Z3024 63),Z7255,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4294 u22 22),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5417 u22 22),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2358,(R Z6745 u52 52),Z2358,Z2358⟩,⟨Z3212,(R (R Z7496 u44 44) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z646 79),(R Z4920 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6062,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2622 113),(R Z6994 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,(R Z7690 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5085 u22 22),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,Z6244,Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z7134 u52 52),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3661,(R (R Z7830 u52 52) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4110 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1123 u88 88),(R Z5314 u22 22),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2177,Z6596,Z2177,Z2177⟩,⟨(R (R (R Z3095 u28 28) u44 44) u52 52),(R Z7291 u52 52),(R (R (R Z3095 u28 28) u44 44) u52 52),(R (R (R Z3095 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z4358,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1339 90),Z5607,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2511 49),(R Z6796 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z7530 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,(R (R Z4949 u22 22) u76 76),Z689,Z689⟩,⟨Z1541,Z6126,Z1541,Z1541⟩,⟨(R Z2697 u100 100),(R Z7054 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3465,(R (R Z7723 u44 44) u110 110),Z3465,Z3465⟩⟩,⟨⟨Z917,Z5136,Z917,Z917⟩,⟨Z1923,Z6306,Z1923,Z1923⟩,⟨Z2896,(R Z7159 u110 110),Z2896,Z2896⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3814,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R Z5193 u22 22),Z971,Z971⟩,⟨(R Z2025 u104 104),(R (R Z6390 u52 52) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7195 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4184,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1179 u88 88),(R Z5356 u22 22),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2237,(R Z6656 u44 44),Z2237,Z2237⟩,⟨(R u63 Z3128 63),(R (R Z7378 u44 44) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4536,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5751,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2538 113),(R (R Z6875 u44 44) u52 52),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7558 u44 44) u52 52) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5033 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1629 u28 28),Z6174,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2775 u22 22),(R (R Z7090 u44 44) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3555,(R (R Z7760 u44 44) u52 52),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5221,Z1023,Z1023⟩,⟨Z2116,(R Z6514 u44 44),Z2116,Z2116⟩,⟨(R u90 Z3001 90),Z7225,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4264 u22 22),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1264 90),(R Z5396 u22 22),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,(R Z6700 u110 110),Z2338,Z2338⟩,⟨Z3188,(R Z7461 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4708,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1493,Z5990,Z1493,Z1493⟩,⟨(R u113 Z2574 113),(R Z6914 u52 52),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3326,(R (R Z7613 u44 44) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z759 15),Z5067,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1755 102),(R Z6214 u44 44),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u102 Z2795 102),Z7120,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3616,(R (R Z7808 u44 44) u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4058 u22 22) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1074,Z5286,Z1074,Z1074⟩,⟨Z2153,(R Z6556 u110 110),Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R Z7272 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4306 u22 22),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u90 Z1323 90),Z5456,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2367,(R Z6757 u104 104),Z2367,Z2367⟩,⟨(R Z3224 u110 110),(R (R Z7515 u88 88) u104 104),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4929 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1529,(R Z6088 u110 110),Z1529,Z1529⟩,⟨(R u113 Z2633 113),(R (R Z7018 u104 104) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,(R Z7702 u52 52),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5091,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1831 36),Z6256,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2847 127),(R Z7141 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3683,(R Z7836 u44 44),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4122,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1127,(R Z5320 u22 22),Z1127,Z1127⟩,⟨(R Z2184 u110 110),(R Z6616 u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3105,(R Z7307 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z450 65),Z4368,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1362 u28 28),Z5655,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2518 49),(R (R Z6803 u52 52) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R (R Z7536 u52 52) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,(R Z4955 u76 76),Z693,Z693⟩,⟨(R u90 Z1545 90),Z6140,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2705 49),(R Z7063 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,(R (R Z7727 u52 52) u110 110),Z3491,Z3491⟩⟩,⟨⟨Z936,Z5143,Z936,Z936⟩,⟨(R u102 Z1969 102),(R Z6332 u44 44),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7164 u44 44) u52 52),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z948,Z5169,Z948,Z948⟩,⟨(R (R u102 Z1975 102) u110 110),Z6348,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u49 Z2921 49),(R Z7170 u52 52),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4138,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1136,(R Z5326 u22 22),Z1136,Z1136⟩,⟨Z2203,(R Z6632 u104 104),Z2203,Z2203⟩,⟨(R u92 Z3112 92),(R Z7319 u88 88),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z463,Z4458,Z463,Z463⟩,⟨(R u92 Z1370 92),Z5701,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2527 113),(R Z6843 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R (R Z7546 u88 88) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z718,(R Z4988 u76 76),Z718,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6152 u44 44),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2731 113),Z7074,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R Z7738 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5201 u22 22),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u36 Z2036 36),Z6416,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2976,(R Z7207 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z275 72),Z4194,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1200,(R Z5366 u22 22),Z1200,Z1200⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R Z6678 u44 44) u52 52),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3154 127),(R (R Z7389 u44 44) u52 52),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4550,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1452,Z5835,Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z6884,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R (R Z7564 u52 52) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5048 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1656 u88 88),Z6190,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2781,Z7097,Z2781,Z2781⟩,⟨Z3572,(R Z7766 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,Z5250,Z1051,Z1051⟩,⟨Z2131,Z6528,Z2131,Z2131⟩,⟨(R u90 Z3007 90),(R Z7244 u110 110),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4272 u22 22),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1273,(R Z5405 u22 22),Z1273,Z1273⟩,⟨(R Z2344 u110 110),Z6712,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3196,(R (R Z7471 u52 52) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z620 15),(R Z4904 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1499,(R Z6016 u110 110),Z1499,Z1499⟩,⟨Z2594,(R (R Z6954 u44 44) u88 88),Z2594,Z2594⟩,⟨Z3375,(R (R Z7624 u44 44) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5075 u22 22),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1783,Z6226,Z1783,Z1783⟩,⟨Z2801,(R Z7125 u52 52),Z2801,Z2801⟩,⟨Z3632,(R (R (R Z7823 u44 44) u104 104) u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4076 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1110,Z5293,Z1110,Z1110⟩,⟨Z2164,Z6566,Z2164,Z2164⟩,⟨(R u127 Z3061 127),(R Z7277 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4320,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5491,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z6768,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R Z3229 u110 110),(R Z7522 u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z671,(R (R Z4939 u22 22) u76 76),Z671,Z671⟩,⟨Z1534,Z6106,Z1534,Z1534⟩,⟨Z2678,(R Z7034 u52 52),Z2678,Z2678⟩,⟨Z3452,(R Z7712 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z887 u22 22),Z5115,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1871,(R Z6276 u44 44),Z1871,Z1871⟩,⟨Z2859,(R Z7152 u104 104),Z2859,Z2859⟩,⟨Z3704,(R (R Z7845 u44 44) u110 110),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z5177,Z961,Z961⟩,⟨Z1983,(R Z6366 u88 88),Z1983,Z1983⟩,⟨(R u49 Z2932 49),Z7178,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4148,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,(R Z5345 u22 22),Z1154,Z1154⟩,⟨Z2217,(R (R Z6640 u104 104) u110 110),Z2217,Z2217⟩,⟨(R u92 Z3116 92),(R Z7348 u44 44),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R Z483 u26 26),Z4472,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5731,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2531 113),(R Z6851 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R (R Z7550 u88 88) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z722 u110 110),(R Z5001 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6160 u52 52),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R Z7079 u52 52),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,(R Z7752 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1005 92),(R Z5206 u22 22),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2096,(R Z6440 u52 52),Z2096,Z2096⟩,⟨(R Z2989 u26 26),(R (R Z7211 u88 88) u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u72 Z284 72),Z4234,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1247,(R Z5371 u22 22),Z1247,Z1247⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6686 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3165 127),(R (R Z7408 u52 52) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4648,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5856,Z1470,Z1470⟩,⟨(R u49 Z2551 49),(R Z6894 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),(R Z7590 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5057 u22 22),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6198,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2788,Z7101,Z2788,Z2788⟩,⟨Z3589,(R (R Z7779 u52 52) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1058,Z5257,Z1058,Z1058⟩,⟨Z2136,Z6540,Z2136,Z2136⟩,⟨(R u90 Z3011 90),Z7248,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4288 u22 22),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5411 u22 22),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u48 Z2351 48),Z6738,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3201,(R Z7490 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),(R Z4914 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z6038,Z1510,Z1510⟩,⟨(R u49 Z2609 49),(R Z6985 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,(R Z7630 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z811,(R Z5081 u22 22),Z811,Z811⟩,⟨(R Z1813 u100 100),Z6234,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),Z7131,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,(R (R (R Z7827 u52 52) u104 104) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4098 u76 76),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1120,Z5302,Z1120,Z1120⟩,⟨Z2171,(R Z6588 u110 110),Z2171,Z2171⟩,⟨Z3071,(R Z7286 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),Z4342,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1332 90),Z5601,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z6785,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7527 u88 88) u110 110),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z682,(R (R Z4945 u22 22) u76 76),Z682,Z682⟩,⟨(R u90 Z1538 90),(R Z6114 u88 88),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2694 u100 100),(R Z7048 u44 44),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3460,(R Z7716 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u90 Z905 90),Z5127,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1900 102),Z6288,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2883,(R Z7156 u104 104),Z2883,Z2883⟩,⟨Z3719,(R (R Z7850 u52 52) u110 110),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,Z5186,Z967,Z967⟩,⟨(R Z2002 u47 47),(R (R Z6384 u44 44) u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2947 113),Z7186,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,Z4170,Z244,Z244⟩,⟨Z1174,(R Z5351 u22 22),Z1174,Z1174⟩,⟨Z2224,(R Z6650 u104 104),Z2224,Z2224⟩,⟨(R u63 Z3125 63),(R Z7359 u52 52),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4512,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1427 92),Z5737,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2535 113),(R Z6867 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7554 u52 52) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5009 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1620,Z6168,Z1620,Z1620⟩,⟨Z2753,(R Z7087 u88 88),Z2753,Z2753⟩,⟨Z3536,(R Z7756 u52 52),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1012,Z5211,Z1012,Z1012⟩,⟨Z2112,Z6500,Z2112,Z2112⟩,⟨(R u90 Z2995 90),Z7217,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R Z4254 u22 22),(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1259 u26 26),(R Z5392 u22 22),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2312,(R Z6694 u110 110),Z2312,Z2312⟩,⟨Z3182,Z7445,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z557 79),Z4698,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,Z5962,Z1482,Z1482⟩,⟨(R u113 Z2571 113),(R Z6898 u52 52),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3323,Z7596,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z755 79),Z5062,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6206 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2792,Z7106,Z2792,Z2792⟩,⟨Z3613,(R (R Z7798 u44 44) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1070,Z5265,Z1070,Z1070⟩,⟨Z2144,Z6548,Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z7256,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4296 u22 22),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u90 Z1320 90),Z5436,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u48 Z2360 48),Z6746,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3214,(R (R Z7498 u52 52) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4921 u22 22) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6082 u44 44),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2623 113),(R Z6998 u52 52),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,(R Z7692 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5086 u22 22),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1819 36),Z6250,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2840 127),Z7136,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3665,(R (R Z7831 u52 52) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z194,(R Z4112 u76 76),Z194,Z194⟩,⟨(R Z1124 u88 88),(R Z5315 u22 22),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2178,Z6600,Z2178,Z2178⟩,⟨(R (R (R Z3096 u28 28) u44 44) u52 52),Z7292,(R (R (R Z3096 u28 28) u44 44) u52 52),(R (R (R Z3096 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z446 65),Z4362,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z5629,Z1341,Z1341⟩,⟨(R u49 Z2512 49),(R Z6797 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3251 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,(R (R Z4950 u22 22) u76 76),Z690,Z690⟩,⟨Z1542,Z6130,Z1542,Z1542⟩,⟨(R Z2698 u100 100),Z7055,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3467,(R (R Z7724 u44 44) u52 52),Z3467,Z3467⟩⟩,⟨⟨Z922,Z5137,Z922,Z922⟩,⟨(R u102 Z1956 102),Z6310,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2906 u104 104),(R Z7160 u52 52),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R Z5195 u22 22),Z973,Z973⟩,⟨(R Z2027 u104 104),(R Z6396 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7199 u52 52),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4186,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z5360 u22 22),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2238,(R Z6664 u52 52),Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R (R Z7379 u104 104) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4542,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5825,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2539 113),(R Z6876 u44 44),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3271 63),(R (R Z7559 u44 44) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5035 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1630,Z6176,Z1630,Z1630⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7091 u88 88) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3557,(R Z7761 u44 44),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1044 u22 22),Z5236,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2119,(R Z6516 u44 44),Z2119,Z2119⟩,⟨Z3003,Z7226,Z3003,Z3003⟩⟩,⟨⟨Z300,(R Z4266 u22 22),Z300,Z300⟩,⟨(R u90 Z1265 90),(R Z5398 u22 22),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,(R Z6702 u52 52),Z2339,Z2339⟩,⟨Z3192,(R Z7463 u44 44),Z3192,Z3192⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4722,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1494,Z5992,Z1494,Z1494⟩,⟨(R u113 Z2575 113),(R Z6929 u52 52),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,(R (R Z7615 u52 52) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),Z5068,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1756 102),(R Z6216 u44 44),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u102 Z2796 102),(R Z7121 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3617,(R (R Z7812 u52 52) u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4060 u22 22) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,Z5287,Z1075,Z1075⟩,⟨Z2154,(R Z6558 u52 52),Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R (R Z7273 u44 44) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R Z4308 u22 22),(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u90 Z1324 90),Z5457,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6759 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3225,(R (R Z7517 u44 44) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z658 79),(R Z4930 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1530,(R Z6090 u52 52),Z1530,Z1530⟩,⟨(R u113 Z2634 113),(R (R Z7019 u52 52) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R Z7705 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5095,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6262,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u127 Z2849 127),Z7143,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3684,(R Z7839 u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4126 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1128 u88 88),(R Z5321 u22 22),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2185 u110 110),(R Z6618 u52 52),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u92 Z3106 92),(R Z7309 u88 88),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u65 Z452 65),Z4426,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1363 u28 28),Z5656,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2519 49),(R Z6815 u52 52),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3255 127),(R (R Z7539 u88 88) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,(R Z4959 u76 76),Z694,Z694⟩,⟨Z1546,(R Z6142 u104 104),Z1546,Z1546⟩,⟨(R u49 Z2706 49),(R Z7068 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R Z7730 u52 52),Z3493,Z3493⟩⟩,⟨⟨Z937,Z5145,Z937,Z937⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z6334 u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7165 u44 44),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30786 ok30786)
