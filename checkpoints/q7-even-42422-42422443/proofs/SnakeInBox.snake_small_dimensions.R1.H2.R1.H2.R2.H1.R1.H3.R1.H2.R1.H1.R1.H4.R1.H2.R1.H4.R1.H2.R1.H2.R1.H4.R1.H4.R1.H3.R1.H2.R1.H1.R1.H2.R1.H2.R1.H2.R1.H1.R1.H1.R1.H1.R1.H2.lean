import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 1135023662652096588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717199) (lf 11408850980) (lf 131405532717199) (lf 131405532717199)) (lf 16712114419)) (node (node (lf 92919001325701) (lf 9297996761853464100880) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384971431) (lf 909808494965243924) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 7453367402570055188518) (lf 118211661586583) (lf 118211661586583)) (lf 2072701)) (node (node (lf 87970662170764) (lf 1008898681950502940) (lf 87970662170764) (lf 87970662170764)) (node (lf 12953526441) (lf 666607515668217864) (lf 12953526441) (lf 12953526441)) (node (lf 12987084341976450695200) (lf 101167015591986) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326217)) (node (node (lf 6107389979) (lf 8265123222106065813544) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504384708614) (lf 7231952416195958210572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361843598295080) (lf 8707908145663846449220) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3342661))) (node (node (node (lf 873778601320824964) (lf 954870333050617872) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 26940786663433) (lf 8043735292514105196622) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033618231379) (lf 990893079265738788) (lf 50033618231379) (lf 50033618231379)) (lf 8121147479)) (node (node (lf 11476885643) (lf 117657408552976) (lf 11476885643) (lf 11476885643)) (node (lf 1466515) (lf 14966636582) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675210) (lf 11408900138) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153060609606910172)) (node (node (lf 7748434236364146507923) (lf 123151745384476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 91268592222216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 8707773031077955321912) (lf 1925349) (lf 1925349)) (lf 3473693)) (node (node (lf 85837127663780156267462668) (lf 123156980039726) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15570878600) (lf 8117477196528920117260) (lf 15570878600) (lf 15570878600)) (node (lf 15906726091) (lf 15570108496) (lf 15906726091) (lf 15906726091)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 1597516) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 123159530176596) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056095482002) (lf 13288128548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 113643749955258445950943288)) (node (node (lf 5301739535) (lf 9297915701458217795608) (lf 5301739535) (lf 5301739535)) (node (lf 16376021140) (lf 1004413780731969604) (lf 16376021140) (lf 16376021140)) (node (lf 68725987057749) (lf 1044936275599491120) (lf 68725987057749) (lf 68725987057749)) (lf 2056431)) (node (node (lf 5838675991) (lf 15033171996) (lf 5838675991) (lf 5838675991)) (node (lf 35738222010417) (lf 9127297032) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693637) (lf 1098986069003108412) (lf 7315693637) (lf 7315693637)) (lf 3244331)) (node (node (lf 1269911) (lf 954868679756578880) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 9932505108) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 138554371817700) (lf 3359067))) (node (node (node (lf 1122313) (lf 83572547584016) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422538) (lf 9298276025712291807322) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 117112149942421) (lf 1062977062656868388) (lf 117112149942421) (lf 117112149942421)) (lf 1153058410315186360)) (node (node (lf 44533509398543) (lf 7896134288639582126104) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737953443865) (lf 1004423676739420234) (lf 35737953443865) (lf 35737953443865)) (node (lf 1135030266232520916) (lf 111056043720752) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17249018081)) (node (node (lf 10330428900450345598984) (lf 9298023796645367906344) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1663171) (lf 129751499767816) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 111063828348996) (lf 16040927463) (lf 16040927463)) (lf 3391803)) (node (node (lf 12953329817) (lf 119859653066816) (lf 12953329817) (lf 12953329817)) (node (lf 59929625501773) (lf 1062930883168305172) (lf 59929625501773) (lf 59929625501773)) (lf 16443662515) (lf 3260771)))) (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 1135024762163740748) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998018190) (lf 108856349163556) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104933028069)) (node (node (lf 11342585993) (lf 9298023783451228373008) (lf 11342585993) (lf 11342585993)) (node (lf 130853629116558) (lf 1062930883168428052) (lf 130853629116558) (lf 130853629116558)) (node (lf 1108007568553853078) (lf 8707745999584586399782) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 114852675792889672658288700)) (node (node (lf 3422724115) (lf 954865381221548060) (lf 3422724115) (lf 3422724115)) (node (lf 16711622825) (lf 74770012209160) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668572) (lf 11946033202) (lf 140752589668572) (lf 140752589668572)) (lf 3326221)) (node (node (lf 14698111115) (lf 9298167911833444024360) (lf 14698111115) (lf 14698111115)) (node (lf 15503909063) (lf 882782497342455820) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 945866977925791818) (lf 16712016101) (lf 16712016101)) (lf 3260743))) (node (node (node (lf 2483101701) (lf 878297596123529256) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 9298122896727891165262) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 5369200676) (lf 120410953392339) (lf 120410953392339)) (lf 2040055)) (node (node (lf 1155085) (lf 123154966773776) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 122609103093808) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956382669815962) (lf 107763548586026) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056863)) (node (node (lf 46731190542357) (lf 963883575726948380) (lf 46731190542357) (lf 46731190542357)) (node (lf 137451504287914) (lf 882780298319101960) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990887) (lf 1062950674377605176) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 270351) (lf 7822284280641524072506) (lf 270351) (lf 270351)) (node (lf 58829979623499) (lf 120955675049996) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846250187) (lf 1062977062656868432) (lf 16846250187) (lf 16846250187)) (lf 3195219))) (node (node (node (lf 2617319431) (lf 14227767331) (lf 2617319431) (lf 2617319431)) (node (lf 127555698237606) (lf 138552693194836) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327135158341) (lf 115454224498724) (lf 64327135158341) (lf 64327135158341)) (lf 13872528070710125199416)) (node (node (lf 11745239183) (lf 9297996766251510611992) (lf 11745239183) (lf 11745239183)) (node (lf 16577405107) (lf 14966882372) (lf 16577405107) (lf 16577405107)) (node (lf 68725987057693) (lf 491568) (lf 68725987057693) (lf 68725987057693)) (lf 1958111)) (node (node (lf 14429659287) (lf 783718699239850024) (lf 14429659287) (lf 14429659287)) (node (lf 96718788228421268019740704) (lf 1098953083654209544) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6778560549) (lf 990902974870536252) (lf 6778560549) (lf 6778560549)) (lf 3211569)) (node (node (lf 999887088542466190) (lf 12885524544) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132727140427) (lf 101165002326036) (lf 51132727140427) (lf 51132727140427)) (lf 16040943791) (lf 3490139))) (node (node (node (lf 9740061028098481635332) (lf 963849490866077712) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15839084684) (lf 9127583752) (lf 15839084684) (lf 15839084684)) (node (lf 134705007206549) (lf 882796790993518630) (lf 134705007206549) (lf 134705007206549)) (lf 8389615675)) (node (node (lf 44533509398537) (lf 9150539907251877609496) (lf 44533509398537) (lf 44533509398537)) (node (lf 1405158271937216536) (lf 14093639762) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1826911) (lf 115454224498736) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 101715094462601) (lf 981877083783921704) (lf 101715094462601) (lf 101715094462601)) (node (lf 11953940561512599404548) (lf 909804095509135372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 13153992772) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 15101075617) (lf 138551351017536) (lf 15101075617) (lf 15101075617)) (node (lf 51132458639373) (lf 129752305074196) (lf 51132458639373) (lf 51132458639373)) (lf 16846315699) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 1135026961187029068) (lf 15503581351) (lf 15503581351)) (node (lf 53331750412305) (lf 120952453464100) (lf 53331750412305) (lf 53331750412305)) (lf 16712114405)) (node (node (lf 5033271307) (lf 9664299024) (lf 5033271307) (lf 5033271307)) (node (lf 35737416572945) (lf 115455096930340) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825608357357961242) (lf 11140726822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067245789)) (node (node (lf 10403094675) (lf 981890277923356700) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184537) (lf 74772159692808) (lf 136902151184537) (lf 136902151184537)) (node (lf 843877) (lf 1062950674377441336) (lf 843877) (lf 843877)) (lf 3293461)) (node (node (lf 33537050976269) (lf 864786791067549742) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 7453367388276404027404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425576) (lf 1062960569982255178) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244363))) (node (node (node (lf 4630618117) (lf 107214866579514) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 123159127523406) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410819158163) (lf 129749620326436) (lf 120410819158163) (lf 120410819158163)) (lf 2023655)) (node (node (lf 9887797112474236461066) (lf 864774695634042904) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12416606357) (lf 129749620613168) (lf 12416606357) (lf 12416606357)) (node (lf 68725987057755) (lf 11945787440) (lf 68725987057755) (lf 68725987057755)) (lf 974959)) (node (node (lf 117108257235091) (lf 14227767324) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738222026781) (lf 1044909887320358920) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 129754720993336) (lf 1990851) (lf 1990851)) (lf 3195173)) (node (node (lf 778267) (lf 12482871354) (lf 778267) (lf 778267)) (node (lf 99740291179273090748661770) (lf 81367887282196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 127558113624156) (lf 1941613) (lf 1941613)) (lf 3342675))) (node (node (node (lf 10134560903) (lf 14631329882) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 9298140915524447191126) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 129749620490276) (lf 51132995510293) (lf 51132995510293)) (lf 141303956283625)) (node (node (lf 11745222791) (lf 105563317338136) (lf 11745222791) (lf 11745222791)) (node (lf 16577355943) (lf 909835982755938374) (lf 16577355943) (lf 16577355943)) (node (lf 68725718491165) (lf 891820483057057840) (lf 68725718491165) (lf 68725718491165)) (lf 8658067553)) (node (node (lf 14429642887) (lf 8264979106917989695528) (lf 14429642887) (lf 14429642887)) (node (lf 17181450400) (lf 909801896888844296) (lf 17181450400) (lf 17181450400)) (node (lf 16443613413) (lf 134148203872316) (lf 16443613413) (lf 16443613413)) (lf 3162419)) (node (node (lf 6509830173) (lf 8043708263219759530048) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710789) (lf 882786896194338836) (lf 59928551710789) (lf 59928551710789)) (lf 1076488969238724782) (lf 3375457))) (node (node (node (lf 92918464454791) (lf 8264898028930557345808) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 882782499154460684) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 1044926379994775590) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980599003)) (node (node (lf 82209907429028706310520840) (lf 9150548914451132366872) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1515673) (lf 15570108511) (lf 1515673) (lf 1515673)) (node (lf 778319) (lf 129749620490288) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 101715631349897) (lf 1134999473396219944) (lf 101715631349897) (lf 101715631349897)) (node (lf 14295801989) (lf 828739301008605196) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 1098986069003206724) (lf 15503777959) (lf 15503777959)) (lf 3506497)) (node (node (lf 352291) (lf 1008919572671742028) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947084) (lf 882796790993436708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727597867123) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 16643981388) (lf 31338833174565) (lf 31338833174565)) (node (lf 1513254010252525584) (lf 11945787428) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 16980549845)) (node (node (lf 11476770955) (lf 7896161305839299887120) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1826852) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 127554489745446) (lf 138003542139083) (lf 138003542139083)) (lf 141304224653533)) (node (node (lf 14161207443) (lf 113254932774940) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487963) (lf 747672308961034248) (lf 33539064487963) (lf 33539064487963)) (node (lf 942187) (lf 8707746009480191049784) (lf 942187) (lf 942187)) (lf 3522841)) (node (node (lf 85835946946058649289785356) (lf 113261375242286) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15637979273) (lf 8560172032700990390284) (lf 15637979273) (lf 15637979273)) (node (lf 7449960491) (lf 8707908148962381332554) (lf 7449960491) (lf 7449960491)) (lf 3359055))) (node (node (node (lf 9463472261) (lf 113262784528460) (lf 9463472261) (lf 9463472261)) (node (lf 57728186064937) (lf 117661971955796) (lf 57728186064937) (lf 57728186064937)) (node (lf 8929206034056162730178) (lf 13153894436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 70926621122665)) (node (node (lf 9731940485) (lf 1134990677302804504) (lf 9731940485) (lf 9731940485)) (node (lf 12349489300) (lf 120952655151164) (lf 12349489300) (lf 12349489300)) (node (lf 68725718605901) (lf 909828284765110320) (lf 68725718605901) (lf 68725718605901)) (lf 2105591)) (node (node (lf 14295441557) (lf 14362001436) (lf 14295441557) (lf 14295441557)) (node (lf 532543) (lf 8117396129536604045320) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 13153894460) (lf 7852597349) (lf 7852597349)) (lf 3326245)) (node (node (lf 1319067) (lf 8265105217603160948794) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 7231871355800711905300) (lf 120410416439435) (lf 120410416439435)) (lf 13429788191944845590604) (lf 3408215))) (node (node (node (lf 13355835527) (lf 7084234350616960499728) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 136353804124246) (lf 11745452171) (lf 11745452171)) (node (lf 121510330785989) (lf 15570108452) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410315284712)) (node (node (lf 1187857) (lf 981868287690899480) (lf 1187857) (lf 1187857)) (node (lf 135252279705750) (lf 1004418179181199434) (lf 135252279705750) (lf 135252279705750)) (node (lf 139103053766869) (lf 990899676335603760) (lf 139103053766869) (lf 139103053766869)) (lf 8657838145)) (node (node (lf 31337759285257) (lf 7822284270745919422504) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 1062924286098538504) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 15838576700) (lf 7449944167) (lf 7449944167)) (lf 3211577)) (node (node (lf 4362346513) (lf 8043744292016778559552) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 909808493958610964) (lf 59928551710733) (lf 59928551710733)) (lf 7718199347) (lf 3490145))) (node (node (node (lf 11342520455) (lf 95667175669776) (lf 11342520455) (lf 11342520455)) (node (lf 91276186993368266130636814) (lf 1062926485121916940) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 91264834306086) (lf 1761367) (lf 1761367)) (lf 16846250203)) (node (node (lf 88520417976457) (lf 837761893560287260) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711688377) (lf 16375513183) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 15570108464) (lf 1827023) (lf 1827023)) (lf 3350935)) (node (node (lf 828750302635278472) (lf 9298113868637915480104) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 56630687883271) (lf 9395634188) (lf 56630687883271) (lf 56630687883271)) (node (lf 66527500738601) (lf 129755526299716) (lf 66527500738601) (lf 66527500738601)) (lf 3195205)) (node (node (lf 10773348921001831055364) (lf 963886874261880908) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465358) (lf 1044926379994693668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13724936101522781798484) (lf 3178869))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 981902372551442508) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1071978770998051014) (lf 101158828245028) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 139104664576213)) (node (node (lf 10268778629) (lf 864770298393133072) (lf 10268778629) (lf 10268778629)) (node (lf 96218677297294) (lf 945837291984273428) (lf 96218677297294) (lf 96218677297294)) (node (lf 1108007568553951430) (lf 882796791798988838) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 68727329366109)) (node (node (lf 87970662170760) (lf 11274616860) (lf 87970662170760) (lf 87970662170760)) (node (lf 12953526425) (lf 7231790284410349322248) (lf 12953526425) (lf 12953526425)) (node (lf 106390194929471084095471648) (lf 882803388868755506) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3178765)) (node (node (lf 12550627475) (lf 119858042454056) (lf 12550627475) (lf 12550627475)) (node (lf 14430101703) (lf 7453313345080875483148) (lf 14430101703) (lf 14430101703)) (node (lf 16712016103) (lf 9003056050843736145988) (lf 16712016103) (lf 16712016103)) (lf 3162439))) (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 116562057658446) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618214931) (lf 1044936275599491108) (lf 50033618214931) (lf 50033618214931)) (lf 16712130803)) (node (node (lf 13624369291) (lf 9150548910053085855760) (lf 13624369291) (lf 13624369291)) (node (lf 1990835) (lf 11409285162) (lf 1990835) (lf 1990835)) (node (lf 8191345281055680184474) (lf 101166478721066) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1139548161054703836)) (node (node (lf 1220629) (lf 622620) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 8117315064743311228936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 12348686392) (lf 1990885) (lf 1990885)) (lf 3490077)) (node (node (lf 85837127663781805736230924) (lf 136351119769646) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15570862216) (lf 8707773006888699510796) (lf 15570862216) (lf 15570862216)) (node (lf 15906726059) (lf 15838576720) (lf 15906726059) (lf 15906726059)) (lf 3293521))) (node (node (node (lf 13221666949) (lf 138551552344140) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 9150593983432754987092) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 111056043720740) (lf 1744981) (lf 1744981)) (lf 13872528070710259515448)) (node (node (lf 5301985295) (lf 95667712540696) (lf 5301985295) (lf 5301985295)) (node (lf 16376070292) (lf 1004418178778546244) (lf 16376070292) (lf 16376070292)) (node (lf 53332555767837) (lf 107756703416368) (lf 53332555767837) (lf 53332555767837)) (lf 2056415)) (node (node (lf 10268893331) (lf 1117015860944044060) (lf 10268893331) (lf 10268893331)) (node (lf 96716463925156082222497824) (lf 990866690986704904) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315693605) (lf 13288128572) (lf 7315693605) (lf 7315693605)) (lf 3309867)) (node (node (lf 1269903) (lf 963875879145537600) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 990873288056373268) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1957999) (lf 3391835))) (node (node (node (lf 13745036271621) (lf 756683904920027152) (lf 13745036271621) (lf 13745036271621)) (node (lf 15906201741) (lf 136354475212896) (lf 15906201741) (lf 15906201741)) (node (lf 134704470319253) (lf 1099008059235991588) (lf 134704470319253) (lf 134704470319253)) (lf 1153058410180968632)) (node (node (lf 26939175837705) (lf 8043708241229526974488) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524816023593) (lf 1062960569982378058) (lf 66524816023593) (lf 66524816023593)) (node (lf 138553499295962) (lf 13556596784) (lf 138553499295962) (lf 138553499295962)) (lf 17249018049)) (node (node (lf 10330428900450345582600) (lf 927833887450169384) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1728707) (lf 134149546344456) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 8560199085085080240196) (lf 16577798375) (lf 16577798375)) (lf 3506491)) (node (node (lf 15100813465) (lf 9298140903429819285568) (lf 15100813465) (lf 15100813465)) (node (lf 51132727140365) (lf 115458653700116) (lf 51132727140365) (lf 51132727140365)) (lf 16577880275) (lf 3309923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766215) (lf 1008926169741606988) (lf 11342766215) (lf 11342766215)) (node (lf 8781650092016033906830) (lf 111055640854564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104933028053)) (node (node (lf 11342651529) (lf 927820693310636048) (lf 11342651529) (lf 11342651529)) (node (lf 35737416622121) (lf 122607492284452) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798001593970114710) (lf 891803991053746214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672121417788)) (node (node (lf 5570207763) (lf 12482723868) (lf 5570207763) (lf 5570207763)) (node (lf 16711622809) (lf 828737101985251336) (lf 16711622809) (lf 16711622809)) (node (lf 123709958095008) (lf 12348522552) (lf 123709958095008) (lf 123709958095008)) (lf 3457297)) (node (node (lf 14698373275) (lf 136350717116456) (lf 14698373275) (lf 14698373275)) (node (lf 14430036103) (lf 76971183144972) (lf 14430036103) (lf 14430036103)) (node (lf 136904835899561) (lf 13556645962) (lf 136904835899561) (lf 136904835899561)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 927848736896958504) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061861) (lf 119860592590926) (lf 31339370061861) (lf 31339370061861)) (node (lf 133605092925651) (lf 491556) (lf 133605092925651) (lf 133605092925651)) (lf 16577880279)) (node (node (lf 42333143932939) (lf 136349106503696) (lf 42333143932939) (lf 42333143932939)) (node (lf 12550824083) (lf 115455096930352) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 8560172049193664806954) (lf 1810525) (lf 1810525)) (lf 1007735)) (node (node (lf 10182981044251920580612) (lf 981897974504865820) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 137451504287898) (lf 74772159791112) (lf 137451504287898) (lf 137451504287898)) (node (lf 1892547) (lf 115461069619256) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 778273) (lf 7896071256936496496698) (lf 778273) (lf 778273)) (node (lf 58829040082955) (lf 127552744914956) (lf 58829040082955) (lf 58829040082955)) (node (lf 16846250155) (lf 1099008059235991632) (lf 16846250155) (lf 16846250155)) (lf 3227987))) (node (node (node (lf 4764803079) (lf 14227767363) (lf 4764803079) (lf 4764803079)) (node (lf 127554691580040) (lf 8265123247394833252438) (lf 127554691580040) (lf 127554691580040)) (node (lf 46734814781461) (lf 655396) (lf 46734814781461) (lf 46734814781461)) (lf 136905775554793)) (node (node (lf 13892722831) (lf 864774696439644184) (lf 13892722831) (lf 13892722831)) (node (lf 12416508055) (lf 990899676537126980) (lf 12416508055) (lf 12416508055)) (node (lf 68725718556749) (lf 120952453562416) (lf 68725718556749) (lf 68725718556749)) (lf 1153058960071049438)) (node (node (lf 1237139) (lf 95668786282536) (lf 1237139) (lf 1237139)) (node (lf 12953518240) (lf 882780299124572168) (lf 12953518240) (lf 12953518240)) (node (lf 15906709733) (lf 655420) (lf 15906709733) (lf 15906709733)) (lf 3244337)) (node (node (lf 2214830105) (lf 1116998268757835840) (lf 2214830105) (lf 2214830105)) (node (lf 59928820162635) (lf 81369229656084) (lf 59928820162635) (lf 59928820162635)) (lf 16040911055) (lf 3539291))) (node (node (node (lf 9740061028098951421958) (lf 9663905808) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15839084684) (lf 14966390792) (lf 15839084684) (lf 15839084684)) (node (lf 134704470204565) (lf 91264834207782) (lf 134704470204565) (lf 134704470204565)) (lf 8255135803)) (node (node (lf 44533509529617) (lf 8043744270026546003992) (lf 44533509529617) (lf 44533509529617)) (node (lf 1405189058732695592) (lf 14966997074) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 794719) (lf 655408) (lf 794719) (lf 794719)) (lf 3187075)) (node (node (lf 88520954912905) (lf 1008898681950797864) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953940565910645915652) (lf 76971182948364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 990899676335702084) (lf 16040911015) (lf 16040911015)) (lf 3408193)) (node (node (lf 1008911880453030032) (lf 954876376337989708) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 59928551661581) (lf 134150351650836) (lf 59928551661581) (lf 59928551661581)) (lf 16309182643) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 1035923583082487942) (lf 15033172044) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750395921) (lf 127550328537124) (lf 53331750395921) (lf 53331750395921)) (lf 16712114389)) (node (node (lf 5033517067) (lf 7896134284241535614992) (lf 5033517067) (lf 5033517067)) (node (lf 1369129474381430824) (lf 122609640030244) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 104576584825608357357895706) (lf 1044926379995037734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067180253)) (node (node (lf 12013707411) (lf 1008911876090232860) (lf 12013707411) (lf 12013707411)) (node (lf 136901614182553) (lf 9127100424) (lf 136901614182553) (lf 136901614182553)) (node (lf 876645) (lf 7453367412465659838520) (lf 876645) (lf 876645)) (lf 3375385)) (node (node (lf 51129237020685) (lf 105564793733166) (lf 51129237020685) (lf 51129237020685)) (node (lf 15637995717) (lf 882782498147827724) (lf 15637995717) (lf 15637995717)) (node (lf 1925227) (lf 115462277578826) (lf 1925227) (lf 1925227)) (lf 3293515))) (node (node (node (lf 2483200005) (lf 13087752250) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 136353267253326) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 134148203708452) (lf 133605361377491) (lf 133605361377491)) (lf 2023639)) (node (node (lf 9887797112474035109892) (lf 963853888912588824) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16443187379) (lf 129757338239024) (lf 16443187379) (lf 16443187379)) (node (lf 53332555816989) (lf 101159096746032) (lf 53332555816989) (lf 53332555816989)) (lf 974943)) (node (node (lf 14295408787) (lf 1135023662652096540) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311931) (lf 828737102253850632) (lf 68723839311931) (lf 68723839311931)) (node (lf 1089999768121016514) (lf 134152767569976) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3227941)) (node (node (lf 188431) (lf 1116994970222952506) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 81369229459476) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1639378441399517284) (lf 129757136912476) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 123159664394326) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045589) (lf 134148203872292) (lf 64327672045589) (lf 64327672045589)) (lf 141303956283577)) (node (node (lf 13892706439) (lf 9298023787849274884120) (lf 13892706439) (lf 13892706439)) (node (lf 16577355927) (lf 13288333382) (lf 16577355927) (lf 16577355927)) (node (lf 105181121531399715726983244) (lf 909834881834975280) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 8658067521)) (node (node (lf 1761431) (lf 102265856147496) (lf 1761431) (lf 1761431)) (node (lf 140750441873568) (lf 111059801817096) (lf 140750441873568) (lf 140750441873568)) (node (lf 15906676933) (lf 14093533244) (lf 15906676933) (lf 15906676933)) (lf 3195187)) (node (node (lf 2214797329) (lf 113262583201856) (lf 2214797329) (lf 2214797329)) (node (lf 42336231399437) (lf 107762072190996) (lf 42336231399437) (lf 42336231399437)) (lf 1990771) (lf 3408225))) (node (node (node (lf 9731907719) (lf 92368640737296) (lf 9731907719) (lf 9731907719)) (node (lf 26941189349415) (lf 909804096918732812) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098995421161226388) (lf 101166210285606) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980598971)) (node (node (lf 82209907429036952849072140) (lf 123155503644696) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2039993) (lf 15571083368) (lf 2039993) (lf 2039993)) (node (lf 1843423) (lf 134148203872304) (lf 1843423) (lf 1843423)) (lf 3293443)) (node (node (lf 720660063086346376) (lf 113260972589096) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1026937276495052932) (lf 76969840869388) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 115461874925636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522881)) (node (node (lf 417827) (lf 13825065036) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 91264834125860) (lf 1695823) (lf 1695823)) (lf 68727597867109) (lf 3342701)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 16912449612) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513262256791076880) (lf 101159096746020) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16443547861)) (node (node (lf 13624254603) (lf 116557896908816) (lf 13624254603) (lf 13624254603)) (node (lf 1378164161560985618) (lf 120952655151140) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 121510733373595) (lf 129753513033766) (lf 121510733373595) (lf 121510733373595)) (lf 139104664527069)) (node (node (lf 12013756563) (lf 116553870311452) (lf 12013756563) (lf 12013756563)) (node (lf 33539064422427) (lf 7231871349203642138632) (lf 33539064422427) (lf 33539064422427)) (node (lf 942147) (lf 108863999754296) (lf 942147) (lf 942147)) (lf 3375389)) (node (node (lf 85837127537679366701088780) (lf 116559910174766) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15570878660) (lf 8707745985290935238668) (lf 15570878660) (lf 15570878660)) (node (lf 7181262891) (lf 14093533264) (lf 7181262891) (lf 7181262891)) (lf 3457359))) (node (node (node (lf 10000343173) (lf 116561319460940) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 8265123246295321624660) (lf 57727649128457) (lf 57727649128457)) (node (lf 8043744303020015894674) (lf 1044942872669356068) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 66528306077753)) (node (node (lf 79174300680324) (lf 7084306412609045069848) (lf 79174300680324) (lf 79174300680324)) (node (lf 16376070322) (lf 891820484734795844) (lf 16376070322) (lf 16376070322)) (node (lf 51133398229021) (lf 101160438923312) (lf 51133398229021) (lf 51133398229021)) (lf 2105583)) (node (node (lf 14295408773) (lf 1117010363385823260) (lf 14295408773) (lf 14295408773)) (node (lf 516155) (lf 8560117987306438590472) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 990899676335603772) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 1319063) (lf 123157785346106) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 765693305882492948) (lf 129206509461643) (lf 129206509461643)) (lf 1639378441399468108) (lf 3424599))) (node (node (node (lf 11208417415) (lf 684626313297985552) (lf 11208417415) (lf 11208417415)) (node (lf 15772016811) (lf 138552827412566) (lf 15772016811) (lf 15772016811)) (node (lf 134705007206611) (lf 15838576676) (lf 134705007206611) (lf 134705007206611)) (lf 9445854497302812360888)) (node (node (lf 26939175854093) (lf 1008889885857775640) (lf 26939175854093) (lf 26939175854093)) (node (lf 135252279607446) (lf 13556768842) (lf 135252279607446) (lf 135252279607446)) (node (lf 139103322218709) (lf 1062957271447273520) (lf 139103322218709) (lf 139103322218709)) (lf 17249050873)) (node (node (lf 84626873552489231146975240) (lf 7896071247040891846696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 680003) (lf 115457848393736) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 16375513148) (lf 7047274567) (lf 7047274567)) (lf 3277113)) (node (node (lf 6509830161) (lf 8265105220901695832128) (lf 6509830161) (lf 6509830161)) (node (lf 51132727140421) (lf 111060607123476) (lf 51132727140421) (lf 51132727140421)) (lf 16577896691) (lf 3514795))) (node (node (node (lf 84122371432581) (lf 9150368766067990708240) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957943850287122169870) (lf 81370236092436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248672278) (lf 1044926379994873894) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846250171)) (node (node (lf 720655664502898824) (lf 864783491727163420) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416524441) (lf 16376389748) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 15838576688) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 828750302635262088) (lf 8265105207707556298792) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12027736550504854511682) (lf 990868890009862156) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621353597059760168) (lf 134153572876356) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3227973)) (node (node (lf 10773348921001831055364) (lf 981901273039798348) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929432590) (lf 93461709930532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13724936103172250566740) (lf 3277173))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 1008923970718318668) (lf 11745435815) (lf 11745435815)) (node (lf 999912930287337614) (lf 4026925092) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980549875)) (node (node (lf 11342520453) (lf 7896071233846752313360) (lf 11342520453) (lf 11342520453)) (node (lf 130853629149350) (lf 9932890132) (lf 130853629149350) (lf 130853629149350)) (node (lf 999917328870719638) (lf 107763280150566) (lf 999917328870719638) (lf 999917328870719638)) (lf 68727329366077)) (node (node (lf 87970662154376) (lf 1134999473395925020) (lf 87970662154376) (lf 87970662154376)) (node (lf 16711688377) (lf 81372987424776) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450596896) (lf 107764085456946) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3244301)) (node (node (lf 14698111123) (lf 9298140890235679752232) (lf 14698111123) (lf 14698111123)) (node (lf 15503843527) (lf 828739302619283468) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 9003074065242245660740) (lf 136904835915945) (lf 136904835915945)) (lf 3211591))) (node (node (node (lf 872488965) (lf 13086851100) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 8265105228598277226574) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222141603906) (lf 107756703416356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16712130791)) (node (node (lf 13624500363) (lf 9298122862643030704144) (lf 13624500363) (lf 13624500363)) (node (lf 12550824083) (lf 14966669354) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 93463857561642) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153060609204256988)) (node (node (lf 15944596496403) (lf 136347495530524) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124557991190806554) (lf 8560036922513145774088) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 990893079265935416) (lf 1876163) (lf 1876163)) (lf 3522845)) (node (node (lf 270363) (lf 138550143057966) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 9395896332) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 16375513168) (lf 16040943819) (lf 16040943819)) (lf 3342673))) (node (node (node (lf 1105927) (lf 1008919579315667022) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 9298167936022699835476) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995625029) (lf 13556596772) (lf 51132995625029) (lf 51132995625029)) (lf 13872496543863466164280)) (node (node (lf 9731956875) (lf 7084387477402337886232) (lf 9731956875) (lf 9731956875)) (node (lf 12416606375) (lf 13153894463) (lf 12416606375) (lf 12416606375)) (node (lf 68725987057741) (lf 111055640952880) (lf 68725987057741) (lf 68725987057741)) (lf 2023663)) (node (node (lf 10268893319) (lf 1135030259721961500) (lf 10268893319) (lf 10268893319)) (node (lf 96718788228421268288241696) (lf 1044909887320457224) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 111056043720764) (lf 7852564549) (lf 7852564549)) (lf 3359023)) (node (node (lf 1237135) (lf 981890277923455040) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1098959680723877908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7449731119) (lf 3440987))) (node (node (node (lf 22541666230281) (lf 837748699420655632) (lf 22541666230281) (lf 22541666230281)) (node (lf 1392780) (lf 138553498501216) (lf 1392780) (lf 1392780)) (node (lf 134705007206597) (lf 828753594659766310) (lf 134705007206597) (lf 134705007206597)) (lf 2056315)) (node (node (lf 44531361882121) (lf 113259898847256) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023577) (lf 778320) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944788) (lf 990902974870536240) (lf 138553297944788) (lf 138553297944788)) (lf 17248821441)) (node (node (lf 84122774184073) (lf 954855485617045544) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 666609713886167052) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8707773037675025088580) (lf 15638257863) (lf 15638257863)) (lf 3522875)) (node (node (lf 12953329809) (lf 123158187999296) (lf 12953329809) (lf 12953329809)) (node (lf 59928820162573) (lf 120956211920916) (lf 59928820162573) (lf 59928820162573)) (lf 16577880243) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 14630469708) (lf 15503532199) (lf 15503532199)) (node (lf 53331750412365) (lf 5369102372) (lf 53331750412365) (lf 53331750412365)) (lf 16980582645)) (node (node (lf 6198790635083801870468) (lf 963849490866470928) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189333009) (lf 122608700391460) (lf 26941189333009) (lf 26941189333009)) (node (lf 1794139) (lf 909818389563260966) (lf 1794139) (lf 1794139)) (lf 114852675792886373586534460)) (node (node (lf 5570453523) (lf 105558217064476) (lf 5570453523) (lf 5570453523)) (node (lf 106115288604825) (lf 74770817515528) (lf 106115288604825) (lf 106115288604825)) (node (lf 1153045214564941984) (lf 990893079265771576) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490065)) (node (node (lf 981886983751221386) (lf 138549740404776) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15503777927) (lf 9395732492) (lf 15503777927) (lf 15503777927)) (node (lf 15638241449) (lf 990902974870585418) (lf 15638241449) (lf 15638241449)) (lf 3162443))) (node (node (node (lf 1409392645) (lf 13087604776) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 9150566958536455831630) (lf 26940786647049) (lf 26940786647049)) (node (lf 118211795902611) (lf 120952453562404) (lf 118211795902611) (lf 118211795902611)) (lf 2023667)) (node (node (lf 42333143965709) (lf 138548129792016) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308920467) (lf 778288) (lf 16308920467) (lf 16308920467)) (node (lf 53332555817045) (lf 11409162282) (lf 53332555817045) (lf 53332555817045)) (lf 1007727)) (node (node (lf 10182981046450943836164) (lf 13825064988) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 137451504222362) (lf 9127198728) (lf 137451504222362) (lf 137451504222362)) (node (lf 1990891) (lf 120958627840056) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 221207) (lf 105565599039546) (lf 221207) (lf 221207)) (node (lf 99740291233317385855918146) (lf 129751768203276) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15772246187) (lf 129756465823826) (lf 15772246187) (lf 15772246187)) (lf 3277139))) (node (node (node (lf 4765048839) (lf 1008923977362178134) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 119861129461846) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158293) (lf 120952453726244) (lf 64327135158293) (lf 64327135158293)) (lf 136905775554745)) (node (node (lf 11745222795) (lf 7896071238244798824472) (lf 11745222795) (lf 11745222795)) (node (lf 16577405095) (lf 1062957271447494724) (lf 16577405095) (lf 16577405095)) (node (lf 51132995575837) (lf 127550328635440) (lf 51132995575837) (lf 51132995575837)) (lf 2105473)) (node (node (lf 14429642899) (lf 7084387486198430908456) (lf 14429642899) (lf 14429642899)) (node (lf 17181450424) (lf 107761266884616) (lf 17181450424) (lf 17181450424)) (node (lf 16443580645) (lf 120952453726268) (lf 16443580645) (lf 16443580645)) (lf 3309873)) (node (node (lf 2214830097) (lf 1135012667535753280) (lf 2214830097) (lf 2214830097)) (node (lf 44535388921869) (lf 9932603412) (lf 44535388921869) (lf 44535388921869)) (lf 16040911023) (lf 3244381))) (node (node (node (lf 9740061028098951421956) (lf 1134986279256293392) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 15839084684) (lf 666609717040283660) (lf 15839084684) (lf 15839084684)) (node (lf 1098999269653364932) (lf 11140464678) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980599027)) (node (node (lf 82208726765350394861289480) (lf 8265105198911463276568) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1581241) (lf 14764728412) (lf 1581241) (lf 1581241)) (node (lf 778331) (lf 120952453726256) (lf 778331) (lf 778331)) (lf 3219847)) (node (node (lf 101715631349909) (lf 11274911784) (lf 101715631349909) (lf 101715631349909)) (node (lf 97926681115943859833552900) (lf 9395535884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1044942872669454404) (lf 16577781959) (lf 16577781959)) (lf 3440961)) (node (node (lf 303139) (lf 963883575726948428) (lf 303139) (lf 303139)) (node (lf 59929625468941) (lf 91262686642212) (lf 59929625468941) (lf 59929625468941)) (lf 9224480056519836713138) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 1117015860944044108) (lf 1384489) (lf 1384489)) (node (lf 1513262256791076940) (lf 134148203610148) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 139104664461525)) (node (node (lf 9597722763) (lf 8043708236831480463376) (lf 9597722763) (lf 9597722763)) (node (lf 1369121227842846736) (lf 516132) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510733439179) (lf 1062940778772955174) (lf 121510733439179) (lf 121510733439179)) (lf 141304224719085)) (node (node (lf 14161191059) (lf 12885426204) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 990866690986508296) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 882806687403638840) (lf 876647) (lf 876647)) (lf 3424537)) (node (node (lf 51131384569877) (lf 9298023799943902789678) (lf 51131384569877) (lf 51131384569877)) (node (lf 13356277897) (lf 107761535320076) (lf 13356277897) (lf 13356277897)) (node (lf 7315742795) (lf 120959835799626) (lf 7315742795) (lf 7315742795)) (lf 3391821))) (node (node (node (lf 4630683653) (lf 963877535526600768) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 138552290541646) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953375891) (lf 909834881834975268) (lf 120410953375891) (lf 120410953375891)) (lf 2039929)) (node (node (lf 9887797112474236461060) (lf 1008889885857382424) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16443138197) (lf 14966784056) (lf 16443138197) (lf 16443138197)) (node (lf 51133398294605) (lf 882806686598234160) (lf 51133398294605) (lf 51133398294605)) (lf 115457138689183988937637950)) (node (node (lf 10268876933) (lf 981902372551442460) (lf 10268876933) (lf 10268876933)) (node (lf 68723570860061) (lf 828737103596027912) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 909834881834975292) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 778263) (lf 116560715481146) (lf 778263) (lf 778263)) (node (lf 99740291233317385788735498) (lf 9932406804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639370194860933196) (lf 129757942218856) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3539285))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 9150593984532266614870) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135043605) (lf 14093533220) (lf 64327135043605) (lf 64327135043605)) (lf 136905641238713)) (node (node (lf 13892968591) (lf 927825091357147160) (lf 13892968591) (lf 13892968591)) (node (lf 101167016493206) (lf 14966898758) (lf 101167016493206) (lf 101167016493206)) (node (lf 123709890978005) (lf 107757508788272) (lf 123709890978005) (lf 123709890978005)) (lf 8658034785)) (node (node (lf 1253401) (lf 9297996775047603634216) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 9127460872) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 14764703804) (lf 16443547845) (lf 16443547845)) (lf 3227955)) (node (node (lf 4362346521) (lf 116561118134336) (lf 4362346521) (lf 4362346521)) (node (lf 59929625469003) (lf 8560172037099036901396) (lf 59929625469003) (lf 59929625469003)) (lf 7852679251) (lf 3440993))) (node (node (node (lf 92919001325703) (lf 9297915697060171284496) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189349391) (lf 9396019212) (lf 26941189349391) (lf 26941189349391)) (node (lf 9003002017000365523092) (lf 8560118003799113007142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846315739)) (node (node (lf 82209907429036952849055752) (lf 136349643374616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12953526441) (lf 15838576735) (lf 12953526441) (lf 12953526441)) (node (lf 1827035) (lf 14093533232) (lf 1827035) (lf 1827035)) (lf 3318163)) (node (node (lf 828750302635278484) (lf 8043735271623384268840) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1630279) (lf 882782497342357516) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 120959433146436) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 1315073083908046852) (lf 1117005965339246668) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 44535523139655) (lf 11140382756) (lf 44535523139655) (lf 44535523139655)) (lf 68727597867093) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 878294295977984016) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 1135043453861691468) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513262256791060496) (lf 101160438923300) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 9298276040563618513108)) (node (node (lf 11476787339) (lf 8043744265628499492880) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 122610311200804) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855819) (lf 828755793683021866) (lf 138003407855819) (lf 138003407855819)) (lf 1153060609606975724)) (node (node (lf 14161240211) (lf 117653516156956) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232299) (lf 7453232278088559411208) (lf 67624059232299) (lf 67624059232299)) (node (lf 106994141370981130044981282) (lf 909828285167910968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773)) (node (node (lf 85837127663781805736280084) (lf 117659421818926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13289160840) (lf 909804095912099852) (lf 13289160840) (lf 13289160840)) (node (lf 16040960235) (lf 1062964968028782672) (lf 16040960235) (lf 16040960235)) (lf 3178833))) (node (node (node (lf 13221568645) (lf 123158389325900) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 119860995244116) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929188018558074372242) (lf 1062957271447273508) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 70926621024313)) (node (node (lf 1140973575) (lf 756688305382555672) (lf 1140973575) (lf 1140973575)) (node (lf 134152768077972) (lf 1004411581708681284) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725718605853) (lf 12348489776) (lf 68725718605853) (lf 68725718605853)) (lf 2105567)) (node (node (lf 954846693886673028) (lf 1008926169741606940) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516143) (lf 882780298319200264) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 1044942872669356092) (lf 7047258149) (lf 7047258149)) (lf 3309863)) (node (node (lf 1319055) (lf 138550948364346) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212802) (lf 81367887380500) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16980484331) (lf 3490135))) (node (node (node (lf 13356032135) (lf 7895891089861657165840) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 9298276023513268551766) (lf 12550758539) (lf 12550758539)) (node (lf 121510330785941) (lf 16375513124) (lf 121510330785941) (lf 121510330785941)) (lf 1153058410315284664)) (node (node (lf 26939175854089) (lf 10201169944) (lf 26939175854089) (lf 26939175854089)) (node (lf 135251876954262) (lf 14966931530) (lf 135251876954262) (lf 135251876954262)) (node (lf 1135030266232520916) (lf 1098986069003108400) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17249050849)) (node (node (lf 10330320810210796666888) (lf 8265006128515753967656) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1614019) (lf 120955406614536) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 108864805060676) (lf 7047274535) (lf 7047274535)) (lf 3326265)) (node (node (lf 6510092321) (lf 117660629778496) (lf 6510092321) (lf 6510092321)) (node (lf 59928820162629) (lf 945837291111841812) (lf 59928820162629) (lf 59928820162629)) (lf 16846332147) (lf 3539297))) (node (node (node (lf 92918464454789) (lf 7084387473004291375120) (lf 92918464454789) (lf 92918464454789)) (node (lf 91277957943850287122137102) (lf 81370236190740) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248573974) (lf 1062940778772791334) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846119099)) (node (node (lf 720655664502898824) (lf 92364077334556) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622825) (lf 1062970465587028060) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695248) (lf 16375513136) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3227913)) (node (node (lf 3959660571) (lf 117659019165736) (lf 3959660571) (lf 3959660571)) (node (lf 12027664488512300269574) (lf 1062926485121531916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196222757368004648) (lf 8560280149878373056580) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3260741)) (node (node (lf 1315106069256880132) (lf 1008922871206674508) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 882798990016725028) (lf 131405532717255) (lf 131405532717255)) (lf 139104933028083) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 96218610196615) (lf 14362001484) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770998050958) (lf 107756703318052) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16443662549)) (node (node (lf 10268844169) (lf 105562780467216) (lf 10268844169) (lf 10268844169)) (node (lf 130853629149326) (lf 14966489108) (lf 130853629149326) (lf 130853629149326)) (node (lf 1108007568553951382) (lf 8560172046994641551398) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727329235005)) (node (node (lf 1204243) (lf 11677319196) (lf 1204243) (lf 1204243)) (node (lf 12416524441) (lf 747672307484622856) (lf 12416524441) (lf 12416524441)) (node (lf 141302345474209) (lf 945853783786258482) (lf 141302345474209) (lf 141302345474209)) (lf 3293453)) (node (node (lf 12550627467) (lf 123156577386536) (lf 12550627467) (lf 12550627467)) (node (lf 13893165191) (lf 101164465455116) (lf 13893165191) (lf 13893165191)) (node (lf 15638257833) (lf 13288210502) (lf 15638257833) (lf 15638257833)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 1597468) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 117661569302606) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 111055640952868) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712130775)) (node (node (lf 7453250302387237781643) (lf 119856431841296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308986035) (lf 111057050353712) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029609626) (lf 882798990822244394) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056887)) (node (node (lf 15944596496389) (lf 138546787221532) (lf 15944596496389) (lf 15944596496389)) (node (lf 102816283967642) (lf 828737101985349640) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925351) (lf 1044936275599687736) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 270359) (lf 864793388137316410) (lf 270359) (lf 270359)) (node (lf 50033081294923) (lf 1062926485121794060) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 1062970465587003472) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 1543577607) (lf 13826023502) (lf 1543577607) (lf 1543577607)) (node (lf 101166412513416) (lf 136353669906516) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045651) (lf 1062960569982205988) (lf 64327672045651) (lf 64327672045651)) (lf 13872528070710259417144)) (node (node (lf 9731956871) (lf 102264782405656) (lf 9731956871) (lf 9731956871)) (node (lf 12416606359) (lf 13154115652) (lf 12416606359) (lf 12416606359)) (node (lf 53332555702301) (lf 5369200688) (lf 53332555702301) (lf 53332555702301)) (lf 2023647)) (node (node (lf 1253527) (lf 16912449564) (lf 1253527) (lf 1253527)) (node (lf 96718788228421268288176160) (lf 1062924286098374664) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564517) (lf 13556596796) (lf 7852564517) (lf 7852564517)) (lf 3178801)) (node (node (lf 1826959) (lf 1008911876090331200) (lf 1826959) (lf 1826959)) (node (lf 44535388921925) (lf 801722102901522452) (lf 44535388921925) (lf 44535388921925)) (lf 16040943823) (lf 3473755))) (node (node (node (lf 9740061023700435124228) (lf 864770297587531792) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1933482) (lf 9298276029010826690656) (lf 1933482) (lf 1933482)) (node (lf 121510330671253) (lf 91263492030502) (lf 121510330671253) (lf 121510330671253)) (lf 8389615707)) (node (node (lf 44533509398541) (lf 116558433779736) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524279021593) (lf 1826896) (lf 66524279021593) (lf 66524279021593)) (node (lf 138553499295956) (lf 1062960569982206000) (lf 138553499295956) (lf 138553499295956)) (lf 1157563659344150720)) (node (node (lf 101715094462613) (lf 963862685006004264) (lf 101715094462613) (lf 101715094462613)) (node (lf 11953940565911115702338) (lf 882782497342259212) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257831) (lf 945863679390908484) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 15100813457) (lf 136352327729216) (lf 15100813457) (lf 15100813457)) (node (lf 59929625468997) (lf 127553281785876) (lf 59929625468997) (lf 59929625468997)) (lf 16846315731) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 11745419399) (lf 1117012562409111628) (lf 11745419399) (lf 11745419399)) (node (lf 44535523155985) (lf 393252) (lf 44535523155985) (lf 44535523155985)) (lf 136905641205973)) (node (node (lf 1138699) (lf 981863889644388368) (lf 1138699) (lf 1138699)) (node (lf 35737416622097) (lf 122609103093796) (lf 35737416622097) (lf 35737416622097)) (node (lf 51133398278219) (lf 8707773021182350671910) (lf 51133398278219) (lf 51133398278219)) (lf 139105067245805)) (node (node (lf 10134659219) (lf 954868679756480540) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184553) (lf 882780298319003656) (lf 136902151184553) (lf 136902151184553)) (node (lf 140752589668512) (lf 1044936275599523896) (lf 140752589668512) (lf 140752589668512)) (lf 3522833)) (node (node (lf 51129505521677) (lf 102266258800686) (lf 51129505521677) (lf 51129505521677)) (node (lf 127008023109831) (lf 1062926485121630220) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016041) (lf 1044946171204337738) (lf 16712016041) (lf 16712016041)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 13087653934) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 9298140911126400680014) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605361361107) (lf 127550328635428) (lf 133605361361107) (lf 133605361361107)) (lf 16577781975)) (node (node (lf 9887797105876965343236) (lf 837753097467166744) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213598867) (lf 1826864) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555817037) (lf 120957688315946) (lf 53332555817037) (lf 53332555817037)) (lf 1007711)) (node (node (lf 10268876947) (lf 1008922871206674460) (lf 10268876947) (lf 10268876947)) (node (lf 1126002723126591642) (lf 990866690986606600) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925315) (lf 127555697705016) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 221199) (lf 963872580610654266) (lf 221199) (lf 221199)) (node (lf 99739700883462732043010058) (lf 8707854071681992327180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444023324234301610) (lf 134154512400466) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293523))) (node (node (node (lf 9597689991) (lf 1008926176385433690) (lf 9597689991) (lf 9597689991)) (node (lf 127555698237576) (lf 9150566962934502342742) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045637) (lf 127550328799268) (lf 64327672045637) (lf 64327672045637)) (lf 136905775456441)) (node (node (lf 13892706443) (lf 8265006119719660945432) (lf 13892706443) (lf 13892706443)) (node (lf 12013854871) (lf 1099000917779185732) (lf 12013854871) (lf 12013854871)) (node (lf 68725718556701) (lf 129749620326448) (lf 68725718556701) (lf 68725718556701)) (lf 8658067577)) (node (node (lf 1237127) (lf 837761894768394280) (lf 1237127) (lf 1237127)) (node (lf 140750441873568) (lf 8707745983091911983112) (lf 140750441873568) (lf 140750441873568)) (node (lf 15638241477) (lf 129749620490300) (lf 15638241477) (lf 15638241477)) (lf 3326257)) (node (node (lf 4362346525) (lf 7896134310629814681664) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688581) (lf 7453367392674450538516) (lf 51132458688581) (lf 51132458688581)) (lf 16040714415) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 756683907336044560) (lf 84122371432583) (lf 84122371432583)) (node (lf 1933452) (lf 76972189581324) (lf 1933452) (lf 1933452)) (node (lf 990909030104334484) (lf 990883183661023270) (lf 990909030104334484) (lf 990909030104334484)) (lf 16980599019)) (node (node (lf 82209907356971112272592904) (lf 117657945423896) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515689) (lf 14967079004) (lf 1515689) (lf 1515689)) (node (lf 778327) (lf 127550328799280) (lf 778327) (lf 778327)) (lf 3252619)) (node (node (lf 101715094446217) (lf 1116985074618302504) (lf 101715094446217) (lf 101715094446217)) (node (lf 15369674949) (lf 91268860657676) (lf 15369674949) (lf 15369674949)) (node (lf 16577781927) (lf 1062957271447371844) (lf 16577781927) (lf 16577781927)) (lf 3473729)) (node (node (lf 319523) (lf 981897974504865868) (lf 319523) (lf 319523)) (node (lf 100344237589254090412032012) (lf 91263491948580) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007157) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 1135030259721961548) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502292496) (lf 97861903990820) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16980549861)) (node (node (lf 10403029131) (lf 113259361976336) (lf 10403029131) (lf 10403029131)) (node (lf 1369129474381381648) (lf 778276) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 138003542139091) (lf 120957419880486) (lf 138003542139091) (lf 138003542139091)) (lf 141304224719069)) (node (node (lf 12013723795) (lf 1135012667535654940) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 1044909887320260616) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 107764488110136) (lf 942183) (lf 942183)) (lf 3490073)) (node (node (lf 51131384569869) (lf 11677564974) (lf 51131384569869) (lf 51131384569869)) (node (lf 15637995657) (lf 8117450174931155845132) (lf 15637995657) (lf 15637995657)) (node (lf 7315742763) (lf 129755928952906) (lf 7315742763) (lf 7315742763)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061833) (lf 8265105231896812109908) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605092909203) (lf 107757508788260) (lf 133605092909203) (lf 133605092909203)) (lf 66528440295481)) (node (node (lf 9731940491) (lf 10200776728) (lf 9731940491) (lf 9731940491)) (node (lf 16443187349) (lf 778300) (lf 16443187349) (lf 16443187349)) (node (lf 51133398294557) (lf 891813885987192880) (lf 51133398294557) (lf 51133398294557)) (lf 2105595)) (node (node (lf 117108257235077) (lf 1008923970718318620) (lf 117108257235077) (lf 117108257235077)) (node (lf 68723839311901) (lf 101164197019656) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 107757508788284) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 86441664369572614215221262) (lf 9298113878533520130106) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 747678906030800916) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441399517260) (lf 134155988795496) (lf 1639378441399517260) (lf 1639378441399517260)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 684626310076760080) (lf 11208351879) (lf 11208351879)) (node (lf 12550791339) (lf 9298167937122211463254) (lf 12550791339) (lf 12550791339)) (node (lf 12544308438262509879316) (lf 14764703780) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141303956185273)) (node (node (lf 7600842263877932630150) (lf 963853888912982040) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135252279705766) (lf 945866978798223434) (lf 135252279705766) (lf 135252279705766)) (node (lf 139103322218715) (lf 13153894448) (lf 139103322218715) (lf 139103322218715)) (lf 8658034753)) (node (node (lf 31337759301653) (lf 864783492532666408) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 1044909887320621064) (lf 581699) (lf 581699)) (node (lf 1099008067021611204) (lf 15570108476) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3309875)) (node (node (lf 6509830169) (lf 9298113881832055013440) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688525) (lf 8707745989688981749780) (lf 51132458688525) (lf 51132458688525)) (lf 7852679219) (lf 3473761))) (node (node (node (lf 10268778631) (lf 783705505100316688) (lf 10268778631) (lf 10268778631)) (node (lf 61026184060971) (lf 14966423564) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098999269653250196) (lf 882796790993616934) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16846315707)) (node (node (lf 79724190736521) (lf 138548666662936) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526425) (lf 15839518828) (lf 12953526425) (lf 12953526425)) (node (lf 1827031) (lf 14764703792) (lf 1827031) (lf 1827031)) (lf 3326211)) (node (node (lf 828746454143238280) (lf 116559507521576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 47834057990151) (lf 76971183046668) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500754985) (lf 127556503011396) (lf 66527500754985) (lf 66527500754985)) (lf 3178821)) (node (node (lf 1315106069458231330) (lf 1135020364117164108) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 100948774286038799349235726) (lf 990883183660941348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13724918087124272316500) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 878297594512916496) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 7896161339924160348238) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728595) (lf 12348489764) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 13624270987) (lf 8265105194513416765456) (lf 13624270987) (lf 13624270987)) (node (lf 1532083) (lf 1004410480183771174) (lf 1532083) (lf 1532083)) (node (lf 120410684874907) (lf 882798990016774186) (lf 120410684874907) (lf 120410684874907)) (lf 1153060609606975708)) (node (node (lf 14161436819) (lf 119852807847964) (lf 14161436819) (lf 14161436819)) (node (lf 94902964506261946789871642) (lf 747672310303211528) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 111063023042616) (lf 1892581) (lf 1892581)) (lf 3440925)) (node (node (lf 85837127663781805736280076) (lf 119858445107246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127556637982856) (lf 111060070252556) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846266603) (lf 14764703824) (lf 16846266603) (lf 16846266603)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 622659) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 9150566961834990714964) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929206032956583854226) (lf 1098986069003108388) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13872528070710259515496)) (node (node (lf 3154255887) (lf 92369177608216) (lf 3154255887) (lf 3154255887)) (node (lf 134152768077972) (lf 909834883244310596) (lf 134152768077972) (lf 134152768077972)) (node (lf 53332555767885) (lf 990893079265738800) (lf 53332555767885) (lf 53332555767885)) (lf 2056439)) (node (node (lf 1237015) (lf 1135026961187029020) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 74772159889416) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1062957271447273532) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 1826977) (lf 927847081589702720) (lf 1826977) (lf 1826977)) (node (lf 981897982089117834) (lf 882786895388868628) (lf 981897982089117834) (lf 981897982089117834)) (lf 16980484325) (lf 3539287))) (node (node (node (lf 7305658333200028598407) (lf 8264825971336519286800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 123159932829786) (lf 15772115115) (lf 15772115115)) (node (lf 134704470319301) (lf 1044956066809085988) (lf 134704470319301) (lf 134704470319301)) (lf 1121531563521933496)) (node (node (lf 44531361898505) (lf 1116976278525280280) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 990902975072010314) (lf 1515577) (lf 1515577)) (node (lf 123160135155924) (lf 13288128560) (lf 123160135155924) (lf 123160135155924)) (lf 17249050817)) (node (node (lf 10330428900450345598996) (lf 105564391079976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630403) (lf 127552476479496) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 909834882237677636) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 10805780625) (lf 9150548936441364922432) (lf 10805780625) (lf 10805780625)) (node (lf 44535388872717) (lf 9932767252) (lf 44535388872717) (lf 44535388872717)) (lf 16443662547) (lf 3162467))) (node (node (node (lf 9731907717) (lf 102264245534736) (lf 9731907717) (lf 9731907717)) (node (lf 96218744414351) (lf 882786897200971796) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 1098969576328626214) (lf 135804116164807) (lf 135804116164807)) (lf 9298289549712696230074)) (node (node (lf 79724123619464) (lf 954855485616750620) (lf 79724123619464) (lf 79724123619464)) (node (lf 16711622809) (lf 76974940848136) (lf 16711622809) (lf 16711622809)) (node (lf 12986944728738600452128) (lf 1098999263142838320) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293449)) (node (node (lf 6107144219) (lf 9298122875837170237480) (lf 6107144219) (lf 6107144219)) (node (lf 12027736546106338197510) (lf 1098955282677366796) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311464) (lf 8707854102468317904964) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3293509)) (node (node (lf 1368103) (lf 14227767372) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 93463857414180) (lf 113813078204559) (lf 113813078204559)) (lf 136905641320661) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p25923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5459b8d171c0e14640128d1f06b234cc29a85250a46198c39b86f50efe0dac221845508922f246958e1f0879198e18a8b37183e08d40f685190a6a07ea32fc3150aea0e7a28dc6630d72197a28cc029183d009601285250a4214641aa835b1a2e34ac2a98d31078612546968d2307c220fa28cc025062a2cdc29a85250a42146c68b8553183e34c411a83c10a322e1c02081f90e721be43d88d230a4a148401283c3091a381c69985350e621ccc37686ef0fce1fc42bd85810a2a145c2ad855d1a3631cc02e8021020e16d41f08d2d092a34ac21385f50b6514661f9823503f21cc4376879f1a460f9428c473b9c321cca375c7b7102e1c4a28dc31506ca15d41d1451981ca10620b5c455089e11245e48d2d1a5604546ff4025862a2cdc7038d330a6a006c04d8b87004a146468b83550a3605ac1b58e091bfe34b228dc315166e026c5c380250a6a1dfc37a8737183e08d40fc4519862a2cdc04d8b87004a023c29a8553183e34c411a81f90e661bbc3828d23004a0f9407280ae862b1bac68b8553183e34c439d83150dd6345c2a98d311c0e34cc68085d51a56146c28c808f003614d4292852306de10fc691848d07960ecc6e885b48dd71bac69683151c120d946f28dfc8dd7381c6998d010a36146418a801b0a6a1bac68f809b1bfe2e1c69183df1bca0d9c6988e0f8ef61e3637787f10b691bae70683151c0e34cc68085d51a56146c28c808f003614d4292852302d61ddc3bf86eb0dea1e3439b83b3091a10fc22e8bc9006a383c60f4dfd9c0e15d42ab4d01862a340469885531a2e37f47048e111a5938261f483cf1c11384629a8d011a62386c60f8cbd1be61cdc37a877f0aa6345c1aa83150036381c6998e111a3e37fc1b54e119a0234c46fe85531a2e38361e38d229bff14942918443089237fa6fecd011bca34c26f9c22f03f1379629a8e071a660c542a98d1702d61dfc37a8737183e07b470d8e109a03340460f416b86aa0da41b3803108862e1c04b816a9a0316c470385750a6a07b42ab873b06b216541ca8d231a360f2c2ad85b50a3a1fbc40487de8e770c5468f809b170e0294651859703da14d46fe87330dde1fc42da83e51a450c5660f8e0d183e0c545e4803303da14d40fd87330dde1fc439886ed0fce37cc68b85531a62381c69985351a161a146f243159c2a14947038d33183e37cc68b803d0042041c0f685350a422ad40898d010bae384c0fb872f0e621bac37687510e920a7418a8e251946098439d8c7304fe389c6f08b871c4703e405d473b8a42381c6998e15183e14946f98d17007a00840898d01020e07b42eb85351c2607dc39786eb0ea20a7418a8e2519460984138873b0aba08040268e229c4f09c465e829501ce348a712cc1f03da381c6998e150a4a37cc68b803d0042044c68085d70a6a154c6988e1303ee1cbc37581151a561f7c1ad85970a3a156c711c3951a3507de0f681f69c27383460f4dfb83da37ea6fcc5950b6937ce6fc8e071a6614942908e130e5e1bac3d38e23007200ec5c38bc907a60fa422a8d1f1a5a37cc1e14e239c261cdc37a877f183e00dc1aa8e151c0e34cc29a85250042387c5e4845506d538861e98d1e9c3f1cdc37a877f06aa381c6998535022a34ac224836a9c27384c60f4df9983e00dc1aa81ed1c0e34cc29a8e1f00762f247108df89c3f307c01b81ed1c2a381c69985350a4a008470f8e218efe1bd439b8e109c3f0d546fc836d1792112408a8d2a9c3b165c2da4e1b8aa6307c01b8d169c2b014c63981ef0a6a307c10e8e1503ed38663fe87f09c2b014c639821d0a6a385270bc6850bf1385639886ed0fce015468d855b0af5381e2a88d311c0e307c2aa8d171c2700dc29a8e0e9c2338340fd4e0f83f238361178cbc9c170f441f58e099a3e026c5c34e078e6e1bd43bf8c1f0aaa345c01b83550a6a0da41ee8d229c0b1bc43fd85f89c0718cc0a982d89c0307b40fe4dff9a56125421f4dfd983e37ee01781fc82d70d546fc8bc90036003c55a8369006200ac5c38b37012a04f40b2c16b02ca07226fcc545006a11541b64df78a8e07f26fac63302a6121a6f9c48d092a34ac1ad85d50216109a6f8c64b0ca21b2a6f7c1410c42058432388058e2e1f6c4024ded837a06ec14486c505b537ae33884a49bd313cc28745bb813616841e084f908121aec360869f0b8116de1b08de88a2716ec28985b69bd316b405283c09bcf14cc2e885dd0d9537962d98de38a2a15ea6f0c111021e07226eccdd90e75101e2e784068d4b173c14446a38d461adc3524ddf89f2101a3c5c7cf0f153776404878c8f071bac3c14ddb800e00042ae82009bb320243f247978fee1e5a6e7c35d1b9d1cfe404873e9baf1e143c74dd5800e000c2cb82528ebb1be43ae47ad8de21eb26e9c55b06fd1e4e37687e68f0b1bb43c247438f261d0a6e8c78d10121fba6e7c55508d60dca3c9c6f50f251d56404873a8e831d543fe87409b9b075c275841300ca140c07a8dcb8fae1c2e3fb870a9b9305340a880209b8f053c0a58020828b13d406580c7004210c425284a30b520f020a1c145028600826e2c75f102e20321a3c339068d01c6038807d0041370e35d8dc184b20a1a0fcc1ed03f136fe35b825d065920be41b882f051e208a6dec04106e536ee6dd8bad07d236ca6ddc3eb07ce2ea26dcc1dd0689) (q (ReplayFast.packedGroup 6 0x1f0e40887c28f6720443d9479590221e523b0c8110ec11f7e40b87de8def205c37b47c1902e1f023ccc8170f311d7e40b875e8fc71fd43fd475b8fea1d6a3e6c7fd0f991e863fe87a08f231ff43c8474b8ffa1d2a382c7fd0e091e7e405879e8eb3202c3ac474990161d22396c8090e591ba640486e88f4f20243d346b590321ad23f0c81b0d691f7e40a86b48a3b1f8428e472d8fbe1472395c7e30a3906de39581b68e531cb40db47278e5206da37bc727036d002e37b800a8de71bcc00546e98dd2002a757c04308ce3a92192c33b06490c7e19d831e86430cec190432386760c8a248c4ed092111ee277847a88fb13bc23e43f789e20fda1fdc4f107f50ebe1ac83ae87670d641d943ad86b20eb2213c35b084d3ab6275850089fb13ac27e44ff89d613fa748c35d1d213a160ee8e849bd713d46f54dbd86ba36f2721c4f71c8539761b18e5c9d571b6437747d98b361f6271ec1e51c79386e1b08e1a9c5317ac71447f186c21fc2754c5431bf51bb619d86ec9bfb0d846fe438186ae0e023f3c4f50fcd102e27c840a9d4f0d846de44a189ea1282752c35d06e50f161b083c4877f0d841df43bd86c20ef2202c4f90809100e27c8402881313e4204443986c610e2220c363088110ee1b1843a891713dc245448989ee1222243c4f7090d370e0668dc287230d7c1c843c186c20f021e1c361078510fe1b1843e890713dc241448589ee1212254c4f50951129627a84a4894713d425144a789ea129a285c4f30a15142627985088a1b13cc2864e8d86be3a32744c2ff1d1139561b18e549beb13dc6fa4dcf8086373a751c1031d43015c1094e9f82be3a763ea871590061c5274dc1151bc2390c02c4e99806a0daa3dec7db0f793a5e0ef81029d2b07841a84e9380ae3a2c1094e918aa60dca747c1e302f13a3602e857107213a2e06880cd00410dae1aa836a803314ac00c82129d1318a4743c14705b13a1627586d90a012dee5e18ccb03222dea6dfc1871b7d3a0e36c84c3025239b47088e7c9d030cc47404be397c611342248bd297c72f8c22a8d72887b0d8c21e4e818986398273fc1491cc939f60e783311cf705f40ce47b982fa13bc73b84210f821f0c40b88110e361ee40ce81a708f539e636a84c31cda07443ee819d0e4b1dd43924e6183ba398273bc1810cd610842484e758ce60ca2282c4eb0a092f9e6bb8be708a236c2739c14705a939c627586d50a0218fc737c7d51003200c4004e6d89d6074426185009cd727544ee842113c139a62b385909ccf014c01d808c887b17ac21e4e6589ee18bc1c484889cc7078c0ba443d823e10f2730c4eb0db2140437c83469cbf0d842d685329cbb045421f4e5b802e023272ccc55088a30e272bc1870659395627a84f70871394e2b7856b0d95394612b8328853707cc14d4e4f86c6045421e4e4d8ce60caa725c36308791bfe3f587cf0dfd0d3e0f0834e9c9319cc1964baf850a2e862e685c90a652e5e5d08e49172e0f445d74e49974239241e78b9a9c930f545d0cba317420f9c5c84e478d7e1adc3304e45941a286c2588a129c8705242434d7f87ae0f4c6bf47d983e2024c12a477f8f9e1dfa38ec1b9038205e2388c7cf0e210af636c8331039e060419d87d10fa61f6440b88110fb61d7c38e87710dda06746dc829902460b7c15e4e418a96159c7044e3f8dca07a41a74e3d8192040271dc6df06a138e636983449c6f07941a84e358e7e1cba719ce090db61b2a718c35f09f213dc1c84dff83ce37fa717c6e50a1d38b632786570d951d460498252820b20243a840ff820a06f407f450f89e607a42874e2b83be36ae06580fc9b0b36ac2a385431b0936ae61e853f187d2fc6116822117e135c6603821b18d105ee0bd8d6f0a8a36aa0bdc53f0a8235c20bbc177037605ea714c11f08811bbe19c86ee9c4f00ac1b4405986be016406a83909c4b35a41f38d9e9c3f00846e382ad05b1386e04d83be9c2b1da43a2c8170e89384e2758503033638463e98e0b90221c72704c66f0cda14ca703c1e51bff03240814dfd81360f025d3ccf107a2338241fcba71ade20fc6af4ba79bfa0f4c1e88ba69bfb36441f58b9c9bcb16a41de86750a652d4610d8c5096972d2c5ac83d116a137462a686550b2134060d780f2972705fc249483f87b20f445c9440789f2035420347f181360f0a3f3c675085e12923dbc0c901fd1bee27581dd0dde140c37cc7710deb1f6c3ec46f183ca040a377c1dd06911bb633581810641198e27a867d0d9516ce2c1865883f714f40fd43818abe01341c0455783be05e228cc21b062b07e40fec06702d71cc440586fa804b14d40128d2f0a9e307c68b81ed006e07f468587370dea1dfc39a86f10ff61ccc37787f1004a34bc2a78d1706aa307c01b854d1a66152c69885350d0a0c541b685b902d6165468f4315804a34bc2a68d330a9e345c2a58d310a6a149429083d11c160f9c68f8d2d02d60f0c70b84950baa34aa012c315166e307c11a8519004a347c29a85570aa634c42ca81f90e661bbc3f885b30aae154c6988e071a661a14685465f83ce1b946f44557862a2cdc60f823503da146429a81fb0cc60c5459b8d170aea381c2ab8519004a347c1ac8d330a6a1cdc37a877f06d20dac1e983cf08861154224865f170e34b45e48d2b007e387c240813d02f2078c2df84e68cc7) (ReplayFast.packedGroup 6 0x12a27d7c14902e511f6310814108f93eb60f0834a80d300a4118854700d205ae0b581f89f571b6c305865c9b731b446dc4fa98dc219727d3c0c5018e008203dc07b00de0082763cec706913e960be866906413dbe0f48f6e9f4718c416e4fa1895e0e9c2068d8c9f3f13240cf4f9d8282188423d4b4798622d1c1168cce9e1f13445934ee383ca0d2a611c23118252cee2a4836a8e4f05f419a8726964f0cd477147278e4e3c3a585cb0b164e308c1168cc0964f08ec11a8c0296172c9c59d822f16153e6e3b28eac9f330794176834a9f2f371c01082a105b13b06152832a9b7707440bf84b3172f3b047564803972e200c6dd8d609f2b199c7af4f9382a607227c8c1d702c13e3e31086428233047408c81c89f1b05047c24f8b92a626347878902927f131426384af127d3e2609980209f0f131426384bf12653e1636a8f0983ae3c226e5cdcb14c53e0e2e780d508113e061ca8393049d3dfe3b0876a84f7385413d4ec383ba3b0a6e5ca19081a28ca680c8ab14c6104c50c47279ece067a38fc1cd0e1a1c8c6804137815a07342098f171b9603ca068c0d1041e0a22098c131026e00820ccc429090d056e0be833b039a1c7c0cc80db01c61c9c38a815a8e3f1c7c38d87150dee03740ad4f738b9e3dca772c6670d15285677281a292873d9c0ce4925924a250c2688a14924b132426289249efb052c16a4f7b8f361f5a7bcc153091136e67568db90d11374e3688dd29eef3a2c1444f7586c60d842514f7381aa0a227b8c18503913dbe372850c9edb1adc35d84a70386377a7b5c2f506a63d6e35c86bb1eb53da6409819e9ecf1c8c3b14ee382fa19a4771819e9ecb01940b14f6390261a227b0c33b0ebe1bdc190813f05320b627afc17f09213d760e184a69eaf081414282830d8a3d5a7adc2051eb30a247abc1c505b53d562148df49c4f03547134f538e121e027a8c0411d213d3e33d825f065935c601d8d7100413d366b8808c9e9736e47564f498386040a7a3c7150eda0d227a2c387080931f65a38c7d043630c20b1c1d10252058c7364ebf83ba3afa7a1c0c502012e9e5d38cd49e83079c36e8de89e7f0e0c1cd4b1f96ae2c4410e8b1e9e7b1f0c3e94f3b868e3ce60cf8f378e461dc279ac0c101e53cce783836a9e2b06f46f44f139e2a095c1a881b9037a3c4a798c6c11dcd3cbe128832382fa0c8a796c14909110c8e19a83229c77079471d41639d3a058a795c6b90d7e1a82794c7090fe53c9e31586ca8bcb1794365457d8afa3c963c987309e471dc437a85049e4316ac1304f1f8ce2135c3504e4984ae3b9c0e18e489e3b05f4198819e9e370cdc36983469e33073478b8ef1866a3bc278bc4c90da20dea78ac2570d6e1aec19681c31dcd3c4e7738f118d820cb2787c17d064719a41914f0d8da60d1c3458f0b8fea1daa784c5051d3a0582783c7390f013c1626b850c9e07096c2d7407d80fa02e407f4f01868a3ac40b04eff9b8e0b6a77ec08901fd3bee33e84a89df3078418683529def02e405b80209deb371c16a4ef38952129c21484e69de319a40be84c90da207443e887d30ebe382c3fa8323064206740cf868b0d1220442cb85d7021202b42da87ef020a0a6a777c03f01753bae33b8eea9ddb031c0814eeb83060abc1974ee981923b9e12b82869dcb1c7c38a815e9dc71a2c409c72510253b8606581029dbf060433583229dbb051c16d4edb870a14ca76cc0530425374e6e9837a9a0334040cf4ed78ace084a76ac14102c13b4e0e180fc892705fc25e8667092538ae0438e2a9da306cc0ad4ecf87061012766c12903393b2e1c184091d931b142444ec78e1a1dc2762c0c9050d3b0e36c83469d8338440cf4ebf8db20d1c37c837a9d7b051c0ba4b7587ba2dd275dc19f1c220dea75cc671094d3ade0f3850c9d6b0b8414883429d67079c6f44eb18e2e1dc273bc17f0cce38e621084909c4f173c143472181de067c38587209c271eb43be4df787a630da6f9c1c502f137967568dd38d1636e63fa87d29aff05040af4d71809e01440e44c158aca301e2a585908fc306dc3f04bf1802a02325c9c54b1cd1206e1c184888fef199c3fb4819980e151460a48178da220562648eac8ecb1d943ee48118d1214fc34545bb8a9616ea0a2c0c502891ee625b87b8857b12cc15e480f83a2384a28cc0290a31202e5f88d708a031b5428046fb86721bea404c4ed1ced200e1ec8d7e86e70d841b947fd867238e23fdc3551c4d1d462cd87508fef13b45c947db86ae374a3e7c0331bed1f262a38e0083f707b40fd45b386c23792281c6250b650ed629e8df283eb07b40fa434986720d2213dc33d04f509560f8825484a707c412943b186b20ed21bdc4eb0a05080e1ab837a83df07bc101420183de080213ec33d04f909e619e8278853b0d641d841f383e60a723bac3391b710d1619c834486870ce41a1436986aa0da21b3c35506cd0db61aa836c86fb0d5c1be437f86ae0dfa212c35b0849124e276849287f313c41fc47298eea1ca23b9c7750ee51d963ba87648e331dd438c470f8eea1c3a0dbc7db036d1c8e3ed87228ecf1f6c3e4470d8fb61c3238bc7db0e2d002e3b3800a8e9f1d9c3a747398ece1ce2384c7670e111c063b387008de71f3c37947a38f9e1e8a383c7cf0e0d1ebe3e787ae8f371fdc3cd47bb90061eea3fac811101d))) (q (q (ReplayFast.packedGroup 6 0x27ca1bbc4f709ea2bbc22c843a81fb17ec1ab84f509f215d451f905112d229dc57580fd005a063c5778193095e123c56e9047077e40f4552808f15ee07c41f680b3123e24641bb8702891f123c1eb891e895f13cc27b84f5123a24d4257893692d328fc8288aeb1f922bbc82a8add091e17ec27a84f915ce0fd44b44a439c362b721e2c5930b2a0f1456e4a3f8bf60dd42ba839a944b1b546dd4a0f94462904208889a92d30f244f744dd9ea213723e7c1ed0f9e38d43a848d98aaa36f2447c53d045e409c36347e39f8207e2363c53d045e15ea1e2c4f509f2026c1e2463983e214dc7ee45b9895e298228cc72d088b15742ad85fa86db012428c40fd81fa40f407e9047015209a207ecaf309e613d407e8a87153214f4017836d076a137c39b877f0c72119c234844486db03f45438a990d8e00bc579853d03da2aa45598ea907b2165431c85b90886119c234836c8d8f00bc579853d0d8e1e0439c8a8a8d8f413431c904f08890ed601783b48ba70fd47ed436d86b21cbc39b877f06da2b0c56785d30baa1cb22dcc4f309ea1ccc70c85b90d02138231cc45d207d17de0ee86d906921be4742444595922b7457d8aeb08920db21cfcf5306d1063e232905281fb2a1c2228aef073e2b7407e904b0d7a1b1c32c83d709ea2bac2478a0e81fb2bbc222839f15ba0f5c8258af309ee13d42fb8afb0c722bac2478a25031e03f450187e30a0903f627a84f913de0fd407e8ad48fc713d40c782df0faa1f7438a87730fc635fc46c47e389ea063c16f816f123e29ac0cb8345138a0c343f18968831f063c48f40fd8152071c0df84f5072a29ac57380fd01ca223a512c4f309ea282a2fbcafb0c762ad2211c71302c10dde21183770dd1174e27b84f90aba156c54f8e8d15790e7e56486c7088a1af432c8aef15e614ec01883e90bee28943c087090e722bec2e9863b156a0e7c54c821d03f50e7e56e8091006213dc27c8aa11d1a0e7c0b7823f1cce036405747e384762aba2fdc4f709f22a847468ad48bef113c57d45d395f600c429d84f309ea113c512877d0fc6174c2368a3f148612c42fd45d3889e14ec27b84f5022a11042e985f688d7010c748444588d62a1c6e78aef151e1b0c549844515392a3627984f5096e2a3254ed04115d51116222903095270f5c82086c309e613d4561848f2062282c261891e951f410456c8ae115820fa422284f309ea27ec4fe84b312352a362618a0a88d711ac5434a8b8a7a37ea235c46308d6110c579900f151a2a745498a8f0a7600c4512848f0eee1e9c80682b51515403e579844308d62b24017853d201e2894577500f8a7a403a82ac4f509f2386a829c4f309ea137a7edc04d0abe0dfa72ac14103ae1b4474f8eac9bdf0b9c6f744dd8d861af427984f50d3a137221dc43b1caa148c7ed505188be4102827c69b09e613d423484dca09b154c757436d87a60db2825c461207d403e783900ea09314b4220504789ea13e405285ad0789411620688dca08720043234a2587d20db2377c2d905b60a8c106853284f71b6437780c30b8a09ea449c4f309ee13e4512889f111a10344494a2589ee13e45128411082627b2512c4f309ee13e4512840f140905ae0b5806ca07f13dc27a903ea083177c72a503f822a10ea714c3631c5140f627a84f9207716841de468d8da21a3281cc67d03160cb2462c337066a2312707c5950a82383a81bc4c50c8639bc756431183c20c441a9503589d613042fa85011cde190a819c2fb05b53b4e0dc8ed2a063107c25584a1091e0f5c4fd502f8b420f02816c1ed0f9d40ae2938212a05316b41e150279e4a07e2812c7391d51408e1f285b4a04302441ec80ae9faf08d47eb4fe18b2a3f8280fc6bf0d72407630b869ca03718cc2415019872201541d1501784ba061c1934e5d892a397280ac6d7068a201c3214fcf8a9200dc2218fce9e77073c79d4ffb9ff60db2809c5491ff94036086900ca0231524807c0371c0140362ec8426a0171b5c3218349100f1dcc40350098dae0d22803c5210a5a187270bc011003602ea707ce0f06d9375e22685d51c2d1bfe04d80ba80cf019c37f857a853b375c14e4fe79fce07e2802c0d901753cce01b8f329c0b09bc13285a304c11cae3c5872a8f1338143c45003863a0c6c3f050018a4e17027ffc00d002e04f27fec0371f9d3fee3c087391c013fe62a8861d0a5a17027fbc1411f1e3fd6402815e9fe716846fe4ff18aa21a6c30e4fef8c321702725c5df022a118c7254f339e6607e27efcfdf03ed3fb601b8fe29fd702641304fe9806e38047f3c7370efe0da27f2c5ad014a09827f1cfdf03f13f861e585b49fbf3c942bd4fdd8b2e1cb27edc0111d493f663d687888afb14f42be81fa9faf00a40fd47af8f5e1cda379c6f30e6d01a60ac80689fab16843f84fd3802a02ea3c6c78d0e653f462a78eae9f9f3ccc70042038ab6080a7e6c4950fe10ece049859b07653f262aa8fc89f97177c30e4fc988ca36f27e3c5a10b8104ae2eb810905361d5c08287110ff204ac17285f69f8b14dc2da47058e0a1cca7e1c08b02f13f063f187349f7f00f475247df867619a43ef45e9886e122a2f2c5e90bc93ef6334868a9b8300847458dc09f7700cc0fa4fb9815a07340cf46158c0618545d04fb7850e0a2412d82090a653ed635c84889f6706f46ef4fb18382) (ReplayFast.packedGroup 6 0x442c07f8f490ad244241af8387016e440c77b510ba2160e8218ac0290629442e1ce835d01fe02dc03e86c522160b7c657510b8d761b243608ae122164422827c6d7209d442e06c80ff0b1a01f41ce8ea506ba244c36285c7019610143f8910b221a090484f8a92a21b41f41238a931dee10bc86bc2a921ad442e10a804500be090460f8b3703fb00a40fe81f4a21343d42e85107885a121a882c35f0d8a32ba881c6c104ce3b0487f510183ba07440eb88b0995f2af47cb4c97995e09cc64b50ff8b4e098287ec3dd1ba943ee0ac8bdea04706ec81150f9818e053c02f50f785de093a87ac5a704cd43ce4f48915066a26b25f0cbd917c20f445e850f1922e12cc4f150ef87a23752863cabd0a610ab629982ad1ded244e0dd90c6919f233c0e589128aaf0c1c2ab50c18ac215ac125452b8a564302876c5a5078143ae36490e9812e02540e450e7898e25922abce97038a155a7a4c1b91e91439614f8e4d21c7070416c50e186c60d7423650df803604f286ed0a50581436e17284c70ee943160dd90c49f7b0b948664dc59b8a3ef283ec0cb0112040a7bdc4c920fa3dea7fac7bd0ee1285609484cd1429191e7fa8646938b12f44e250d9947e008286bc1bb03721b0436285ed21ab0adc0904e9f898e203a73cce9f035a04a473c501ba1aa406c1af8ba0a1ab0d8c5d050d3a0320e6a868c3051c7d433e178909ca16b08b45904807839e0cdc3fe88072169417e0e5905f0689433609481d5066e133c3fe905f8eda1dc438a872320bd432e0dd8486a1930b6416b814f0425431e0e28102a18b071408050c38c1a1972860c52f0ba142fe74e8eaca10f04a484350bd853e0caa82fd05f02bd42ee36086bb0d3920364068688a17315842c849439e360cd40be8942a1330e0c84c4a938b962a4a85bc2a7065542d636785f50c8542ce3648de1027942c65cc8dfd1ac542be6988d1707d62e1a854c2ef040a42a2215c6c10d8a10ac30385eca15b00fc09e50ab827205da854c2a305ad429e0a982dd1bea42961b185eb0a653b260dd8ec89ed70bd47b582051bd9428e180834ca1430bc4743509f85460b6284ec2a31d0d3a7e0eb81291d3e39b2335cd2f092308bc60f41818cd60604248478b8a8607e2324c6490f15326621984de8c9308bc32446a7853217b2324c2171931191632486a70c89426e3108646a13310ac2414e359c6a08dc58550938da2424a84bc307049d42562fa8688a127131427e509189520704245481390260672847c40d158542362a886589e973d2c7de503585ca40d2592c22f042e2c92845c63b1b4142261168c589d473b647514bf9847608841168bf8a10f3fd432150858daa1412841c29f1c0542060a982dc9fdb15747f64ff7825217d47fb507f840a092283ece111d5941ee36a898a8d1b1fd43465079853e0b0283bc1b909491086210847aa067060c819832a8dd71bac0b0507589920cdc3ba507385de0b0a838c20520df0bbc124506d853e3932835c29f20d639325abcb57047608bc588506b83820b725abcc4f045a2d5a834c5511ee105ae014816a9e131b6478450679b8e0b64832c11b039120164028160a0c7054c16d4fe7860238fa3f9c03703f1165e2cb87f30b69375601b8fe68fe71fbc3f9873f0e7237540fc47498e921cc40fc5061839e3b9619b87fc8f8736d45d583eb1aed06963e1876a834705fc7b48ee4834306840d281a2a03b1b0435d901ca0bf06b40ce505d88aa2a2a02cce8d00b20a0a10fc239043e2fe2780c6d71e01416e35d86c50c22196a829c97320a6261a82cc2e711a1415e4e489e5081a274a829c40d12d92c5e02e8212960f2c1c1118b16a0a32c4c1108bf4a06303348184dd99bb215ea44bc89711521034448504f83aa410a807c987201e257a821c34520861db2825c6bb0d8a1982820c0e716d91e2e62c822317e91cf6029805105b90e0639e878b070140fe0f18de89e030754780503583aa403a819c117039140c604c8282a047071407d47759d0a1be43ba500f8db23c8c3ba500d83ca0d4a50ac1cb14293dc635d86c50cb102d61028f70816302d400180b09ff739bc2824fe181920a0a7eec2810ba13f6e1ee83e516cd3f1661b83eb16d53f0628a8fc49f6f15742bd87e50fd61d543bf8ddb06d105160e181449c3f2e847db45318a62387a611c62b18453e9636790349f3f14dc8114e0f87a2383a7bdc1d11f3d2b062b08ac0953f074454f4a8b8a922a2a7bcc5371fc139de25b8e769d6b074c75a450189d614027a9c5491ea52af60a78abc951b13345464f71828e40ca2f4c62b0bd13c6e19a8fa49e2f073c78d475183a23c5a0f8c1f10ea11dd636c87749d2b1b7c74a4f53806e0da278ec1b903860402645c55b0aba322a71acb0b1bf708ac11c8b169aff12541e14c238a623724010838b09112f963198f7895c315842b186ca95b3095c81c4acf813202541434ac386f63dec1fd4ac18b3a152c2994abd84160b6a55ac237047a308a100c55d04012ace27c80cb03912aa60ea815e95430d7c2b88e08953f12cc75647cd839e07640ea88568f571f343d54a5589d613bc52a4a9d89862f92549c5c70a651bee36c86fa951f178430e4a8b806e3fea530c6db0cb128fe27a8f7086231b8c188496983ce040249ac6130a351c0e1858174895f07440ce448f839e3c7221dc3cb07ea)) (q (ReplayFast.packedGroup 6 0x18ec67e4a9d822604f22ddc52b0b3a01f4044891301fe430405b85d101962a748a891050b754546120805f80be41ba54ec08921ed1be60948a9c8a0b077436c85050df23b0a377c2ef0ddd35266ad863b1aad34d66a483db079234d26a4cd49078e34ea89ec35f06ba0e7289dc259016e09a245ad10103aa073c45a4813823e11ca153c257054e39d2345c8130d1544ce12b8266a21717347cd8605228943ae10282ef0112091a84ec281048d41be36086c50042451430282a9058204542f64f9b8d821aec34e901d0c0a2e823b2c7510eca0c8a77cc19909c510e60c2910a827f10e435d813f1df2025c36282fb105e427456091409e5f13141bd488982ba22222dcc6c90b4e09842dc809d039137160ed8dc49d9b13243688f9a9d7717d42608db8812f025c1374dc5815a131c75d487d815a103c5c5404d809a07ba402cfe504d11ff60a088051f1d04fe35d90a3012e10e4417906f0872449479784392252025c1779137229e04fc87989150ffa26b240ac4cf1d991ff621c912903a61b3c4c98dc50ec61c8c3fe84d113911ff60be8fb91391056e3678814827f0bbc89b81d3105e1b14172828f120e263c7de833713361ff43b4875f1e3621f414c81231c060b64895813f09de056a797c439105e025c797906f85de09bc13291370b3a16fc130800f003641bc8a88ac09e5f10e489288ad0872452c894913305de44dc0ae888710d621e443f82e50ffa3dfc6e2c17d0cd20cec2e186c51e360c8c14c82751c060b64895813f09de18843f0487d8d8a0bbc78d83230532094416b82bf04d2083430d86070b3a14ca433c75f1e5d05760ae8867066a21f24e2cdc50645267630282c0914300e405d4865938a27320aec333066e219204bc15d08721aec04b8ef9207e22a2390c40f1461025e35d90a3087222848a984390d76267487588a10e4244940e980a9012e43dc89e803913d2245405d86cf013602544d689c9081e13444e98b27080a0f741e583951ac143ae21c88ad224a1aec4ce88a1015243ac04bc6c121ee00e405d8099012e0cb2875d14b110e0b944358891227621fa390c8a10e4210e435d8ef9105e057445481e30d8a0c1c84b8039028e43ac6574721914210e48a98720a29b45344ea51538d76428c4178e1721ee00e405d809904ce16742df906f85de41bc106853322a30a8c85f514b83aa072c43347218d7610e44ce88a10e42452a8a7c9e9051e2692390c6bb21461c84892514d851e266a390c1d30d76428c05486c121ee018401c80bb0132025c196913d13d224544d689c921e6264c0be84d1017e1c828a5d14b0d76428a8a5c6bb0872267489282ef110e0b94691508b9a46422c6d251498b3a1702842c1db2109451e2588910a1eb43ac05d50bf85720aec303813c82bb0574450914082bb1aec85190f5114210e417790bf224a075c41784fb0d921b14127824900c200e46578097012a44c40f5908503921f5409f82cf0e2a057409182b8a28b16748a1c5bf0a6542fe1778439224a43d427d88a103d61b1455e882f21ee385c01c802121d604fc44386d505ca075c87b806110d622447c884c7217d40ce8198020a283022c84b513f8952137a87ac4390d762676851912891431aec85182ef114210e4417858d0ac21b1484e90f4914f448c13348a185de15842ba80a908721b142c6882f225244944538de7226e22840e9913d13d224544c990f3135a272405f866902fa13440cf871b0ebe3d8478d84ef0532380c4ce513d83a60a3c17289a5120e265c4c7913b866e134424791399e6e2872450c8a1110d44de36086c521c70a7c871832a914f1674560907d0b812286892882f0152379c456912905ca07544358891066e3ef4268904f143a226c310877111421c8c7aa88a7033d44d620989c8a1eb14cc56090f4a2671b5c4434de78d821b2435d86c504ce1a743028a930b4e379a898c413225f265c14789c88f9f09cc3e748a782fe229a895c99d114122a689588a8933b267414789dca25b0e0c5f2512b93ca0a3c4d051299156279c14789a2a24b2344430828f118542663629099152544766b48da3224a4472893c119090d44961e88d8aa247026405d5121822a11b202fc38700bd43ee5aa90fb1a4544766b48da3189615046ea4fd3801a3f4a848c6c10d8a424288dc0f720663bda881c0b72189249613780b701f203dc492478b805e1e2a21cc08908713d2e2648f4aa02f0a7c80b50d78aa2170283ec60505460aea819c6c9022e41922dcc0a121fd155e2ab85b894cf00dc0198bd2924b24940384a1d8dae0d12295c35f0a55249636086c904ce40cc87f45b9924a299a2abc925143a24942dc4439a206167486085d120fa079c48986c5103641f47a4910301fe02dc03e859d0aae16ec1af838707fa43dc2c685c12236435c21c859d0b1a170436086bb223a1a7c88fc605152544762ce85c10d821b1434d85ed152510e636086bb223a1a7c30c86050871447634d84df08ba0b0286bc35f1c52441401090d71581446e36084a9094e445c21e869b0582446608a813c8b77032c2ce852b0b76101288bc6c10d76136488ac6190d3d16ee7ea839d0742154c75285c109b218642dd51138ad20e42885d10b095144461e38dd48a570d84295910f81961012886c6d50dae2792821c6d72085442e253843109cd4426063805ea207) (ReplayFast.packedGroup 6 0x3b728b0c4db0a1145463138658a2970e0c40d8f91838a1022758c06505223e447588eaa8c87050431086d706921db438a87bb10022aa47ce844d0c8545161c183a0a23f160c2c48e08a2370e0c7c1406d8c4e1222035c06d000201aa87cc6e10a112e464a58873051e257a215d14d1135089e2158b910466089c5f64cff8ada1b2a660c0211d16014c1444c75842e08ac63a4c0383b20d1a5dfcbbf19b233fc22a8bc2885733042158c029e47077479140fd81fa2bca867c1e3177b1b846f446f38a96149c2cf8e2d0b2107d60f6821b00921bcc0fa48f9929a065e19988f88327064c0cb8bbca183154c2e045bb86be16ea854c0a51fca3b04010494d91f6258419a894c928f0ccc4a34c0585023012532c6d113d1250652f8a65097a250284fd0f9130d395e22a90129baf14fc6eb425d84ba395a2b5c5a70ad531862a48c608d4316c4350506383a6452a81bc6df21454076316909e98e318b485444dd9f921372633c6e11d65304e31690ce97f318cc8314b178ae22c5a2f4c14d0bd12e6e3679036972331c410c8c1288570874632405f80be10ac36086bb17f21a7430c807f203a3a92474c2e105c623a2215cbf9085609ba2ddc5690a6510ae36086bb17f21a7430c901d00be10ac8608073010e16ec07b80f918ce0ae488d835f21720e6a41fc83f12df2e6c1ee83e507962e4246fc96f223e237c4e5511f85c60b9c4654de78796344a5fcc05f0b7610ac86085bf217201fc5fc86191d4a379c1cd4ba99aea2ea41e98d949bcf2fe4302835f0ad245125fcc6bb0d821a7c21582c3209a16ec86085bf21720e6c1af856920fa451246fc2e111bd14ae1ed83c919a510ae2158bf90b9e14ac88f4bf980be01cc21591510b761b0435d86c5203a379c34e860d17f242e40a9911307363f241374ba3974623f26b2c9c913620cc44914ba3929e0cc44ab4b9b97360f341ef8d6497372e6c1e38ba2a2bf112c80950dd9ad242ce1f48ba4854f0a9c5d0506f9896324410e8da0a03705a40e4442b9c7610aa80ccba51b160f4c6b4500f8ac217424ddcc0d20263352215c5bb0b7e10ac17990b8916b112467a481984b20992215c5bb20321a6c25586bb1d660b7c40c842b0736413416082c5053e22d2215c6c50d3612ac2df86bb1d66017c2ce85bb072a10ac2e78c0520d622d63248fdc903316ec02f808720321a6c25585bf0d763acc16f881907360d7482682c1116a0b14151829f152626ea40cc05f072a017c2ce85bf0d3610ac1fe856906be01fc03986bb1d66021c80784431032303c7fe8cd6a01f16fc2ce86c121ba137c0c4906e885715a41af80730d763acc80785d1054610aa80cc6c10d761a7c2dd85bf0c1a42e402f86190c0a40642e785cb0a56451280cc07f0b7e3a942ce839b201f15a480c901b0ba133be6078cf9043a31b2666c28b132d319e01d90b2980b014c63d4bc58d821b142458b6b838212925b4c4bb098e28ea4accb6b078e2da245dc8bb02c625624ddd00f178a319c82b85f7137625025e2cc0519992efe6778bc5089e2efa677c45308a23372635c28b1335319e6068cef043a31aa602cc05043a319a4ccc28b133136ae0f38daa81f7032407d42239a5e088c63950f993ca0a2c4d04b07960e458273ac29f1ce9403e829900f12a217dc4af505fa2ba257a7eed15f12bd15ae2b58fdc97f30acc16e4b598252417a5a8cc9516a22d62592c3e507962e7a50ac3e51429017e02f80fe960f2fe45928b0683fb08b40fe496f917a25bc17289569e0f40447838f529bcf15ac13382810032379a02fc5bb168a017c30690b90172186475283a280bf02dc05c8b450d821aec34e859d04c645a47f0852b21f2140c2e880cb1226017a54ec2c3153a0aea87cc6c10d761a741318fe10a561a7c2dd90b90746413416082a30542451477b856921f145a636086bb0d3a1a7c8b4904d22cd45a635d86c522d245ae179865ca2d32d142dd90b90745459e1618c99858a0b02215c6c10d8a173c5d091130bda10ac64c4c618a8214ec63051658a7a150c2a48d80991f0f1c6474c7b8ad6084a5f7cc5107a2310a40cc8190a8e152466e4b458b7e4072598ccd719fa11545e04b19807e117488c4b09966208cc58445f98baa17e2586cbef168a2c3410e8b1897df31ec617822917dd31ee10d823518f5458e5968c6d0436303a726c18b1c9945865968cf9045231b28afc9870eea45764a983311205437634d84df22ba12a409e90dca2bb1a6c26f84a9022a456e08f82c0a2b32cb4607823519f1455e59b8c1f043631ca880c331220125464ae8901066225425f9c5c70fe2443a58fcbf3163d324e3068a6097e7324c114823517e5324e627821b1925430635d86c521853e6e5da8159183d2c0e5e981591a2d233e0198b028d4315046c245bb8d7616ec36088cf0b92173c1378f9b0d3a1a846fe83630c320224860513f99f6337c675843b19c543066ff8f49227d01a65968cdf19fa303c65e8bc1009601a2492c3cb07ba334a467d0c10b7614ac49248b5916a233a860c5bb0a564074860511f8d821aec34e901d223d454636086bb0d4143068608de693f712cc4fd510182fa3cea467d101119d12be0bf84b3095d16ee2dd915101121eda4ddc331137545565bc8cd719c6303c1e991538a9237528a8c5bb04c608147f04f239e463aaa882ccbd19f2)))) (q (q (ReplayFast.packedGroup 6 0x13b401184151bd21ae435d87a10911105671784f109da06c40d581bb037a079c0f1848900da1ae4362850922c210242558a2f13de274451688e31256225419b82e522723ee2011ce2f09e213b401181bb037a078c244806d0d8a102451089d1145a238c49581290829008e5de8de90d721aec36e84891f22008a3d0c1c5081228aa3cec3850b961022011c4f109da008c510479189d613b452f478f880610143628787838a122a3c1c403080a1b047ae46b383163bea011c4f109da008a33cc3cb1599191e1ed844907be0f1c22a8adf14e62a0458c8ad689a7424420144258cea19e4299441b89de13ac52943b186c213b427783b105be0b9c17289d912b60edc80e86ef0c6214ca20ac2e507631acc0d581b50d52191a1d7c0cb08110df602584251fb20df21d6c0a307850dce36283fd0915080e00790de804728b42fa8a2e8007000c0118575012213c427583af075a106c2698aed06e6080c3c387a1082a0f941d88ac686e72aec568845906e600f41d044d389e213ac1f084150f3a1e0c553441b95f2000c0118ac709a6106c57643af95f2000c01183af158e1e3c57684d387c2134c574478f875e106e001809115f22ba47578a85089a10943d387f91bae2ada20bc0410dfd0ebe001802301222b1c1d783e107ca2bb41d8ca7508b236f21d7c00300462b1c1d7839514d10ebe3c78a9680470f7420b400380062bd41d780231ea229d2011caf907621164221802315d210941ca87b1083629a21d8c7af007a0e5453a8ad304061e1c3d0879104c62a8c1d88adb01364622434c0d300411ebe1ae857501222be45768a7514d201041d087af08c229f41e48adb1faa026c8178431070e00823d7c4430f5e2ba21d7c003075e0d740488af9007a3a941ca844310d22214576845900472b4c0118ae8910b024427884ed09de13ac25583e308e222144f78a03141642648ba850a910b13c427784eb085e10a450289ed0a162a4c8ba4869812200f4752844315f23abc43443af80062bd40488af9075e3abc235844310d3118457683e3230a109457444a18b3e168425043af80062bd4537857515f227e4434844314d22bb454b84591fae0ebc57448698aea000c57a8a6f13f202a40488af91d4a003c44683cd10d222140728a68910b13bc2758885070628dc6d5889890d30f340078a6901ca21a4442d02f15b521a65348aed015213bc275838310d2227c71588ed126e04a453d807d046a25ea434c4ed09de36ac7178885113a13bc26b8869114a1abc0d881ab0d5213bc2fa88a3219e0cdc42e868b82521a2a446c0a915f21abc27884ed035613bc27589f1140a27b45018dab1c5e2bb444689c309ae039c48e8a09066e3c324f8c4f109da13ac1c189f113d627bc57684d713ee17d455689f493f30d740488af909e213bc25583e314fa2a444fc914513d52a462298a8494fb13c427684ef09d611c453e8a0513da280c2848385085e3db4541c5a10a6529f627884ed070610a44f74a6f8aea0e823d7c4250f62106e8bd8a96875f1ebc212402384063f642124003958e2bd457c853900062b6c1d783df07b629d404d80230836115429c800315b6026c01185a115da3f345418a91155600fc05d80d91bb9106e20d8ffd1535106e2d08fcd1ffa2a42011c53909e213ac2248e23084a008c3d4879f20090ebe57c800315b616841d78037006214e427884eb14de10543cf877906ce29f42248fcd15210ebe57c853909e213ac1d740038a7213c427583c700060ebe8b8836880070f1c27884ed09d6000c20d83ae956345bc1b443b189e213b4049859b07611e9636e85088f1f13c4275841522f61e921d6c4f109d60f2c1d6841b882a1e7c3c740918122106c7f44aad8dc2454220dc5351562409420d8aac954f080c569441b80822a5c1178aa709e213ac20a841b0796036437f8adaa04b154c57a4e5d87ca29d2558ca9714ea154c72e8ab109e213ac1f28415204a1e927f4c0910a9e2bc272ec4f109d60ed407391829bbb13c4275822f08362a9e8c081f681232b1c048841707b62bb253ecf5306ce113c54d4417a2e62a5a048ca9715f2024420b83c70a6a00dc71185230a423ff422a8a751cba2a0a20bc5351fd1024629a80371c46148c1ef8369082e1ddc3c080e71bba1ce40488aa7205a2aac8c88a7c812313c4276809095072a047e68a829cbb110c2278aed15d2397456d519188ba3972711c44906d6384c212c4ed09de175421247ab81f22aca341c0390fe20ffc04d849b1c460722269c4ed09de175422384d30f561092269c4ed09d61a0c22384d2a31f026c010518d813200828c5c3dd15e9462627884eb200b401420d4095812a026c6ef496789e213bc4b1838312cd0eb627884ed0b2a0eb2101c4f109de080a048c091075d461e08a8020a30b13c427587a90f3e105220bc4f109d63d4c8b78416a307106c8c0c7a10e6545ce27884eb22e545fe2ec829aa2fb1b7c1a6517b8e723f5a8bcc6290d9537be0e980651bdd40a60529028a2ef078c2855175837a1022677c64919dd3d9e31784888bcf05f41918f671f71178e2f385e30d9545ce7a99171a2de10523a4c7490525216e0e581cd10b545be3d0877aa2db17742ed86ca895f0cdc25746258c4a188c2994eb185c23ac28a1c5bd228545a62c78309049d3cb63198f2d162e0bc45fc42ff85fe) (q (ReplayFast.packedGroup 6 0x1b2a0f4c0910836126c0f4800309da13ac1d88a3a8123106c1c1841b000602442ef8482812313b424d84eb0122213c20d81e914760e3c5498409038a0dcc00184831ece117c1be882114150e3e452800286e7126c27584ed0122213c20d8003071e0dcc3c784030bbe2a4a1c7c4ed09d601b450543738706106a048c41b01220e0c3c140918836126c0f4800309d213ac04881c308020ffc8b6848b0d7e18bc2528429114627f2048c41b06e61b04048437388360e3c1b0849b03d2000c27484eb06e60e0c2048bc50852127c4fe883b0c8d0dce2ef84a503820dcc8b64647884a14cc1db84a68837106c24dc5090936191c26a87908c8f126c0f486b2893737a40dd81bd1d950ec622d8646869f125432341e9906a14240f48835225a13b427784d7149907a689684ef1272000c221834f0c6a07a430e85db0bba13a436588350936000c221834f0c6a07a430e85df0bba44b42778de91c5e06e40dd81e309520ff4495857511de04a41d8449ba25a1e420f4d12d09de24e441a903f106a07a4426834f225a13bc52d80030aa217bc35781b103561aa42778e2f10ba01b424d849911663ef409488150d4e0cd415a832b135522ce27788ee83d30d3c41a912d09da13bc5288de909da13bc0f481e313b23ef4475484d800615442aa8835069e44b4277850d1ede20840f1884d10bb270c5048fbd11ad2136277891c906b13ac277912d14a51a9e0018a8907ca0f745368fc914fd198e0c5867d06550d3e35384ef225a13ac49b866311da2954001860d0616295c41a8337069e276a41ad12d0d4e295427584ef126e000c3068a57099e110c2738ab88cc744b43538a55000613bc275893709de13ac42684ed149617bc35781b103561aa4308860d0c02295c5498815066a26e433190388d4f44b400185ef0d5e13b40d881ab0d5213bc81f8e2f0a123acc4788791095640fc89680030bde1abc0d886a909de135c353883511ae22cc466885d066e3d8c7dc4835a25a000c35781b103561aa427789390bde205419b8335106a26ac308860120722a4c331c25f0c4a198a478ca4f11e2277c49d84d714ba256e19b881492570e6c7df83a091c70f7c53c48a58aaa15341cd48a386c2000c41d888c913b000c57683db07c62b1c53a85551d4d21a635f847f0909122e0e284e90d960e0c245849d080520ee1be85551043208456583dd15f920562678f63102920861ed83e11599206e2a6861c871f172c1c784088c8f0e0c241437d86c21544541409187061022036c0030aa21554011c8a515c60f1c566400395f20244011837d0006206c6f481bd00da191c4348ece8c8f01b41be881b1bd206f40dd80230a1213547598003012213a4410864710762272410c821113b0ee444e86c5152610cc243489d884a1b2c6ef862b076e14ca323c06d06fa206c011850909aa135c25580031c5e24c44ea8a4903621aa419b80ad1e76446c8a6406d86fa008c40d850909aa13c4511837d103637a40f181bb0046142426b80031c5e024457c84f109d2238c313806d0cb23ea416f87af092e1b2c8a483930c8e13c446a89f7137e433448c464795f20244011837d1036142444e8de903c6191a44ec495113a3abc451481b80460df400186b9112a206c2788a2306fa206c36e86e115f213c4471ca350bea28ca452c3cb07ba2afa44ac4d5033206ec285481b800619e635d86b922950ee6294838f1119000e1be84ef0772000c3708a58800713c42778a2706fa008c28484d509de28e41be8de903c606f4011850909ae3acc717800301222be4277881b112a22742038ddf0b8e170489588a50c8f191c33c8abe914b06c40d584ef1386247446b83371e2e3cdc40a4895914a2bc41c9840490370df4011850909ae1a9e2778a5a87730df4011809115f213c427786a7103617d41dc85091bd2135c0de8a2910d2377a1dccaf910360df427786dd077121a6452889c903713c42778a270d4e0df401180910d66135487085090a163db40dc81bd076e1f9c76d84088d6713bc51c46a786fa008c57c84ef0d76142426b84d514720ee62fa8a5a86fb2254434889515f2008c1be83b9113a206a1dcc37d112a008c04884ef09d6238c495835f07060e1c1c28a37084a11b42398485095613640918a57126e1a9c1dc813b1f111a9e27784eb03561acc6ef89b90d8a2a4c35389429257238c44a84eb09de120c52948e386fa2254011809109d213bc275836312560e744718a37086210bc549840308120ee424f8495037a35c423b492b912a21a627784eb0706294a1bec8950046024427784eb06ba24ac1be886907060e1c51b8431085e0dc40108a930772033c6ef486986ba13bc27588e3146e10c4217837108b22a4c3c18409077221a21bec92b00062be427884ef12b62bc41c98a6915d20df4569495b87322bc2495caf90122008c44a88a500062bc41c9881b8806101436281c51036106a471c433111922962218ea500862a44576849511472a142268ae8913f0614010489d958e11242278ae9092a2bb244cc30b02ed225627884eb14612236549840308120edc0e28f670a6522167d884868ff3462c563448583860ffc2544483890a120c0e286c508111ebe5de862721951e8679b83448047008c3c8c4ef09da2932244c6dd22c1008e57c80030f22008c2788383082b13b4515402389e2) (ReplayFast.packedGroup 6 0x18ec6bd8ac7158a35a431e8637047201541af853d13e2341415a8d3914ce2f4c1a081fb111e1d2439787350e6615742ac82710e7e1d6c3a58c85162e0a5c04282a101d6039c07082e900422e540ab84850132358465490030fb127c629e863b1af608e414c81f713e21cbc3988d73020a1e4c3638517053604245e98e031c9527d6138829293e304340fb872f020a45fa4f6c22b13d7152479949df8456454a4edcb171c4e380c74649d98d36435a4e8c3df22a5273e29685230c0a17024dcc239045631624d5c2ed1f591bae0a086eb08f925ee064828892df00942c88d2e92cf18cc840470787060eba0f7c25b175d00263c587370e0e1cbc3aa802f01ce02bc2fc80090a2a07ba4adcdf51d1924e61e18939205524ee2d48499078524e68148e27077d24de0f1814705f63f0a17fc62905fd24b614f8e88861b0c347d6486789a22c9c0cf85b10e36219c133419f82fa0cd40cf41a3897a068a2cbc543042e09cc2cb492991c20b0248ec4f71e4d23c629185c0854f2d1415348ed815209ba475c17d063d238e23b8d7f08e506160c284310945238623281a98aaa3a9207ac03b230d03c607881a901e9235e479904511c9114e62b845318b923560e0832a919b1b4c0bf84bd1e7522ce31682a305b90c3e371830f0699229637183050699228e33b90b6913f104c6e2489d8c1a146a17cc2f9112b18a4330488d99ba2dfc1ef8cf2910b07547a34869821a45fa42fc53d03ed217642e8df7188521761e683df1869213e2d083c28c870754321484d8b0a162c299483b8d7e0caa41ac83517022e141e38b82906b388468a83cd1a2520864e48ccd12d902c61ef80b0890312040e447f98a961e1c2e0439f8a7615146db40b1873e02c23f1cab108391e4617190588f1f23d417089e68f1b1e345928d8b07b22e923c6cda3175a0f346cb47878a4e14842c847839a86352c1fa8d468a5f14bc29285c08dcb2f9458b8bf88d67052c83286af8c520b62354c2a105a91a9e0458176816700b40c880b28bf3150c3c6878a89df15742bd44ed97d235e42258dac89d707540ec885e89d30bc476e44d3a2861a720c9c19316ca06545b9449f9236280426489fc8917151c3f185f8890700946998d2b0892113468b8eaf1791106e085844d0baa109a20ac5531f8d0ec602080ba871f13240e88db8836312dc7af41ab83760d4a048c60f0bfe14ca036c5cd0d95008e0e88b968007122c001802300da024426b85550a1614240dc86e109d6177c22f861c81230ec400180230aaa122c03684d51d4a003c04881ab1bd2127c35c86b70a5a177c1e088848357008c0018555091601b426a8ea5001e3f2426b835d1c5e02442f786af09e213a40d881ab0d5206e40dd81e30a0e39941c7841b09a50e3e212902f0952177c7f885330c4e16743654023804601b627880910829008e2458e2f0122000c2f786af09e206c40d586a909ae008c2a884ed071e06e40f1806d09d620841d884290d4d01b62458091000617bc35784f1036206ac35484d500da1a9a1c7c4ed0006008c2a6848b09ae38bc04885ef0d5e13c40d881ab0d52142c5de84ab09aa01b44df89f713ea0e3c353406d80061544290809100da37f424140238916000c0118529093e06ec73283b1812213c42778a268047122c26b8e2f0122000c35784f1036206ac35484ef004617742ef86b3139e24a437284d507611ace00185db0916225435946e59452287c2f7895b18262382359c0030bb6177c2ee852d0916135c71780910bde1abc27881b103561aa43d784871c8607042548dfd1ff2120c269c6a71231008e27786a9035606c427886af0006024424584d306c6127c0dc84d7084a14cc01184d50852100441089ec89af1b7426b8508804713bc35481ab036213c435780030122122c269849f03c638bc2f784e90c3a1b84284849509da1a9c011859d0d96189c50f89cf1452256c47046a7937e27dc46a895b13d513b604884f11259134e24f81e3037238bc2f784d309d6135430e87af143e273c51488e112b624a2275c4a50d6e1422269c4d71bd5127e6f4850b177a1a5c26a861c89370e8c01c896e8907120c4718acc8313062444f448b89d613c40488a30890b00e48c7448387ca0f74538441b9cba2bd2200c42506fa129a0dacf690d110246048867903690ee61db8372836b13bc2758a5309de0ee40da8a06871f0cdc1c7839b07460b8c0458966836b100404886dd0d6e000c0da84d51eda142c1db81b921ae129422f8820836b024436e86e1036a000c30e855500063fe43fc44018f220ee633c809083d3079c28541b5836a07a43c8438f8d123c2c50e41b58006177c04886bb0d6e0dcc0da838f113a0ee404886b70006177c0da84a503821ae427784eb090e28121dcc0910d6e000c2ef81b5076312940dc850a871f181c00141b58006181c04880030d2e06d427343479e160d1a1b9c403090a377a1a7c0ad1e7506d604880030d2e1b8437281e9182614b429185c1000617bc35784ed036206ac0da86a909de1acc4788af511de2774503893914b60cdc1728a1483d3024400185df0d761ae41c1878708110246001841b03d2177c04883830f1d07a620d800306e615542a68f3e812307a4048834f08350dce20d81e9071e13a41b9438f86c60d841af84d286e72a4c1dc888d084a14cc1db8ddf10d2))) (q (q (ReplayFast.packedGroup 6 0x1541af87a30012004400d808d03c2050c09781748f471e8c35c834c8f4701542cb87a3001e26ac04647a38b2e038402a85711c622c5c1af808d0042371c0f08e9b02e9165e1af807f0112079480686b90d761af43d18b17019238f47628acf20ce165a3d1c07f06be00243cfc01b1dfd1dee35c84868ef318a477f475d931622ac14889e68eb706f40ba475391361d4c4bb47579ee616da352c2890d4a1b1472191128ea70a444ea441985222722018cb8d1a9634e46ab84190a7645bc018474f8232165c080474d9bea107c0ea8fbd1dca25dc3b884771eaa1d9c2558f9513051d2683a890286d302341818b9086cf26ac5c842738036004477a4253a25e2242003c0090e520e541b38c3904a60da401a874918b600d4003827286ab022404388be84e70d5400d8bf5176a15747db81150222044c2bd827104e6315460c87e51802176439685930b2a0984622893b06551d265da8c57022a39621b3c729072a094c1b38c3884eb00144c542538ef21e4c2bd855d17e9002600482750a761ca41cb825318961d1e12a8037204d094e00482750a761ca41298c5b1fda326a129c53b0e5243f41ee825317ea2db47db82730b2e3002129c3dd0a76094c018473f8ada189c1c846c7878e365a018c3df00620da21dac6c71e4a0ed239ac7e50fda1d5439c8ddb03f109d613a83951af1165e02a835f0072463213ac275001214dc39483950b2e15742bd87eb0fd21e8c70c8c370e6a3de461a4735872a30dc02a835f090a3f6c5b38e1d01ce2ff420c83f30b6d165e1ca8c8484eb002429b8729072a07dc39887930af6157464240098e520e541cb827522ca165c3e18dd51ada321c6c080091731165e1ca839704ea1ca402a835f0072008404c809b0e6a35b46438d8119561bfc2cb4735a2ca1cfc39a91111b311cfe6d490ef1b1d1cd66ea86ff87ba1bfa18ec31d1b411ca61cb8cee8dff0f2c6b14517a18a3c7428b462b86be0a14713828303de1b1488984371d15177e63589d488731ae416e41fb8872138a0f7c52d03dd02c60fd80b086370a44145887683f70a341458886816321e41488992800b07ec002831b016112461508e02883b2a3c15c431b872e34bc2488d23010e022c43980e7170e25b4691831b0826261a058c00503f60e5c058841d042a021414985df1a460f1c37f8d1e883b0154058800503f60e5c04680390bbd02c6058800503f6018420e862b0e13348c1ee8d308c57284c46e89230daa058c5458c1e883b022403f800503f60e5c02a862b016e098c07b80f91dc61c2420e88208e130d7c76282832066276a20ecb170446107460f462b872e177e6918d2f183e2e1c11789d08ab3032c06283c08a2f0d7c1c483830a6618ac21b84871f4e0084219903b014d14566398273194510de1af8389029a121c21b853289df2b3c05d441d9a5e152401b81f90e621e4c1af857b1a4600942ae83c718e6347c04d85a11b8e0d7c2b8873487a708bc63a40b189f600140fd839700aa348c697853b01622e1c01883df01ce1f8a058c0b10637009469183c707ba347c69885a10fe2135c7e340b1807213ec18d80b1183d0c6e06c808d042a0a4e8a98c1e8163454c7a9822f0ef2349c3cf841c800b07ec00289df01620a4c05881fb000a277c1e9808706350f4e002822b03f600dc2a481f90e661d2c1e980d9011222fc172829687a702c40fd800513be0c6e02a835f1c2e12146a583c71a8d0c661e9875a85d30f6c859429b8bbe0df2149cd4b07be2e3212acda109de3242083ce2f130d02c61a08005045607ec01b854903f21ccc3a5829701b227b422189df072e18d402a835f0162022c04282490ae2041c12a81050042385c137425584aa00847cb81131c2e18b415d83d306fa1d6a12ac4430405041e12482b905860a8416882cf004204142a88ff90b7a1bba082c26f0132099a058c05501620ae4161895f22fa3eb4547808d0aa2038601c826e8163015401d808d1f5a257a002c275047230ac1a082550aba2fd400280b113ea2c5a058c27504aa145c31d8c5d01622ed415a8c1900762a5454b8c4b18560d0411c805506ea0d7c0448e031c963154086829b0ea61d64174810500423e5c08886b90d7e0d3419589dd110e26b4831847d01c20c643df81410e51041613a863b18ba02c45da82b5183209542ae8bf50c6a08e46158341000a0a4c13885171c06392c62a810d05361d5c3bf8e8d027e07ec29d805506be006c3a480cf06d2377c018848516d9001613a82550a2e18ec62e80b1176a0ad460c87470e9a04143bf829b04ea02c45da803b03f614ec02a835f000a041c1b487490041095613a863b18ba02c45da82b5047207ec29d857b0fca041460c8e031c9621a462a42538ef21dec059c7931c323f042bd40b1985607ec13a80b3006a048c29d8c4b0572094c5b680e7032202c2129c05506be00e4150802081670d040fd803504ea18f431b82390a76023c3a483690eee1e043bc873f0eba1c243a78793016615ec28a855916da02646258003152a300412a829706360ba4075815704a51d260fd874918960f7c5b643d3878e0f4c5d2475b9b160f7c5cf4749803601541af8485188a0f1c625431d81ce2eaa13ac39718b107ee1ca83971aee0e540fd8d1684a70c7412982750fc107ee1ca81fb18710eee1dd8dde8e6b407429941fb872a) (ReplayFast.packedGroup 6 0x458b841901923b9c07090c51e3a38f407e848102260aec16680070ae20d7c2df8533154217b2240c2a10241114e0008089162e114c203805500360d7c07a85710536456a229c11f00aa006c1af80f50002022458b80fd1d1a18cc21b8551058110660448b1701c20a0413240e181122c5c02a835f1dee052c07043698c523eaa17bc6db0cc109a65f3822f08a62ed212ac49509c103f62ce85a31d8903ae45d88fa812f355c1178c2a800301541af80fd000201fc24080fd0002032402a80971ee60a241ff9112812f025c00082cb01fa09bc070c0550ae238c400d80c9011203e451f811912720026203895a8003025c000816f00aa00ec046823f0012006c2cb4007a1e6001c48583371379001e19889468003025c02a8001042a038417b800681c3038444880010832038602a8001012e085412a8395072e038424d836881c31ca402a835f01c23a344ad85b704d2121421a8e1a81c31ca404b82cb01fa01541af80d51c4e096481480e1010605c486c40e1842a001e070808c8003095407e8097000208fc43980eb01ce25b4209840f000e261c4b983e11c5e173c06a84071c4e257c773902904a2254c26b898d120645742f3400790e6104c207898712e638bc2e780d5080e389c4af8ee72052254c26b898d12061b4c787400184aa03f41cb83950bfa002400d800118b2001c3bc8201816630f41e38c4681670f741e58c3480033dcc138857b1baa00045ea8d81006607e4399874b1c320a542da80e70b26165485840019baa1bfc05981f9000200cc5dc855d1bb20802059c73301661cc22bdc01b0ef215ec36390fd079632045e7855d0066223a363c6c70dff322439a8bd68af715ec37f8d808ef33dcc87687788af743f46da425581fa09c404b879f042a08fc00482550af51d5662587399b421d1c6418bd10e6b15740198fe284ab0e541cb82548af703f41388397072a17f439c8dd5190635b42ae87350af51ce61cb83950bfa001c62742558bfa09546288e171f89095612a87e50fda1d5439c81f9000200dc64182011ad91e7e3cf826e8f470a44448479f812e015401c836985e2023217ac9730822261a07ec09701fa0024008872900aa0bd4045808706d11dee147890689ef053427b81190ef637a217ac09701fa002416f837500c20ffc3cf808905ea0bf48959129224a418c375479f812e03f400483ff0e520b7c1ba8061117e25f408382f30dd6262a1ffc967023e37d20f0c8bf05be262c37582a112ce25f2083c1d503ae041c4af40fd847e2c5a04bc1e101fa025c04483ff072e41fc04b474f837a1aec143427387a2347204bc097070603f40f0805506be09cc58b895b1c06047c002875d00fe120689d802084e72fe404bc0fd00aa0d7c13986c52226173c04b8b17001200443cf427380aa0d7c24080090022006c3a787a31dfe09cc0a5856d0556046c1c88f730f5620123d1c74f09020e5c124872903c22e447b987798b6e0a123a7c4810012006c008839704921ca40f0805506be1d3c1c8856d1dfd1d3e7b98ddf01962e42240c57101fa0e5c1ca84810e9e26e413a474f8f46307c117896e8d6700143ae4481840a022407e81e107ff0014894415384b6099a07ec3ff072e146c24081ff01fa412c72381530dc245e21ffc0e107fd1826430829111a10ffe2408b17072e412c02a8609011a032428d81ff01fa391c8bc86e107fd18261cb851b090207fc07e904b1c8e45e43708b1700aa0d7c04181471d1237040898175037a0ffa240c35f0012006c35943ff82a612041ff85710c110ffe1cb904b02a60ffc1af80090d6700443bc4609872e412c28d835f162e0a1c2d686088b2f02ec1374481872e391c825815303c201546ef85971c620e4424086270b5e1acc12d8b168d670e54394800905122e440a684871042046407c883e8b2f377c1ca85710e52414c88e4481872e412c6ef81e100aa38c41c8862709020a1c58b8729001209a45c8814d01f2449a240c39700aa412c6ef83910c4e38c40f0839509021ca40048289029a2e44243874f01f220fc410448180aa0e441cb851b12b6380c30890a487ff01541af800f003600246e08b1682a70e5c8258e470a3607841af808b011209240f581ff0ae203f40a9809107fe0eec74684810b2e16bc0518f928b2f02847c94481813a027c2d743ff872e09241af815303c2022c0448085042a0e5402a80210a3607fc07e81eb01761acc0e283ff1d1a189c88343ff81aa0ffc454911d107e44c44484153872e0224042808b03c20e5402a835f0902054c3148cae82a709240a980cf1d19120628d824903fe03f40f5859709020d7c35980208b2f146c12481ff01fa07ac825835f1bbe3a3431386610db6139c0a980210176378441f859682a707ac12487c302a5120604d87be82a70d7c28d82490ae20be4273820303fe03f4723838302a6165c41f83bd0146027c24084a48f87080c28d81ff01fa07ac31486610d761b6c27383bb1d1a054c2cb883f0f7f029413443bb819e0eea304c6010c2214ca2fed16518c230f429b8c3a85f317f4304853282a7054c87441e1872e078437182f88b2f27fc46e8a130df2248a0f0c1e1042a38bc1ca839722fa165c6b48c611896368c6ea8f331c4a110c27345979c5e165c0028d008c77316431d8c5c8f47348c68b8d31183e318487e41e18b2e)) (q (ReplayFast.packedGroup 6 0x44f410a852f1a2e08fc1228c851aee157c29e8fde8a5f44f404482df003a004c37c883722fa14bc2cb46f986ba1b8e1a08d3887d30f3c1f48b9e8d931b447bd46c780be3b12359c6e306991abe14f82d705aa1afc46a46a5a0a2085c85a468d969a19665a983d116c1194e66b9153181d18ae36d90c2809b157c026460997c635ec5f5844b1b5d17f635f869c844f081412340eb81d6089a2f3c35f06c2443a2f1c6190d45165626481d10da239dc79e8eac8a2f145c7cc88368a2f145c413453b8e161f5c1bd4517906e145c41184ab0a76215424e88470b2a38bc42983350cd20734208811d0ea216d63b285b10fa60944705826b0152067a2cacf13106514ee00e8013017620dc28b86df06a206e47178823093a0d741b08363108214ec056883f173a1a4c2548847074e21421a9c1b906a5145e28b88228af70f446c64517906e007400980bb0a2d14ee209840f1089145e28b8f13093a0d741b08e2f0a5e200c135884310722094418883d04a210443b24517893a0d8436f83511c5e06e47ba885310a2211c7d088408a2b02b40cf44f7853e0aea24ec5cf06be0d8406a840a88eb11d4148828b103d11d640e828f1051114e14f86ae87ff199c73b86cf0bea1f04406427584ea25aa1f1c4cf12410f4e709842687131a6434986ca86cf3be4273431b86362644146888286ab178c21f431d86aa21ba13ac8fd20ea25c2134c29f05b9088e14f8e04843f130c01141439ad2369422a8bde823b13240e88dd2820f1b8433040eb87a6087c11140cd962e33ba002c49d08e900060838001072e00142df85bd19260d7c3124005800a1ca44c680050e52041c0668001072e015407588bf010604747b9873f050a0d9c315411d800a041c39480cd01d622fc0418055072e0d7c12c8143004204740978268823b01543528289023a1b248258171039109a60de870281d701540838005019a3dcc39f826907121ca40008395072e01840aa808d007200ec1f182850512418c0de8bbd04ae09440aa82710b6203ac36682750a360b7c4af831d066e23e218ec3450ed21d7c7c54275838a194c16d40eb8cb219842f782df0c2609d44ae8a6501d509d613a831d130d09d6438827510c50f8e36286bb0b3a19642a886010b750e260008397019203f4144906908a50d9e35d908c819b041c1cb80cd05e6412a066c269000a1ca44c6890312be00143948b9100fe041c000839700aa0d7c1b382df0a36154431482db17f20e240668dc707760e421b3cb9118ce41d484f427589923b9419b868d0ed509a6452810683c316742cf86ca820f0014394805500c20dd41af81e106ce021c03f8f1d218a22fc4c5810704d207940808ab31f4e0ffc4be83910dd60b7c1c4426987c600143948367010e22fc083898b072a01841ba895f05ca1bac4be827512ce0ac4159826884eb0014394827487c700143948367010e22fc083898b000201841ba8e3b12be0b94375897d0b7e16f401842e985d243741f18b9487e7030c2e2908e86cf0784002872900020e541cb8367007613da18ec31d07e614f428a80e708262e547db8b6e8a2b0c7429e873889ef262c43984f7172238bc4c3831d07e614f439c80e70826454c5ca44f79ee625cc28a84f7130d1456208831d1ad20fcc29d874689ef3dcc4b985b11c5e257c36b890309ee06f4141825722ba21f44b644f79c5e257c2858de909561aec36e8285131a094412b8337138a254a1b3c0050e5200042d88055011a262c1b389871c5e45dc0f1895f172212ac6f486d70d761b74142898d04a2095c4a98333138a240a1b3c0050e5221cc0f0836712da2e94056890286cf0014394887300aa023420889731ee60d9a1aac957051e25220f0c0050e5200040f08055007202341aa898710e60e541cb826306ce0d7c7b9903105060a143158973004206f40e386c50ad214d42088e9b0ea90d5671781e3172237a4131851683c30014394805500c20dd41af808701f203dc0f0898b117e261c0838ef71c5e257c17284f70dd625f20f0c0050e52262c002872906aa1b5427d8001000a15ec13180a90e52075c0f08e3b1296240c4b6898d098a219c64b89532072138a0f0c1d7000200142bd8263010e1ca402a806106ea0d7c4a5895f1dee0b940f085148af7098c7f045178d760a12270c51f2001114e7b9805506be01fc7f080c904b20a2401086c5086e444a1c4c35f0ada0b6c8818efe819b0b5c16d82ad218900c61c48633214d0016002805506be00c404182f1019a0b447cb43f3a082312a018c0311cce2c5c2b8800106be0fcc13f91670aa2273c07044198c0a3fe21f9c03100aa023401c8264853722b414889e884d326344af874d1205095612b8264819b00c417889ab1d121aca002c0550ae22c5c0188001072e0d7c00780cd011a304c17880e1000a154428d89ab0eb903865d085330b460a1a053c609117d00c602a857100020e541cb835f010e01fc0448b17019203f40708e3d1e3a431408081e7006200846e082590d8a173c053895b1d1a0a6c1f9813d0832095422989b904d2126e49889d5148241d45244453930e25dc45f86f9120510662df851687e7066481d403181122c5c07090c51e3a15c4000845312b6101c018837d0c5a178486a82d88063114c4ad83f301c203641ca839708322e346a58d3907be00c220cc08908a6) (ReplayFast.packedGroup 6 0x13ce047868289bb023c87444b5811e45b2256c08f0de51116047917882cb023c0b2443b811e2b821f6c08f0bc904660478118878b023c7294379811e38b21bbc08f10090d6e0478df086b3023c6f041f9811e1b2a0e4c08f039107d616f8ab51c6a2c220f6c6cf2129071e0be8669036906fe0e783310f4239f20c7c6250cb9039649f84ac811f2a6404783ed15de13cc27a8fcf09bd02be02982431dad023e54c83ed15de2b2404780af07322bcc222904d096a2a1a057cac9011e0e645798445072a02bc1f684f509f20ddc57d8ad515d62bdc57383570baa10ec56e904720aa0ef45528a770b2618e43f78f9e815f2154564408f838e06fc08188af15922b9c5358a99005213d427c835b03da29dc072818f15ba40f41df8af7011e02bc3828ea8831f03941ad83ed15de13e40c7888b15f60fd42a3836d0bf507b64578ac915ce29ac54c802903da0fb4577905509ba3f24449837715ba119c57d8aeb06b22a1c2a385d5021607d457b83c506f217ec56a821b072607e457985190e5d0de64578ac920aa2b7454c8a6b15ce0d6c27c83f5111603a455741f58a8e0d6401481ed03e90d6e01481ed07da2bbc449818f06ee2bec575854706b6175445d8a7720aa137456e846707962a1c57b810b03eb098c552859b01261f2439781f50e5a1ba41bc85fa917713d427c83e5079a2bdc81d8adc915f2b9c5358a9906ca15241ce83750bf6086c1b6915301ca29dc27a84f9078e290a447c39d0aca1642441c5230b2121f673482dc90ab0fb40c78aee8f3f00a4118848a8d8715941c846bd8052122a25ac033111e2aba24cc7d70e1621521f6c49909560fb436186bd22290fb61f684f309ea3912256c4ad124e12c448f44ad89661324508449987da13d424c84ad098627ea256c91f095a246a1f6c3ed096a2b721f6d03d07d912d61e48ae687db13d427c8e1b15ee0fb453b449989e613d424c892f124212d449e449989e613d4546879f13f9001624c800486a723144578333116106ae176835321c60b6435b81aa90ef003c00a80a1011a05c480d487180723d32437c139113121a630886010a65218e2f782be90ab076c0794515839a134428a404d82820132429c5890b0614ca33ec18b0cfa42f2428c6290c5521360698020908f0bc475e47ff9086097c80f8532865f0cbc0e4827f1d411cae395837e884f042c21345818ce21a7222ec45d1c9d0e0626a850d03760662026c381009915fe2b3854d0ca237c48b685ab0a6514462c085110afd1ece2b48cfe8c8b191422b87b30ffd211604591688027004c85440e18026038217cc01305f1210e00991429083004c7bb483d8026442a0f7c01303dd03d600980f49073004c426409180260242200c01308011216009848489a7004c26946478026191a212c013084906260098188906f004c660462580261892419c0131dfd1bbe00986ee9063004c65742ad80260ab2417c013152520b60098ac08c2b004c30a482b80263702414c0131f4d209e0098e1e904b004c7cb4131802604c2411c0131741207e0098ef6903b004c749480d80262eba404c0131c8120160098e329007004c70447f78026371a0a2c01302891fce0098dc880e3004c038402180260082299c0130a651fb60a08f088fc707443f146c983a21b22063c6d3018d0d8625c83608fd70cdc466445385e6114a275c1dd09d51aa60a586a88fd31b6453243bb8b8e0eea001c00315c91f960098e8a8fc71b447a547db83ae2e6a3eccbf3075d1f0e172904e8f7f18b486347ab8daa39e23d1c2e51e0114c631685308f3f13345b4415b8396056a02cce2700b11e260658dde8eb30194076475582fa3ee23a6c6dd1e3d1d1e7618e1504f907d601481f4844b08945fa4741896e2022063c333180501ee63f8c3304362d22037c01303be031c037807b1dee3d0a063c01301fe3a5c0638ef68e7f072c7668f1a86a71afc35c835306550a9e00982a68e731d5c7f047358b9e43b2394c0130c161afc88f8a6083a7074c76880ec8e07026c77746ff88ca3a42295c6ff0a5633941e38cd88dff338467683cf19a91be605d8eef00723eba0c9c19316f51b8e0588b908d4f27243d1896c82b3056459646898a9617022f3c58f06121766044824e8b2f1b6479142eb85d61d64398455f8d821a7a297c62905b514967a4906c8a2f1afc34f449d8dae0b945ac447580be25ea225ce9d0a010fa629c87890fb50f5e14f82b886c70cd473d401f8bb2007a189c3130d4d0d861d387f6833b073c0bf819c86bf199c369868886bb18a47d443519efe3c6a18bc5490fe507ce31482d6805b00b4095401f821a0c5c0f987410fb1007618c90191ac20f345ca401997520fa46b083d71729004e00c83512026404422187370efe3d4c1ae8361063244f400f801d002602ec043813c86bb0d8c1af83c706ba366a1afc36106c6364c2258bda86a30d7c6208361188a312c1fa8019078e0d442f3883886a30d7c6208361188a312c1fa8019078e20e41af8361093a100c20286bb037a303c1a8882e86bb112c5ef401986ba335c1ae8c390a5e11d419f85170032321410b882c88eb0d7441b86e306ba149468b8475045e085c6bb8c8505e639a223ac35d06c235841af8d5d08ea12742af4475906e0d741b08d6106be357423a85e70abf20ac1fa8d688a5f0d7461c835f1aba))))) (q (q (q (ReplayFast.packedGroup 6 0xe5401e892b011a12240298fc70b82168c5374a8180fe0e6c58b810094ff435c53ec5a304c923c629688f094f7004472d4a2d88ee11cc26a844084f70b7c516855104ca168c49285a304a2154486b86950d1e18140fc805f107a301441786a719de09ea2b9c92522ce0b0414f82a31c0a14cc2e68572945b29ec2de85bf124a29f402f8389145a00f475280731e3a41b453f8821019220ac144813322cd29fe6b28cc8945b24f467e8cf719ae113c5164a7d8d4e0ecc664916720d633bc5d14a7b84ca168c2e08553127a099453485a321811d0e58b857100b1182622186088e7b307c68b8cbd0cd6454a1d9ce670e7907c60f88743076529e614f83288e7b29ac01d808d10660ac439e45e58b3e17920f7c52103dd205e0e8881694ef00dc59d4a75810a01e40104815839620522cec1cb210d0ffe25b83fe806300c45f244ad8b3a12b2539c407162d29c668b8e0d1a3d29be66f8ca119d6338c0498c6c879b2de467583cd19c529b60008cd716f20f7c67549c1939627342fa89c0946f139c5368bbf125f130451b892e863b138c6cf431b906a0c6c65b8cbb197231940498c9c86370c6c18e4a6d911a2f0c66c8e57182129ae0078bf094d3303c7838cd684e729a41ee827294d334841e38d2894cf02647f58a6580420abe0c182ae94c330246058bed181a024c5fd4a5f89ba02ea01acbb1184e30c401a8e0e89eb027427a4a5d9af235a41f08d748eb71c143ad4a5b807229667e9808c92d7099c137803922451d963b2896a94af02cc39745d3845a2d522cdc9cd0992243214ec7f705b108868448b5e81670a7405985d30442166a14ecb4b16a2088414e43eb87d62df45ba8b7687d7295c66a83eb19e1295e1f283df19b529561158b2c94a72cd41168c1c816702cc1e5822d042e2c72528cc1d13d634521dacd2f170e32f41da8c1e949f2d7467b823b1b611f26254845d0f91293649282da949712a422c87c8928b28dc4a284cb125d291660d8cb3045a2cca157c2af0659046e08d81c88ecb1d944b84a43a0423ca46fc4a3b80e6207a4a6c00f1c0923ee65d8cb507be2dc20cbc197129a0cdc1988954832f24140cb88fa946f13342688a44864f060c40f42a5854a0c9a51acd471ab20f4469c45818d46160426f42af84be0abc19543f58fe6121a0efc1d7119501be0ef808712260fd4037492793be2cbc637821b1821130627d8f87093e13042618926946309942db8018898b1314263891685270a4c68b462f8c5e07e23f1c3350fc528be60b8c4918862ffc00f8c289443288465e4101a18a040416e80c5054200824efc9df1646085c58a46a58d4a458a516ccd71516303a3e7ccc7194a351463c8c291aa21f3c5e54a2b847608bc5894a278002289a174c2e919ed28a65988a27981e404c66b4a21966e08b460f4a1f8956178a50ac37508f928466a78b8b07d634da505cb01176e086c5d84a09826a04bc0104a0587ba0f945c44219846208645904a01898a2802304c43d0c1100160028fd492b31fdc01081c902360b7237fc6ff07350eb60c483ac90bb21744ac8b6694071b446f24981853e428225fc4bf130225aa25fca0311fa12fc47f4a038986439a4c0c981097624020fac1f51615190e172864294031344480495990ba25623d1c1410f4527f64fe8cea84eb09d44ab49fd99c60f2467b496390162ca2114c2f90d39012611480489293147c294861c8cb332542e9cc8f1911166e32c8b4e87eb04bc0b9429d99060f4464640938b36024c1fa829d0ba5175e2eb8c5284f7255c4b5896304f625224fdc58109cd22e61a988b886330c6466b46a181f21a824fcc92505b127d64928e868eb707143ad49f1838a0b2c14449ed807205da4efc22d04422fda2f4cc23086e17a24edc67b0cee214a4e8c43b1ba1273e0398eec8d4303dc1ac80708a8b15142a486a118c527163708eb6937b0f3c6cb465d8d8a1aec32e49918cee19ec41c496f8aca3d9a4b3c133004116be35f85ae928313248a345af8b5e2492072c0e51281257649281f8811f0a7c047494f85e621a432d494b826205ca4a3c6291925111636d8444927f132472a476591fa1d944a7493d80020e6a48ec59f0cee14ca317c91d0c5e14ca492c6310c5a14ca490c4250312129a326c6db0c9a01b417c491f8b5207e248dc413112d242e2d1853281af027406b48f99a92342a46ac8c50d7e0bda1f6c3ed05a2078429948cd85ca415a462c60d11771b6c34e48af8d7e1adc32d4893848239a2445c4b507da0b02157c2af0a650dde31283768abb1a5425a4067847e3b62024c0490aba019a43bc2a5004121c6089802090ab062425248318c4a202602f8376900b02440c7409f8146027c0b247ef9b3634246568d4b003e362a3e4c425094d061e0c3818300411ece2a58fc68f43142c28481bb1f691cbe5d3892519ce0f1c66d414b82960482396c14703911c1609781350fc906ae14f81aa8de7154c07046e983120722365c6dd1e0907b626781ec80b7078c0a4817480af016c02b81c88d073e8c0a584408c73151474c40a1814207221c7c669066a0e3a2fdc2ef10610efe1e083bf0b5212922f2c8090d11164e14090fe8a873e6c589432f8a8607da047c08f065d15fe04788708a33023c2bf44f9811e1eca27ac08f10ed078604781e086ab023c1aa4389811e0e22036c08f00d9) (q (ReplayFast.packedGroup 6 0x1cc049839500720b7c2d980b700a231b467c8411075e1aec02f8eb3043a303a208d13f1c361fdc3744051816e3d4413180510fee25640108ff311661ae43188eb3108610444fe8a6e8b67004c04983950ae600e403980f701f20b2c0e4818909ba00843ec8939022244fc033cf510aa6019c7f791668b5f1b142d740938126004c2d4c57301ee03e403985a586b2207a049c93d012515f608b82b8812715cc0498ee305da024a111c1170581046e67d8cd707ba33aa08bc1170235024e2b98013016e03dc07c8073007201843fb881f039228fc08c81831bea024c13390290e5e35942be4093802615cc07c80f700e6207c08c8df5054200e405b87f7147e098c7ea82c10aa226e4543878904463e8c1c880930dfe14aa2beca19139223743d18a068ae7296c00944519782335c67b8c0f08a2404a2acc61905850ef63708894876b0ed41de44a588e611dc4718495209110463fb8a3f09c50de62d285a906f21e1a0c8c19118950f3636d865a8783104c52043b58b4a247a18cc31914250ece87685b28633224420889f28327261c20988728323454c6b441018226204a07acceb19de414a027c40508063e0c0de81c50b7100be6758cfb07ca2de2009c26f0026064c1ca83990aa624ac01e802f009e01cc4dc83af01ea3b8c080861909120b0c826813310560a2c1be909f098e367a080c0130aa6013207ed05319d5019e29380fd1db1013e01780130aa6013c8be804c809f013c01783b280a310142048415222e213a017c0130aa601440178e3b009b29f42e0402f80260e5402881930aa626e41d7807301ea0b7c01e839900c2019c4bd802f03ce0404759402fa13e0df43248da1189632445d28d87117e322c017804d1f0a15f2033c0f500a2004c0c98553072a26e41d78f1d00e60e64495803d00ce25a418c882b213e0df414584c71b3e41340c84319858a04cc0a5845f22cd014607a80130aa600f4176808d00a601444598a7a81eb004c1ca804f0326154c4dc83af094a0f32033c2c51e3a154c495803d018a032441480670266052c293845f0ae5013e0098193072a0e642a9892b007a29ac046804f04ca168c2e080f5222e213c1e640f5881240bc1e6407f8db61a7a009c26f00fe004c07a917d0d661fe449e407f802603d48be8ee30d661fe441b401384de0ed418c800100e601fc78e83c104ca16dc1d78f830d82004a1e0c3b50632000407a819310ba443c41a822b0782319c82990188783064c18c83b500020f041cd44a58b6e099218cc193076a03d418c85a10ab201fc78e8969111a12942c185890d1226e41bb44a5926a12943068a9c894b168486b84e7146e22bc1019119094a213a446c19301ea1d2447d483794fe0b0c8828e6701d6262a1dac0f5076624ca0c7c6db031d0ece13285a30dc60ecc1da82c2876700ec1d986c5106d20f614f8e4c8cc71de433140f585da03d22d9c5b303f103d617980f487d716f4492883c86fb427c8299057081a266207ac0f50002064c1f5837c907b017c1c443eb873609bc1e0c8830f0e301c344882d0ac60e241d78a30876b154453f86950d1e20f44ae437d81ea1b8c535800117ca064c7c1839b0f0e220c1e0883f180e1a2441685630ace0e244f883b305ba0acc30484770ea5088e58b839a81eb064c1f58a6906fa09940398223056e064c18c839b111a029407a8cd7116a289a1bec2650326301c2a58567076a029418c42238326099418c839b0b6e02941c2822314fe18141be4a69832624cc1f54223a2ce0b047b98222926729ac0c98319205e213c33e8e0514da3e0a39ec25b0e791e3e31488248e931d2445f8a8512bd1d263c8878e8bbf177c4bb421d843a26344c3874912bd198e81486631fc906465ef8ba50322352a145c28b1229064e0c9826e82031ae408048838a52220a0c9c193126629a40008aa10aa62a8a550c19312661acc534800107362a843008aa50d4d2a860c98a6900020e6c2c1854b12661acc32e86a715422a9642980fd104129a60c9893314d2154c1ca8aa3873224d44954aa18a5a0ddc2e04a9b99fa335c2278cf694f71b8c411883794d629ec41b86e2952b34e47838c2a9373017c8a4493385e6064a487c2650b461a22484c90912660ccc487419383263e644dc4a8d952a262a4dcc19304ca168c546917d1372435c16149b983262a341a686b914d600ec73388328cd726e43354a99915a0a344d24a97920626344c387e312a52a564d1828d11550bd617a8872952720bc2044a9190460a22546c2ed03252a261468996950f03f4762805f0b812a16172898a950703444154a8180420a8416e428b92060a2c4834a6192462724509907514350ed678e90c5116609a4702831b904625ea134c29f06561afc134427b9c4e2c5a049ca611e0e33446698c6919aa024c64f419384f6301c2b385650ac60e643c3854b2172064c16d82d7038a431414f8289081229ac13088df07820c6a13dc27b03260e5446f8d2f1a36156c1da473d842214ca13dc19311be1cf20c9c27b0a96301c2b384ad0062158c1cc90b90ff20e240c9807300fe43140808fa3037a0acc158860914d20a2423b85df12c9064e35383b30326248a13dc27b1506079c540803d00e63acc4b486b90dba032486081010a4e019a540ca8304f6079c0398eb30d7225a40648a80950709ec3538a690aa6) (ReplayFast.packedGroup 6 0x15427a806714ca43fa02cc5bf0b7a16ec2b4875700aa085411f8085014a098c02c85d10ca633ac66b83c719c502962b4826500ce17448aa40678d8a019a00cc7570032004c0b481710106297c3ab80190026020c0c885e900aa16f42df80a5063213e483782e9125500663ab85bf0b7a06442f48055042a021400c862f063213e47f9852b125517a611f884e83231d5c000823f0bd21b7400080550b7a16fc0428de90a1206ec0de84f303221a62279c0550b7a16fc27c80a509e6377a1d6cfd5075a37aa301c6950c0517a63ab8001010a08fc2de85bf0bd2098c34986998ad2016409f469384c61d5c0008089011608fc2de85bf00c20b7c142862f00620c6481b9129224a22a47c6912a8c5f1d5c0448085012a02ea2f4c75700020224042823f042a01542de85bf04ca00640c8c6c5027e16ec033c2590bd2019a00cc2650b7a16fc05283190b6e13e400c819089f31a4c34c862f09f2434a052c265070a3dcc40180a51bbe033c42682af1c0926de77482571e2111de2368477088122b68a788ac8b37166c12582ed0dc525a622d8fca886f001c4b44059850a267402c86c5086d26a636e8a91071206f428648e39136103c511404f9fca013a2e8c3fd0ba102967f280a514c911de890847688932d8c2248b5a813b3dcc1328e05081602723abc2ef07460bcc471440b8eae3f9204ec09d081509ee0c9831904f62c1a4cec7e5050526665e58bbb178e2f6400f8bdc89fb08ec1178b148933126427e4971920e0a34481494b83c6252a109c4e1042503ee0f380fa92d330ac8098d3892cf3b246f449599c2e42b2153c2a71c911a0e2948e290d0524f613180fe92730a84421838d103d24ce1ac90ac92371a3c34a86050789166e1778b16898b13142cd4721880a100c0698c7a86330c6448d8720925f210c40185ec925730348a98cd492531f941434897985e404c69e489580f62252390c721112d2136067884c923f0ff481d490993d635a247ecd6b13d631322afc6bb0abd145e35c8516878b0f1442148fb98aa112462e48e3982a0e7242ec8b5145e27ac42e43eb8b7e0faa470c4e11f8e12a2469c43b180d23263fb82dc91730e7c2a3853d1b0522d661490131a6d225661991531a8122367fa847c90fb21f426784cd12e121f648284cb11f9113e43e8007089d21f60038d5490ef249443e444f9ab6113c69c449f925e127a30ac0ad01e101ce2a885bd0c2a01ca301c6030d1e13e4421485d994e340c6af801f1acd215e1858012895b12b4344484f85e2004a194c29f13021afc19448378cf629e2254c42509510f8e26083e3142d0ede1db89248c7f1b547fd86d50c7d20d60828eee90570edc26f473b90061a72289c9251db9028604e80a0865f144c39d832e8bab1b3c7fb43e98baa0fa2409cb0508aa2d8a331c0a50cc51fb652e83db07ba36ca37fc1db03a2215a12ec25d10ee0ca2109cfd304251bce0f58a5e81d303a40fe46e99ab634e42248d52845708ac11b8b108d3f0174419465b807e13ba139c2731a32379c68a435386a622e446983311191015e00b80568c93153c752461d924a084476e46118b4e21a20c9c19312d9175e0de8df287bf3bc440b4159997a05645e0422594420f7c5108237044908c66068b2b046232ea10cc21922ad16e62a78e688b6745f43a4418d87a2365202bc015031a015a2d5cb17074116a62a685908b4f169c2d5835a8b4b00241d0457d918a1afc3154573962e0e72239ca731d19114609d8966844b2cb41188c0e843308641124419905e1e22208c0571dad0f7e52a8b12844b0894589437d905e100a111c349221a298a10ec3df1a7d03f620c80fc829735f45458c5e81f303e448489d7066a26a207ec551104618742de807281f3242419b8331136d03de0f0868881eb175c60b409798921124629409385462672039c6950d1e2572033c5cf2225014637381e08027004c2d4805080a70df44104051802601442b980f901ee28ec02980670caa15f2033c01301ee03e403980510a9a024c01c85911cd2158c4ac4053802600e40338013012600e4029809706b228ec7e98020812f004c0298573044628ea049c0b714d5019e07c8a5880a7070c07b857e80a301442b9801301ee03e403980530002207c03385a50445014e049839500a215cc633805300ce3dc41d780f4812715cc00980f701f201cc2d2857300a2319c039801301ee03e40498a290c1a139c22840938c2611cc08c881e80cf18440494053802600e4029808d01f203dc40f811706b2019c15c40938c2624aa033c2f300a100260048b1680a30144009857301f20d2c1768051802615cc07b80f900e6024c1ca803900a2019c04b40eb822e3df204bc81f016e1fdc1508959116628fc7d186b90d7e1b143ec8eb312f6427c1458821098e0df46cf88e109a6138a033c57300e6019c00980f901ee207c08b83590571019e009857301f203dc0288073103e045c08c835901260e5401c80610596019c5f28a3f0fb2207c04b892903d1025e16f809720a625f44af88bf0fda261a04bc14b03060b0404b8fc90aaa001c2f18ea480a3004c2b980f701260e5401c8051043a02dc41986b90d8a3acc20480eb01f9087602880130ae603e407b8073103e045c05b8093072a00e429887f7053a28fc31889390fb23b64379913e80a3004c2b980f701f2))) (q (q (ReplayFast.packedGroup 6 0x6461cf90d303ee06641b385571899029616d80af07760c6405284431d5e11840c840a58632110c052401d803e007416141658bea1d7207cc1f51cd20862050c88f07450076050801f0576044c1518233003a154c021838d06f9007611980a1003e0df403c80a1046603e400f8165014208cc00f82bb0546044c42183970422003c01f801c81f3007c15d829f054604e423580f907120df207cc4e7089e127c07c8d0c84670284119874882cb1fe40098164872f16fc1c6c823150508ce03c801f05760a7c15180a1027211ac11985bd0b7e210c28985711cd20e6a119c7f909ce113c4bb849f01f230b41198896871316f42df861d1085007665e8779003a1a9a1bec6e319790b4e48e832c83d70df47ab907f1eb61afc36285a30b1a2572050c07907121b9c050412f89c23f1c49040a1803e0b0c15d8113025e07ac01d813b05a61bcc0418265014229d2169c2d3059e03dc124412f91e21384045812f212d0e262df85bd003e0aec83e89250dde0b3c421858704910dce49286ee80f338bc03c403b85862a7401f803b0107243c127407980f2007c161407980f2020c009838900f21fe400f8165857607d414f819711f21d746644079803e020c1c48165010a0dcc15d8a9d00f2007c15d907f053e001c47c9129199101e603c808509c216341cc83971f8e248423687a11c510dce826816501060e24042801f153a110c15d829f086d059600f824f06e6059435c801f0576020c1c488f109c216343448fc70b460a7c55e838d08d6010c22889211b86001c1e18cc91a163554892912905ca0b1a1e1c9fd115a04042688d54871b0aec14f858d0226142c0de882704ca42b42218007199222d469a825286e7059435d86b70d72007c041838911e2138482683a3073a1a243d985a3157a0e3422e839107760dcc22884e4871b37d458c826482cb007c127801f05760e2447884e1025f163441683ed048d020e717801f05860e2427089370ff2007c81f838d010601dc35c81e3027204bc1e1818902ca207427443c389ca142a1c6c177074642ac23543898dba143c36e903f003e12242df85bd124a4394161907d153a080c421803f1c0a17341088f5886fb3d5c1028259048e0b6c04287f685eb0bb400f415d91120574440833110d90b1e432890c853727dc48c84bd13dd05ce17a8173122d0a161988930832336946a58d9f0d0e06420f0c3850b96100a0c8cc4b1b4a2d5435e8d9a823f17ac08f804c82df3f4c0c884e2820321ac3bd8914803f0bcc00f409d8036048421883c2803f0bc400f4093880e2c5c390404d909a20bc6ef403199e61a1c676401f803e00642a9804d05de1e1c6038b932172220c1c987f9124a41ac1c48031012602741b8848908e21a0c21882e902dd02762a98f511d4a0274132800f02de26a41304093809a0bbc3c380190aa62e4c01887f9217224941c483931106007c3718a91101a3e0c12c877913e226a40e1837d06323ae404982a108820dc4080875280a322ac2078a32809b013400c801f05de0a6c02886e300260e8458b828506e200642a985c10b4620dc3718415003e0b041328b07058e0b2452f819703c2141c3e78cc519960f244b6428580260e32028c3710aa617042d184e122920a1414382c5059a0b2c0e181bd103a014409084590a150bd625d84d113c50a6e17a82ef00260134244838d009a007c1778013053616aa1c6cb07032633aa14dc29b00310bd600c82ef009a007c371829b8aa60dc4049d16701260b0441182a1108109166df802082e712e4488405180a2170206bc1e302e5013617780191ea2154c00f80d7009905a614d898c81af41e42a98ea5007a003c7a885bd0126249413291671c0a208c5488389160e102c7b981c31d7226a417a84bf1b3d02ee18c8d9e803f0f1c09c82f305de00641e384610562035c13184171fa602ec371801e81af00641e382ef02660ac400980430aa6099406b8c07172642e41be84e11082198c0e284890489035e2d184610266010c82685530b82157c0b483a1091215c41c683851082198c06b82458dc609121e3c46b00310df66038b931f4509166ef816f863233aa0b4c517125d007e6508cc919c632c400f8cf48203367c6d284471b3502ee00c8043209a154c75280bb0cb6157c8a4406791e23f1c1be831880331d5c00c8245078e301c03387f90d1e1a5421d40678eae0064122801302d20f1c603896f0a9642e45c9808300aa0c0c0b782c10c1204044dd87f900321d5c12283c7180e158c441854b21721e1c009808300ee01541cb806706320eb636e903e80cf3e0c549837d0386033c426838900ce047c1d641018dc61d4c0808840873f22e41cf8c3f0a7230ea1e3c30910ad0ba64268408803300641cd4191831212a20b8c259133902ee40c8450810f080c04340198eae015400c4089840644641fa40198eae02ec044808302e205a400c90d70b46297c13240bb81121d5c045800102de28a2052c909189502263ab82ef0025021e04280ba803300641cd40679c0a19cc76040599c2e121200cc7570032215c184801983221d5c02a80190dba122426b85091bd240fc34d81bb037a004c10a823f010a13cc48f91550176080c51440558112021c009401980321d5c0c88059002605a40b8808321ea1d5c2df85bd0032064402c8013010609942dd85690d82) (ReplayFast.packedGroup 6 0x368a163c4d508520e0428686bf20ed05ce0b982c6859b0734056819a84670b3411943bd826609741d043b7886a13921cac1e71dc10e266ce83d11b110e1e1ea8d6086e30dc4612436d9922312c1b68b5485ff0e2c17f437198ee0db459e435d8aa60062192c77520ad0c4e22c8ea485ff1fcc88442f9876e16ba17bc9fb09bd0b3e47d8c38855f288c2068a40853b13948bb429b8ce61b7434e428b803209ba13dcbef186d09962a28d8484bb0174010407f900601fa119c56b03f108c61f389bc8457138c23b42218e5222ea10ed1591456088210bc28b1042131c84f41f7903e408a0f5c25f04cd0656057857282df2504878412f940a04ba09dc96310162c3c10b8b1a825f08745c7411f803610b41fa40fd8b1e0e8a070c2051ee502ee1df84a2810f003400b823280e71f34458406d885622b42fa9128806708c41158a52803b0074019807301c2007401980730aa216f43478695010e01b408f80ba80db0be4312806c8177004c0198087003a1a5434788d301fa00cc00e8603074101ce019801d010e1a3c2de864d00e603f2043c01d0066021c05d811f8d2a1a3c2de855113ea144c2f083c4810f007401985bd0aa202ec04382f90c4a160c17b4087817600cc00e808701c316f448d860504860922043c033003a16f42a880870d1e1a5446981ea817700cc00c801d0b7a1544043c9250aa2186448d906b1ea22534752406780360abc130404d8c02214a019c04d003a154447884e11ff2242c041806704ca00cc04391688067013400e855111e21384485808300ce099401f82b51ff24524019829c81073d441324067809a00747fc88a50aa217042cf88f109c2242c8a4803304ca0ae41ad806722d20c4c1248085077a0b3a033c01d0aa245242e0859f009a3fe447884e1121609941ad803300ce03840e181bd0eb615fc1d14067914a019c44c8ed905fd019e00981f500261b8c0ac88be809b00743038443006615442708fc7121609ec10a806708c6373c23482b5027604cc42e804d0632142c28481bb0d720b62033c01d0aa2181c270890b04ca17042cf8fc72292020c22f846506e2128427780bb1c5e142c2848e171fa606ec35c804d04ba121c1c880070786019c6aa40bb803a154430384e112160994041846506e2170422f84a10175020e00e85510c0e138448580831c5e17042218837086d020e01982b902de11bc00e85510c0e1384485826504f608547e384431fa60654042811f025e0c640414195803a1544270827b042a3f1c8a48613088600cc1ce824707da1b9c0fb83191d1a3d54041416f803a154430384e1121600cc15c827b0c26116c0ca86e704ca00742a88fc722921384019816f07da0214123427b803a184c3fc85510c0e138448582651f8e452413d845f08ca0dc414d91770a1614240098e171fa606ec35c8487070d0a6e00e85510c0e1384485861322923f1c2e087f904f60dc4232845f09421384485826501773f1c70b80e5009a02ea13dc2650142004c01c8e17009a24a479690d2832b0d2c27181b911c100ce00c801d00663d4453f403385de00ca033c783053500ce00c8371003a0adc2a8860709c2242c232914904ca13bc309845f056610543fc803300260e548bb80670fdd00ce22185a507422c1c019850b0a1206ec21c403384f6166c4cc81950065021e0458086803f280400f8904859f0b3c379416d83b23b1c076416782da00fc0b38a5e831f2d046ab823b199100c60be8324803f131c4c4401d803a063c00f85bd0b7e1b6c1e38388803f0f242c78403003e0d741e4858f0806152c2c188f112163f1c8a4818f08020e641c980670061100e25686b28063063c1b8858f003e0b0c221846108ce00c43718133125100c665d8cc719e62cac6068ce900621e7a200c26500321acc1618443007e385c494804d0dc60c644dd43c9878e146a0c7c18f078f229400f418f878e16f42df818e878f0b0c1e390f90cba0df435982bb02260f2401f8f5104c624a43718a9b1376283c119809510e10f26487851a853b18a4864829d003624a21e3c35d09cd0e7e361839c82bb0d4c032815c872f1074161438d8d722c5c16d43898c4a19842c18804870b0e145494387874201341c842ab88ca3fc2122c2ab04890df62c7851a80b33f4c02c436785e61e3a069c0d31e890d5e177884e869b10943e4430d86ae1caa17ac42514950bae314894e85d3154420042298db608a2121c54b047f161c2994233870e0ba2109c34d0e9e0d2a0fbc34d06961aec7d9419599da06546634191848208fc1d1412da26a221a085c1d70dfd04261028bf8814b14a431690c880f3208c143403b81a2083c3628832806728bc4cc80331f761cdc388812d02160424683401d803a0bb403c803b003a26ac05287f906960d340dd86b9032209942d185c10aa607ae00983a28323084c16d40a5803a0bd48be4079807600744d5801300f20bb478985b122fa1fe40fa8a9680770074180803a8107039447e403b803a0d3435c82c322fa0c3401d813b057617ec1a581bb05b607ac221829f09c21aec35b81bd0372085419f8079014a020c13282430b463f942e085531bbe0642052c44309c20854052858d0aa602540c8d0d3063206641b3908b0aae23f2052c4e10b821c0c2218215014a0eec18c908b03ee2944175819083ef3abc52585571b3d)) (q (ReplayFast.packedGroup 6 0x1bc01a820f0792207c05480c900260b142518d651426248c0a982df02421b1c2db814b11ae0c9451287ab13fe12ac0c28a0c82972cfc1168c2882430bb4353800501920484143826706ba4522090c2ed000a1a9c03780131aca031431a86e70312286c01a820f0792207c05b8f4903ba284c0a985930466199475d8121026627fa090c25b04220b14165888b0242459c39e867f092e37442aa84fd029500d6062863505da1a9c0378005002603640a9847512f61ce47f08f7319de062437386c50d8213cc2a3825913a242e44ef8d6505ba14d42a784e705620dc444a84431416417401a415382a601bc17686a682a70b7c00288bd05da1a9c4ab892302a6284c13a82a70d8e26c46b284f31d061dd450f896482a70bb400980051bfe1a9a081c1530a6503160818f991432319c0d184ab07aa02a40c18a1b018a0014064892300de28640ee84e309ce0ab41298ec51dce094439389b0855b01547a480b70a5214b429186230cea10bc2ff84a90bda37f439a80870559068e0c18055034606244918a1b13920cdc4b68c2d045a2d0a129c5c910a5068e4e28a188313284c49184c91435060e081805f02062864062800512f6159c762825b0b120dda081c6a7114a2862062ca1912da031403780130439031645286a6800b00140628891151225b40818a1b114a428c4d58e2f0602286435c86b711ba284c491815b1de2438c4d84103818a2244544896d206e0012062cf99000b20842258a1904a601bc4e486d708b60b940628a070c42050400289ff12460f542ce80b90bde0bbc54e4005800a094c410861907aa41cc17780b9016e04cc3508439048d0316129882107aa18cc00bc0b9016e17ea002ca1b04a601bc4108681000a005c50981dd018a243426288170fa6382c13780a9033e269c177810309ee15342ec4103815202e405b819f0fee269c0f58372818b005c509844b1432116c17290751245005e1298055104201f40f38103018a273c75986b905de2092008c011076e121a002c1a304a613cc2d888210962284c129806f0346232c410890d03961a0427088f109e616c42258a190d9e0f5405480b90aae005c0c189a71aca12b459389ff095605cc09984310312061442a82e9082a00122abc0b70172079c4148071020512c648687e3134e0f540c1881f04160bbc35741a38d02094c037844b1432068c46e82e514c1068e491825303ce13cc2d8844b14321b3c0378821039e0cdc02a807d020603fc41480a90346060c46e8a0d13623ef459389ff09560512232c4f9202e282222dc253061301bc46e428386120a0a225c8210bce094a1e7c1391cc50cb62a6845b08ca1a6c3d988f105d6006400e841900aa091c4ad839c85d71a6c2a682ea823f047c6c883cf1b4d0c9e2588f250f15019e29982610cee019a175c9d90ff2452422542838c520baa12ac257050e0a0c10386c104aa0c9c19645518c76307a2a3c25704be403a157c2af13fd13d64428aa880e713d483180728a8b159c8644405909a101229ccdf50e8514be03788be8a270a448ae450f839e4022046c05501191436305822089bb0bcc29741658ea605940b444418292137428641fb8d6e07ec414442d877a3a8a1dfc60d08810a9625b842c823f0f741df40118022047a0c1c1830549088e755822281f3085407c450d80de1be2285c21512e1110618484408a0f18a42fd4503835e227a08ec4c90ea216d408e44f985de0f5a11fc58d047d13d60e581cd039e2162279c05512790aa615482ba89df23346e5408380aa03fc041801884c7160c41842438b7e16f400e85d900de26e405c82430aba01fc54e408384c6020c00e861900fd0f2603783c889d727243698a1a89d33dcc2b88f8289bf1f9c32343d987b2290a258c53d07ca378c2fc42d98cce12c450141c5838a0b6225fce8d05ad11760a782d4888f172422342dd91920b7405c9022878f083428943bd81920f1a03fc3bd07d6157c28b807f00aa244c17782631d8a0e8458b88b312720b721dec07f00aa02e405b85bf0b7a244c16183bd149901fe1f5854b08ba1b6c281807e88bb0fac1ea80b7017212fc2de845d0f7e090a22ec0551226117225fc5170a96015400c839312260bbc25f88430ace442454044bf8a5201fc441438581960e1222ec54b172629321b6cc4b08ba0db225ec189087d12e62438390895b19a40e5817d099e1a2a151d01f1249029615180a486a30d44829412f825e2842251cf311ca112867e9826e890b00742be4477906a09ba220c44111a911c6179885088df183436d858088db007413781051dde05da235c0e5063911762a38da4862b115431c404581b2207c0228314889f12a4271444b8b3e0d6a1e6c6290799047633483350239111e3378f02831b06346d94445820a29d2220c6db0b0a162c39d4439841600821a4c4eb069110de35c85fc81db076407644358fe209aa204c215002607d2201c403081110b60bf8e38810302043f242eb8d5e438c33d820d0d6e2644175441d888a19b43378839128d102e0328013165910261c186791e2a1022201c38308031aec4b343d580de3bf41e4c01301fd0f1e037801302050f1683d898683af075c225815e873f0e7c1d1435180de235c170905683bf0d4478b41dd83ba271c0ea88da83bb07740ef43c39ade357c1ea8d6a877f0f9c2bd43819c4a) (ReplayFast.packedGroup 6 0xb9447382df1136076436b899b229a02fc10b89811dba26d40ff825f92620cc40be81710e8e1da435681ee842f226c8a68a4708f2275417288e718260b8c4bb823f1262085c36286bf09f60a7c21e89b50662398428284b3141e0ee451e421793aa291c171897705ca239c16f82b90b1e291c2c6806f113627540ec8575126e3a1c4fa82c71482187c50482bb0bde18fc1dd8a0e84273d3c29941eb998a330c1e88cce83c301541d140b589aa02d20b8c28f180505664ff83c11135054e00e80d381a601547598f4103ce1ae435d83a1074607a42a9841521821e24293805501fe273c02080b707220c4c1fa40d381a61ae437086dd003a054c3fc815900aa0e5407f8913139e207c008839f1fa20a8c839415983d20072069ceb3003902ee746847f12b5014e1ea804f8a9e36f4034805305de013c1cc89130a9e3d046338eb303ce37fc3fc87870b2239a44e782131f45013e1cc805305de013c2a780bb20a60bcc73486a4817701a41cc805305de02dc7a4804f0a9e02ec06985830c9e195c40483b305ea11aa069c8831cd20c6a05dc0690732014c17780d90a9e02ec734836c817701a41cc805305de02dc7a4804f0a9e160c452864f0cae20241d98ceb05ea085c18e405380d202dc1cc89131e9201bc02780410a9e3b8c069858f18ce0da42298367007605c405d8d2311ae014c0ac40bb9d5e118405d81e082e33b8c05b8f4906a205c40cb852f21f63abc23080bb01ca35320f0c0e51a4a308465f8b39045a414a069c069016e0e6448983930a9e034c734910908a20b0a069c069016e0e6402082470bf6082c1088451057d01a6020801d114d019e46e88e5081e2182027c0690a9e0e4c00e806704ce013c12f80d3082e07842c840d38726013c7c180410a9e276c2c18a67082e034a033c58707263e0c020854f003a0414133804f03d6019c20b8404809f3e0c027406987260ebc2b0854f07320e1c2c883af1f0604fc177910f1d4e1f647a484df1d5e01a21c3c6bb0d8a45aa1bbc4171a3d0c9e5c38d31197a348c1f28004864b1a540fc401b80361de218fc51f0a4e0f1a184d0a513f108d611a83268347068c21142e985da45f216ec5d318950b5e70183910ada12fa168c5670a960fb2165c14108410b26348869703f10b1e105845c855b001465e42ab939e03fc48986b90022207a151c2ab0d3623c2144c4f31d890a1e03781928503005434f427583b24052130c20f06cd095e002865284ab2ed422a8c5c84a70f9c1ee8c4c805300a4467411f823e0f0a122c1e30e5908ce6b983d11b2508c689986e28427041413380b9048a0982108c2c905a2091a001c0030fc1081600187de83df000c7b041b7800606da0d1c0030ded06163028617105d060e0c28182833f153425a85328333118c88c418d963201bc77740b5858e1ae435b80b483130f5400e418584620e1c6bc4183831a35d20b8c21500de004c16f8032822f1b0449d8dde80af177c3a9827100ad03ee182917c819b03341d040c998260ca43ff8980813b266c02bc185030605c4037809d0d8e13cc02b818908de23a202bc6c709e611d402f82a7019201bc00981e701f61b743a689331116015c40f81170582185c39e418983121b1c279806f08de11d402f83d50172004c10e82250ace16e42c88dd1203e459c0688089073d062636384f300de004c12d847500be0a9c3c484e920520a8c338821d044a07e46e886cd22ce1a8c09184ab126206fc4da409d82e206140c1806f013a0cfc47382e1093506164bb8183a1d6266a0b8cf9913a9043e0be8320816b06642148b6a80e3093c05a80710b4e161443440719036176c2ee854d151e401c4a480b500e202641238397007e42fc087811100ce427413f81f903923bbc0a9c1e703ca1b9a05ac0b50243160c30840eb8502146205ac54d12921642038c09900de3bbc4f6806f224500d626481d10ea238440cf401b801e006a002c183030a048405a817101d6054c0c48923039613ac01a800501c208144bd85c303461d7c3b0876903de272c1a282df1bda01c20f7c33b03ba27344df89c30cd213c431086b483bb0b9450e41a3816a001401a820512f61b147f08251031203ac491817d063e0a6417782d68313054c0c280eb016a048401a8005040a3f844bd8257134e26cc4d787a300c20bbc84e4153806a054c0024185861202d20c1c0b50bce00d2075c0b5024200d400280eb1ac905c60028035016a081423a40b5806a0bbc05a415385de04220a5c6050c2e14ca075c0c904a901c60648f57040a03ac12c897b00e2427205ac0b5024300d47b58004816b001405a812111ba35944e48035000a41c4102810918e2091c0f78a0700c220e43d18a188037006c0b84121800a020401a40c580de02d600e9132810302d410286c5048e0a243548080806b00d403789ab0d4d00d601a8005018a084c0098005018a381c01a917d1e260484128822503261d92062c14b002600d4062863511be29144b6414b802600d400281530d4e052c7a489b682a700d4002917d1e2626c450d83351245052e7718d64824300d471f86a7000a02760f383bc806b001417686a700de004c6ff82ed000a1a9c064806f0026031401a82c50946359410782cb1426248c16f83c91e9202dc40f81211c4e101c12d88dd0f5627fc228809c8243001406282ed0d4e)))) (q (q (q (ReplayFast.packedGroup 6 0x254c02f867302c607e208cc52f0db2049416f89031d0639b44a987d50fa2420c3dd87c1023225f2092c0f70a5e075474283c90152240c094815e823f02a4769906c823314bc74182a512a619f44c1405998ce261c01682f3004900b629782df0c5218ac4c6868109f6046408f8443004a0d041218953152e240c0be873f071e14fc26486c9005a016208fc9770486254c7418902823303dc73083330486254a07bc01f12d9034e0ea888d201102ee27d819320a6017c1d7870712fa0dd4008896d003e38ec4af8e850faa1eec286847d131502ae36c84fb039e0cfc0378873050e3afc1bd86e30fa60a9c705896d0eaa254a04fc0d90dc6257c4b686d3003e0d3a041c081085501fe31185230a52202424240599cfa38447424053931e0a3c43f404b99d6047c002404180220072001c17d0cd2000a013c1c9023212f2008c011004e010200cc06f0022062403f81508023015401383a100aa0bbc041835d22920a2458b8019082a1e24013801100aa0bbc041835d22920a2458b85c1004e352c58f8f491e9e0bb40cb4027804e006402980270caa012c3fc82ef004d012e34a868f0c0a10ec42140278a96015402583eb00be16f4131809f00b20b0c15d8113004e2e4c0559023149902ae03780d2813f1ae42b1819f0a2d012e2a5818922923f1c3c4805500963d242e0859f094e23c405b80b91dc601bc0a9809f05860aec17e804f153a21c4115805d05fd027e0a9854b0b82167c8a484e106b6301c373824701ee02ec1ce8dcf05a20ae2025c15300960bac0a9854b1f8e0154161904d073a159402a8f49013e113a025c54b1f8e01542c382471e9223c427184e70bca3bcc196834d0585002e0e588170faa1c5476a87d30f2a1f443e088010f7624fc09281270da2131c31087db0be217cc7ce847d2136012c2ad8275084e1ec43d487ad00161e143be851d01560dfc1b583ab081a0fba13ac49306c20ea418640f383c61b2a06fc53b0c29037610182a30a0d01de260894505b5007e2558077003e07a448180df00ee134425d80dd1309037e03b887d11fe13444bc40dd920601dc00f8e2f00ee134443a80ad003e12ac8bb896110ea073424682cb10fa23041b480dd067205f433e895481bb23044b0887506da02f406082e503ba18843d1876d0ee209d482180dd01be1eec07983e908f90ce60a08339039a06dc3b881dd06db069c4c543698cfa065a0bcc01d0d4501de0bc8077130d05e60bc84bb099a135c244897482f301dc48086dd095614220bac2e5004901de2638902809305e40ba807700910b2e4c280b512fd091638e85d7048904de3688503026d0a9615286ab0595069e314861305e63ea2079c7bd0e1a11ec0d981a701e50d2614f84f9202e0b1c01f8187107620921a3c4d120c20cdc79c42358a5e257c4818fbd1319010602a824f07460e8407f8349008202dc11a805d0ae209741a38491072108d607f804100de08d41afc74900490d26489900d1c0e0e321a3c05500de032c3ce83a1074601740208347080e389c04d85ad0a6214cc2aa836f02a10d1e02a83a10bb22c5a193c78710ed0bf61ce804f07410a062248b4c81933e3c7378500808b03244c0403b85fa0112006c00d007500de0068280805300dc01441dd83aa0772192c5bd088d0c7e17d831e84c7162413142ff801a0bfa111c33f0445059e037816685ab0a7c16a41639cea18c431687fe819318c406440e38db239b43ee87730252130c0e884fb02c60d24071815e83ef1b44797415f8faa1f4c38a8e0b02be06b40cd412b824e04aa0a8c2c305462a72098cfc90c1e04c41d1414d80aa032c765814d02a207da18ec44d08f50c6e83e90e51cea18c43ff431787060bd2110c6db04421602189c82318f50bd641783ae85b70f8c24f42d3803a25aa15fcd6515290ab683e8842854700fc051c18904dd008642680210146377a149cf710b8e172c048425f8fda0e02051c0a30391090e3149137053e1abc8718ee90a8a391a11ac629106504c62ff882f06b5004607f80b91e92244c0988eb31e8207a40f386b90392273c11a851f07220044414423592263d240f381c9074607a47578313090220a2112c91305b504c6677824b20a503a6369834706bd034e03f90ac813f01bc02a8b1901fd016634783248093027c09840458b1e0f32013c24307a900960128b3700aa0ab40128b37008a345c1cc8d23004e34c41f283cb06ee2e1a022c045003a34c2022c365004a2cdc2d890af07a2016468f4025804a018411280491a46009468b8c1f00c2089418b87370efe152402287fb13d60f6c5388d2d0b4227647e68482804b32f40128d2f00c20e4c07440499a2e1c24149404583120c9a012c0451a62348c2ba80610746009460f82351fae2e1c3998e191ef20dda022c575004f0074012c5d907aa01546978b37004a348c1d083a3004e34c427980d31e92342c77181f5183e417c829853d008a0b4c7758384804f348c29b805501722cdc01280d9197a244c00283e11a5a3abc1898bc9004e01246398b170a72407439e414f89ba053c35481f681d32cdc60f8d1b1a46012c0744217948e275417182e512ee239c10b89371481085e52389d505c625dc16f889b03b21b5c10b8a39210618cc0848bf9136a266c8a681ff017e097a10bc9d5148e0b8c4bb82df05ca239c0408a4713aa) (ReplayFast.packedGroup 6 0x31618d89b511ce0164041c9310106031206ace95008a26d44ea8019018a0b8c4288a46818f0c7c74a89d500de0bc402282ad136a0efc03180c5850a32ca041c33f00ae0bbc06288e700de020a062c33f00ae0bbc10a83310d02055406281510ed218343af8a4705ca306c02082671a2209441978edf21b628f43a68a40818b239c0ee8471148d02ee0d5906d13aa07042298a47008a239c06282e501761dc402b9008818b41b40e08453148e20f451e81ab13aa239c05d801905ca1c5c37a86d7153e058452080650dba3acc44d40bb853e0bbc16382b90546061a055ca4705ca07540d981ad028228e45fc8109210618cc0ff899b136a0cc450e87690e8a07bc33286ad03f204fc13e409f817e03044cd80e11445023e0be817f136a19f451e408b861e2754045889d149218d410a8931066e343c60d885f0e621e4c288408b9136266c05f833f0856076416f80631262227452483371e2e1da43148283136a19a40be81ee80c724c419f82df148e085c17286d711ce41c40a3889b067e266c215808b1492023c73982d50532018a047ca491e2e1da43a280bf03fe09e41288a491e2e1dc43918329136a14544ff408b817e304c18f81d9008a210c4da833102fa300c3b887690e461d1404581ff04f209f412886ad04da07bc0548f2b0956123a045c08b0499018e0ef89b480b7076433480c703de1da202cc2df05c20b9400c8a4720e23d5c638825b107100de4528056804f19bc3368839115d007e02a82d2803b01544b540199206007400c8337066a01644af4019803a0064439801f1c5e03144c3401f804e22fc00f897702522f3400e8027117e007c4bb895f1f7a262c1018fff05460d9a00ec98d003a006424282f3003900b63398153118900760168027006e263445f801910e6007c4bb895f12061d244c580e3130e1b74094801d0c8625f45e08df502a60adc08a874d21760d5200ec027117e0064439801f12ee00b44af898d12061d244c580e3130e1b8c04f801d093a1d3425b8982806f009c1af802d85d22632013c903003221cc01b802d12a605f40138987078a0f7c4c68e9520be02ea013c02d12a6009c4be80371316188400f89771c5e417c02d82df028e018c4c187b90246398a031c063006e38bc4c5895f0dae00b482f8953003221cc0e6801f12ee03cc4c684cf01b6071a031c0371316007c4bb85f5131a03cc01b898b003e25dc717802d20be078c4a9802712fa18844c187b90246211a02dc037131638bc4af86d7005a417c4a9802712fa188400f8977003221cc0e68345100e1dc44c6876701e61d044c1402d804e25f401b898b0c42007c4bb801910e60734022898d00b6261c2ca8fa513060b7c016405b808a2634013897d006e262c310801f12ee078c717895f100e0cdc16f83ff028e260416a89830d7e15bc0c5808e806f24b44a990cf130e0064439830b07be12144c6402780c6078c0a4801f01560b7c02d8be5182618cc3728df5006e04d438280268157035400c887300c638bc4af80ab131a007c4bb84cf066e41843b887230342036e056896c81ab018c09182f100b502ae03181e3003221cc4b680ad088238bc5c6905f01aa2de2031c063131a02ac4c38e9512be007c4bb84c31d0a1f743b987d31c161f443cc875f0db2006443980451c06254c82f82991d0205f42478171021e23ac37686e3113e036c07386ad04a207c471383f912e5035615386e281573a544af8987003e25dc2618e850fba1dcc00c8873039a0b7c185801d044608c47ee4063930e205c3ee877300c60b7c181906112bd018e4c3801910e60f7c8418952805b3eb400f8977098600644af83370156398200fc02d130e018c4c68903003e006443980c587be01660d58952803f240c00f8063131a00b44c3895f00b21d2483a40599206018c4c6895f066e00b44c384c9003221cc40b8e610dc63bc40628952803f018c4c6801910e600b44c381db12da064c00f81f70fa61f747058773120614544a988a512be016478b898301572b643714063805a018c3058019003a0882031c02d130e018c45f89031d2a257c06a84ab0156011482f40d58c3200640bc40bb913e25b2031c01910e600b40c9896d003e1a0430c80bb01aa018c2218d9f1b4a312c4f5848b1ad211646cd40d58032064c1ab8b54817700940aa85b2805b03dc48184890059027e00c8873054e144a016ce2f00b2260c26a898d1c5e0164016898280b30064439896d12be263419b817f013e3ee438d875f0f820d844b980d50b9e389c77382511f1500b600c896d1c5e257c19b8873005a254c56c86e3199500b605686d3039a219a00cc0191f32257a00cc059005a04644bb861900321a8a02cc903023214bc0ea80d9131a01644c384c9102e41d43e98e0b0176260c33e8953152e0e3c1b1873f0a7e04aa05dc8170fa61fd470587d10f82132419b86d303aa12bc33382d91b76124c093881107b101660f4802d920604644bb833f00de004c0168059072a136c26a874912da25cc4c6898320c206941b0402d895604644bb852f130e00b426c896d130602ec48186d91d0a04644bb8619057a254c0bf811f024641e208fc06f0026047c74f402d80de0cfc481898709563a143ee8773131a41840168748823314bc08c898700b2262c36b806f067e1d24481823502521b744b6801f037e)) (q (ReplayFast.packedGroup 6 0x179c00b802b06a2179c02d85890b0601540a780931cbe0c5c3a182f480b7029480e81bb0779004602e801700aa016c02f85d900fa163407f80b700c600446de804f1f02181c17a401180aa244c00b805f0b0e163402d8011203a17ec20c8e5f05f2138c12f406380aa005c02e805f01fe02dc48985d90b0e163403e821500b60044002901d0bf6106472f82f505f20e4c271806280bf01bc3a4405d804a00442be801700de016c3a4805f0f12021c065879d002217641ea82670b1a207c2d68e5f02960aa200bc3d500ba3acc35c801680bb020c0f380551e920ef458b841100b9020e75986b900aa089203cc0790c521512035c8ed01e1017602a83a080b700ac03784ef11ad010e0568082807b19a40f6403b861600ce0198177007a0e6428d8935035100ce02180ab073221bc324402d803e00b4019822d166100ce4098b4c805b095461c402b80aa2d5402a802d003200cc015802d0032027c6b483d500aa00446758005045a2d5c5d9827b18a20de401b82530fe2314c7e6848d062a31243bb87a7083500ae0168019013e35a401583d5016e0154008803b19d608b40028d6916ae09ec6288379006e150412987f1031a12341588c49012e03d460b810d07a60daa01dc02d00320154019402d813e0f5405b80b900aa004410a8ceb122600ec17781e10b1e16341ce824704ba01740998113044e0dcc16b813f005a1e241ca882a80770bbc6758005013e33ac10a8d6900560154008806f01b20e8c07e90fb0b0e163447a88b700d61bf4380874b0f020a5c14a81cf0dae00ec0bd814306d500ee02a83a30aea0e741ba806f0bde00ec479805b098e0e0c1f988e4813f0f5405c805500de027c05d80bd0bde3f240d4845f03d20bbc87d824f11e615d46fa858f00b6074445b40bd813e02ec1ea805500de0bbc1be90fb11ea013c84540bb87aa01546e7804f21ed027e1b2809f003102be11b8dfa8157373c28d40798c96180407581c500f1027e67582dd1ad2312c6758399045e368204ec2a310e1023e0208444811700dc1d14083881e3cd2029c053135900a60148e00810301a4137407f80de11b2031ccfb19ae33dc1f3865280b723cc47a88ef0c4218fa023c5c71bbd00de051854d0caa00dc037830700d2007c050403b9e820e5475981e903ce0e7448986b912d2273c25c403785de19542a6889300261a9400c402d84be095a004c02d0a96148485d8437001209041378267020a3fac0688036801300ec2a586a3095600b42a785210a6a159c1378267020a007c7f5827105760b0416f8123031a3bbc06c8e3b1bfe0afc004867109b208a404e811b0dd20a0416781fd045a011c4c5816b03ae2542004c18d2052002417e403b8a9610dc0168521058a09bc13381051fd6083c01bd16705462092016c54b226602bc292854b22661484291823f09423b5a013c12f0fe228d2005c03b149200dc5238027003224c4005889b1092016c473802d13aa0bb40d589b5066a05f433480631472380c14c83210ec61bd40ad8e3f1481018e0be833b05ce019436781cd0c42050476a8def0dd61ff40d187130aee15e42f880bd01821d7c102830d0b320c8a02dc9ab0076292449889d5066e009c00c8037148e0b8c02b82f1196500ee01b802700763a544ea8057148e24c4013801905c6016c1d68a4101761bea02dc081075a290201dc0270032002c473802d13aa0bb401d403793fe016c5208027006e24c4005889b0826131c03189d51d7e1bec19b82df090a2922031c93100b62904263800b113602b40138019006e0c1418888e71b9a1b448be8a4880b7433c01380190016239c01690d113a901662638498804f009c4ea8059206e292202cc02713aa02ac498800b113638bc5208f19035626d2013c08300c62114041806305be0cfc498800b1136239c04f862900b20a0c8a6808b136a1614198817d00b6292436d860d00fe009c26940838016226c49881cd0186023c04189fe81872924177803a8177131c4ff40ab9c5e002c0ac40638016018a040c00b1136104c4ff400b80160b7c040806f11ce0b8417280190bce291a005c0ab13aa197c49889ff1482131c03788e703960274012800b1472053451182af0b8a030c27f87d10f3202ec1fd400b815627540058305148d002e03788e7126227fc52084c7015627540e580111092212c36a800b019229242f786df0b0102ae49889ff067e02ac51c80c51482131c01285f705de015a062c05500de239c6338f41148e29243109061066e1f0c3b685750f7628541d040ab926227fc0558a41098e1b6403788e7039602740a68a23055e17140618ac301770dd45f240ab80aa079c0f48eb31e820aaa040cee313a900b649889ff113602b4170889b0522076405580810e161dbc78b83430a1e29241988a47005a26d2040c89b05220764040899b00ca03b40608a231f060dd405582e1080628e40698a4721f212ac5de81bb08a626d4198848f1e6e3ad2055c06505c20a4452086d902da06cc7584083815a0d1a040c0bf0eb100ee01d80831d2a02ac04080568157020c06380d48107031401dc0db067e00ec02b801901aa239c170808280770cfc055842b018e239c01d8a4705ca020a01dc60d0075020e041831b136902ae037805f11ce10740ea8a4705ca24c404189b50176439435c80aa818b031406dd17d13a9) (ReplayFast.packedGroup 6 0xe406680b10036139402887f10f0e293a028c093016614aa01cc0950136173c03b80f08037016c2018097019a02c41d180a111061534516400f8002001402080190dc2006c028805b00c6016481f8509177a00e427281bd00f6003c04b80cd07460e74252847300ad003e007809501360a4c202809300ad01ee3ce813101220eec08b4059806601a400f801b00a2018c1cf405180660104017401b8c4e00043708403076a010401980f08003014400280b500b2000400d862705e6041a033ccef0031006e0288005080602d402c80010c4e1b8403d800f00ce010400c85890b0610941d981f90036100402bc01f0726295a00dc58917ca256c2198312800300644f38be51bea107c00088d105ce24544f4800b0252132c2fa84570f6a00ac48a870f0e32019405681d28003006400d80c3018e01f402b8001099e0b9c0948a2b0c8901ee0338051016a01640408df5086618cc044807b011a001400c821d0032206c1c9802d0015020602880b5010200cc02090f90f5e125439740818c9206a4556407b97ca0142033c05107162f9202cc05100b2019c24a917680cf390c35c903e80b301440a4801f01ae033c747405180a2021c00289e9122a134401580ad039a0144020800b219e279c36785f501c626b402c8ad900ed0166034811a80a3006402880330056102c4684051800a007426a801900561d24468891513d20194268802506ae2d7200ec9e700e6002c3a488d1122a27a42ea89dc802302b402c4003839a000a002c041075a1e94028869109b600444ff892308e212ac36e88dd00f638bc00e8a19139204a430b86050bde001417290090dae402c3b884f50c3e1c8c0d681f9033620bc054826b0ad641aa00ec01d124501463d284db002227fc491847109560a6c1d688dd1c5e00764e48d65093a2862008c01d00a2020400840518dba1a7433784d7205210d2008c6dd003a1a7433687a509b6135c41f805b087e034c008805101ed004681f801080a30b0416182c506ae0bbc0688018803b11c43d284db09ae1b7430280e7010220fc02d801d087e034c71f8273075a37a400881bd01ee01440c28dde80a3014405c806705ca13b46fa8e6b046503de6b48be122be0e22076c10501da428a07ac05b027903ce4e9840f005503c6034872e81db1ae42fd40e7a0521a6c133406980d2010467d406980d22de41f28cea81cb006400dc9150522006a06fc041007d036e26380de81a31a3406d821b040100fe01f80d0819f059c020878c810f13548bb4021a07e1aec04381e31296035c00780cf0041010e0e68042807b0cd401e401585de0d22004c54d0011003600a800c81c70cd40e340c78066031a052c80f035e126204ec1050139020e451821280ef01dc1768082813f01040404083814a020c14680188107006404180331f5a027c02a82e7004902be031826e814b006403b80a5015e004c00b8019118601945a080770356263c19a850a814b0ba405240af935601da03cc3cf133500ee13b8322806700cc452807680670bcc0198079002600940578018806701e4019800100760e8a019c07900660e6a070c2bb013a0b0a03cc0790546010406880a280f301e409082c280f301e4161854d0ca21804411880d05a2099a03cc2bb0a9a01e40f9403980720232010c3590041036e32c83dd0796320206cc27f104d0076020801d0c32236404540d5966227ac66b40d3840209ea008c01112b10206008808081a3004445340538022014a066c0110761032e008847680db00440364069802201a2064c0110461019e008806680e7004403940c780220592062c0110201030e0088168817b00440ae40bb802204b2028c01100a102e600888e2816f004445640b180222282055c0110215029e0088318814b004454c409f80222a3204bc0111ddd020e00880b080fb0044053407b8022216a03bc0110dc501be008842a80c700447e9405f8022449202ec0112251016e0088e1680ab0044430404f802221fa015c011110d009e008887a80370044435401790f2004600882ef0032015410e801700aa3d24489801100b60f540208037009e1e1c1338feb032a09a200bc0412266016c00d801900aa005c10e8011058a0154489803700120c9a00bc011004e006c107801907aa207c003805f006e013c0088041004e016c02a8019000e2d1c00b86e7005600dc64c8133057e017417b83dd1a75006e02a8f4912260044013801907aa0104677826908ea00dc027801b057e001c51a405b85e60042013c05503ca3b84013801900b6015470381e50de2070c5278411124d016e71d83d500b622943c38dfd07aa005c02a80b90de207ec71b405b80aa381c0668018804f38ec02d802700bb005c03b405b802e0392013c4ab07aa015405c81450de1005e7a08e2f03d2015463380ff0152016c003805d0032005c26a8063004e3f24233804f22ce2c32013c04100aa0e8c3c3802680c7248c00289c914361fac50640178022319c02d800700ba006402a80ff015212ac0f380410056036402f8037009e099400b837118fa01ec1ee89c109d6248c00291011361017e02a818e80bb0bbc008405b80aa0a7c75986b71e920caa00bc56708590046771802500aa00442f3805d002e016c0a7805f01260ff458b87b7159e02e4130405f85ea416c1d740178bce005c1a8802a80bb))) (q (q (ReplayFast.packedGroup 6 0x4004800308120ae400c91690542023a004c2f30005001e0168006800b07d412780188007010400482df001a000c151800100361d24010802d004e0b94002824f056a06641068267011e09bc701811102660054014800f0a42005c2548e6a80070024006800105be1d241618021005a009c17284f90086008c008802b02ae18f431b80bf005a0cf4039803d02fa04a40db802f0ec6186401c803b00050036004802500030084004914100020d040064025804200cc00c800105c201f2004c0090049006e12480668013010400d802105de0064009818f01920022003c0d9000d010e1388052800b00142a8403d84e2031201cc271016d00d60028542806741c4003402f84e201ba016c27100bd00a61388fea804f09c402e4023800a2ed2010c005181d005e0028c548023001462c400d800a30aa004c00101ca0024198804e800b0104065800d000a0ae2006c01101be0032008c01f013e022c00282c0801b027c1454005813e0014006801105660ac4016801f0082099401487370efe29dc162813a8023085400f81f50432159c020810504de099c00880eb0b51004604b82c2801b0064177800d000a007c1238209002217842a68041020500461618005003e091c1038020801b006400f824b0322093a002c005003e0acc158800d00ee2cc48b3901302760352006c2ef000b010400280af0139001600280170585001600f8215049e008c15a85e1000a1acc8be881b0016110c4f5800c800b007c108829f00460ad41278177048e159c2f0854d0a66010410a810504ce164c79080111fca07e415f8027000a206c22189eb001a017c1a981ea804f1b9c164818280470b0c00f824704160086020809c802f007c00c821903ea153400e8e68801b2c0c5a6400b9356006446e8023206e01044798055082602ac47b826701460c0445b8099012e02c408e82c3049e0d2c03888c70c36161c0dc8082800f001c00c800d1fce002a006c9a100420032005c00b132500364d0800b002e00344ca4017804e2682005c00b134a00144d0800d8082001c00c83bf001a00d2005c907005e00844d083370016230c369801703b2001c00c80331336133c7de812913460a0c06e898f0cd205f44a188150532218a019c8c3034e05d44d1402f800e0bbc00c400b8d02001c00c82fb005e2684122800700321a04019802f1342241c4d1814705f600e400580788073001c00c80750d0200cc01789a1120e0cdc0a382fb0da6005c0ec833f08ca0f3c4c7899b00da19a40be84cf007206d2019c00700320bec34090cf0c52268455e8465006500e6056899680173c5c3b587f5002e0764005803d133e19f44c74033934a263c00b890700663c62011cfe700310036011800c806b11c44d1400d801a009c4c9400d934600d44619035120e0cc40064035802e00ce2098996804700bc01386d50082241c4c98045131e23b401140318586025c051402f80422692013c021134a001c81b801880470104198817d0046087c25585e31335008600b8907132e104c0568035001b263c020800700320054137400780660854003802701f626944cb88c3042a009c0108065000e434403b89a10da20032013c02f134500860178027042a0082017c031005e00ce10a89ab000d00c610a80770062265c00b89a10daa0036209800d120d00c610a8e2f000d00be00b8065118500864528007800e0014000801700ee26940208cfb132e01a44838f17066e02b426887710e3e0f746614007802e000400c80771342265c209802105be0b8417188c3134624b442880070a09008600b89971342104c00080770b2d007602080cb0586013402082670023169c161400f84e23f92005cf170ee21d9c3918337099e199c074819d089a06c2004c291003100060048471001200cc0058001001e05bc2718cf6801f24544f4800b099200ac0078011001602ec00587e9001200cc24c80bf1325003e00480330016004401584c9001e01843f48019139202ec09b80a502462b6444c80bc802300ac4e480ad1229003e00580090066010401589e9139202ec84987d70e1601aa005c00113c9002648a800900160bc400089e5005604e41eb89ad07be15644f4400d83b6036a005c02b001e0064468806500262d52004c9150032003c00089e513ce4434005801d001200bc00882df13ba1884261802b210a1f5c38581db0082008403b823904ce003473882590bde0382010c0210055004601782df13ba188400584c3005642143e98e0b0faa1eec0ed8237047a39c42fa89e906360042017c00b00360072008c9ad02fa272400882cd03660c72010c6151391007601587911eca2342004c019001e00044f289e7221a130c01590850fa21f043cc875f1cfe052400d82df17f2420c3728e03225a2f946fa89ad04e20a644e98375083e3c640c080c107ee0fec4f483a50d5a0c94018830903e20024335801080370bc4012400f800202ec4f240019392003c00080050032006c0798173005624544f489d313c2279c05681cd0d9e03041b0817f074e1f143e387cb10021c2c3cb879b0e4a010c07783f107f23ee411b823b0d621a14320401b8082006c00e8039004201dc017402183c6101c0a3802106ae012201cc0190056234448a8065015a004c57f401d88060014000800f053a007200dc005000205cc00780410032) (ReplayFast.packedGroup 2 0x28c01f8003000a000400e80090a9a03e400c82470082099c00380208013000c02081050061001e15c80350bc2001a002c07f0007007c02080cb05de000401b801919321a92000c003000201040028fad0011001600180048013004c04280ec80070bb4000c0010006010400482a305e624d407a826e8013)) (q (ReplayFast.packedGroup 1 0xc004917d1c7e153404f804101460d2c1338071037a181c11f8e5f0016011c01a80a708d2012a003c003000200242a6801d013e0282002c01f0082) (ReplayFast.packedGroup 0 0x1f0002001c2c38215000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25923 : (runProg 6 (evenMask 217) (s25923,get4 s25923 0) p25923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h44 h56 h78 h81 h82 h86 h88 h90 h91 h94 h100 h102 h104 h108 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have good : Claims4 f s25923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z940,(R Z5801 u102 102),Z940,Z940⟩,⟨Z2019,(R (R (R Z7197 u44 44) u82 82) u108 108),Z2019,Z2019⟩,(R u90 Z2995 90)⟩,⟨⟨Z181,Z4848,Z181,Z181⟩,⟨Z1168,Z6139,Z1168,Z1168⟩,⟨Z2230,Z7354,Z2230,Z2230⟩,Z3177⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5069 u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1431 90),(R Z6737 u94 94),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2477 u44 44),(R (R Z7573 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3359⟩,⟨⟨(R u15 Z634 15),Z5303,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1789 u36 36),Z6972,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7766,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3641⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4024,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z976,Z5818,Z976,Z976⟩,⟨Z2084,(R Z7234 u82 82),Z2084,Z2084⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z4891 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u91 (R u90 Z1264 90) 91),(R (R Z6276 u44 44) u108 108),(R u91 (R u90 Z1264 90) 91),(R u91 (R u90 Z1264 90) 91)⟩,⟨Z2342,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2342,Z2342⟩,(R Z3227 u94 94)⟩,⟨⟨Z455,(R (R Z5161 u78 78) u102 102),Z455,Z455⟩,⟨Z1470,(R (R Z6774 u44 44) u108 108),Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z7665,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3455⟩,⟨⟨Z696,(R (R Z5503 u56 56) u120 120),Z696,Z696⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z7012,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u113 Z2732 113),(R (R (R Z7824 u44 44) u104 104) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4612 u56 56) u102 102) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,(R (R Z5847 u56 56) u120 120),Z1005,Z1005⟩,⟨Z2135,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2135,Z2135⟩,Z3093⟩,⟨⟨(R u15 Z309 15),Z4936,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z6540,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2360,(R Z7509 u88 88),Z2360,Z2360⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1617,(R (R (R Z6834 u44 44) u94 94) u108 108),Z1617,Z1617⟩,⟨(R u49 Z2547 49),(R Z7696 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3521⟩,⟨⟨(R u79 Z747 79),(R Z5718 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z7090 u44 44) u88 88) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2800 u102 102) u120 120),Z3733⟩⟩,⟨⟨⟨Z141,(R (R Z4748 u56 56) u120 120),Z141,Z141⟩,⟨(R Z1075 u81 81),Z5868,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2171,(R Z7290 u82 82),Z2171,Z2171⟩,(R Z3122 u108 108)⟩,⟨⟨Z363,Z5030,Z363,Z363⟩,⟨Z1411,Z6616,Z1411,Z1411⟩,⟨(R Z2397 u78 78),(R (R Z7539 u88 88) u104 104),(R Z2397 u78 78),(R Z2397 u78 78)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z590 u44 44),Z5267,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6876 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z7743 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3591⟩,⟨⟨(R u79 Z790 79),(R (R Z5744 u56 56) u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1938,(R Z7156 u104 104),Z1938,Z1938⟩,(R u113 Z2947 113),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,(R Z5806 u102 102),Z950,Z950⟩,⟨(R Z2028 u104 104),(R (R Z7206 u82 82) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3002⟩,⟨⟨(R u100 Z186 100),Z4858,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1180 u88 88) u95 95),Z6163,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2240 u108 108),Z7360,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3200⟩,⟨⟨(R u1 Z414 1),(R Z5131 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1435 90),(R (R Z6750 u82 82) u88 88),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z7613 u44 44) u104 104) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3380⟩,⟨⟨(R u79 Z659 79),Z5309,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1799 100),(R Z6982 u94 94),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2687 100),(R Z7797 u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4196,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5827,Z980,Z980⟩,⟨Z2110,(R (R (R Z7241 u82 82) u94 94) u104 104),Z2110,Z2110⟩,(R u127 (R u91 Z3051 91) 127)⟩,⟨⟨Z247,(R (R Z4898 u56 56) u120 120),Z247,Z247⟩,⟨(R u90 Z1271 90),(R Z6372 u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2347,(R (R Z7448 u44 44) u108 108),Z2347,Z2347⟩,(R u63 Z3235 63)⟩,⟨⟨Z472,(R Z5166 u78 78),Z472,Z472⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z6796 u88 88),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2531 113),(R Z7671 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3463⟩,⟨⟨(R u15 Z728 15),Z5656,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1879,(R (R Z7027 u44 44) u108 108),Z1879,Z1879⟩,⟨(R u113 Z2743 113),(R Z7830 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4661 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5851 u56 56) u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2144,(R (R Z7272 u82 82) u104 104),Z2144,Z2144⟩,(R Z3097 u44 44)⟩,⟨⟨(R u79 Z334 79),Z5001,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u91 Z1371 91),(R (R Z6552 u44 44) u108 108),(R u91 Z1371 91),(R u91 Z1371 91)⟩,⟨Z2364,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z2364,Z2364⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z545 79),(R Z5213 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1631,(R Z6838 u94 94),Z1631,Z1631⟩,⟨(R u49 Z2551 49),(R Z7708 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3546⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z5722 u56 56) u102 102) u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1926,(R (R Z7113 u44 44) u108 108),Z1926,Z1926⟩,(R u127 Z2847 127),Z3739⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4762 u78 78),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z6011 u44 44) u108 108),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2181,(R Z7310 u88 88),Z2181,Z2181⟩,(R u63 Z3128 63)⟩,⟨⟨Z372,Z5040,Z372,Z372⟩,⟨(R (R Z1415 u26 26) u27 27),(R (R Z6655 u44 44) u108 108),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨Z2401,(R (R Z7546 u88 88) u104 104),Z2401,Z2401⟩,Z3317⟩,⟨⟨Z599,(R Z5280 u102 102),Z599,Z599⟩,⟨(R Z1735 u36 36),(R Z6909 u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2632 113),(R (R (R Z7749 u44 44) u104 104) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3614⟩,⟨⟨(R u79 Z794 79),(R (R Z5751 u56 56) u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1942,(R (R Z7165 u44 44) u108 108),Z1942,Z1942⟩,(R u113 Z2956 113),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),(R Z5810 u102 102),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2039,(R (R Z7211 u82 82) u88 88),Z2039,Z2039⟩,(R u90 Z3006 90)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4873 u56 56) u102 102) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1199,(R Z6211 u82 82),Z1199,Z1199⟩,⟨Z2318,(R (R (R Z7378 u44 44) u104 104) u108 108),Z2318,Z2318⟩,Z3209⟩,⟨⟨(R u65 Z437 65),(R Z5143 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1439,(R (R Z6757 u82 82) u104 104),Z1439,Z1439⟩,⟨(R u49 Z2509 49),(R Z7641 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3418⟩,⟨⟨Z688,(R Z5455 u102 102),Z688,Z688⟩,⟨Z1817,Z6993,Z1817,Z1817⟩,⟨(R Z2695 u120 120),(R Z7801 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4480 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,(R (R Z5832 u56 56) u120 120),Z984,Z984⟩,⟨Z2116,(R (R Z7246 u82 82) u94 94),Z2116,Z2116⟩,(R u127 (R u91 Z3062 91) 127)⟩,⟨⟨(R Z271 u22 22),(R Z4910 u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u90 Z1317 90),(R Z6395 u88 88),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2351,(R (R (R Z7496 u44 44) u88 88) u108 108),Z2351,Z2351⟩,(R u63 Z3241 63)⟩,⟨⟨Z489,(R (R (R Z5175 u56 56) u78 78) u120 120),Z489,Z489⟩,⟨Z1503,(R Z6803 u88 88),Z1503,Z1503⟩,⟨(R u113 Z2537 113),(R (R Z7680 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3489⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5677 u56 56) u102 102) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1894,(R (R Z7042 u82 82) u94 94),Z1894,Z1894⟩,⟨Z2753,(R (R Z7843 u44 44) u108 108),Z2753,Z2753⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4700 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,Z5856,Z1023,Z1023⟩,⟨Z2154,(R (R Z7276 u82 82) u104 104),Z2154,Z2154⟩,Z3108⟩,⟨⟨(R u79 Z343 79),(R (R Z5009 u56 56) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u91 Z1382 91),Z6571,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2368,(R Z7522 u88 88),Z2368,Z2368⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z556 79),Z5254,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u95 95),(R Z6856 u104 104),(R (R (R Z1656 u88 88) u94 94) u95 95),(R (R (R Z1656 u88 88) u94 94) u95 95)⟩,⟨(R u113 Z2572 113),(R (R Z7717 u94 94) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3553⟩,⟨⟨(R u15 Z762 15),Z5727,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1930,(R Z7130 u104 104),Z1930,Z1930⟩,(R Z2855 u120 120),Z3758⟩⟩,⟨⟨⟨Z173,Z4780,Z173,Z173⟩,⟨Z1129,Z6063,Z1129,Z1129⟩,⟨(R Z2185 u108 108),(R Z7317 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3153 127)⟩,⟨⟨Z376,Z5045,Z376,Z376⟩,⟨(R u91 (R u90 Z1423 90) 91),(R (R Z6679 u44 44) u108 108),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7550 u88 88) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324⟩,⟨⟨Z608,(R Z5284 u102 102),Z608,Z608⟩,⟨(R u100 Z1753 100),(R Z6947 u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2636 113),(R Z7753 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5792 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1948,(R Z7178 u82 82),Z1948,Z1948⟩,Z2966,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,(R (R (R Z5814 u56 56) u102 102) u120 120),Z972,Z972⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R (R Z7222 u44 44) u82 82) u108 108),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u90 Z3010 90)⟩,⟨⟨(R u65 Z226 65),Z4883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1235,Z1235⟩,⟨Z2329,(R (R Z7389 u44 44) u108 108),Z2329,Z2329⟩,Z3217⟩,⟨⟨(R u65 Z447 65),(R (R Z5157 u78 78) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1453,(R Z6768 u94 94),Z1453,Z1453⟩,⟨(R u49 Z2518 49),Z7650,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3439⟩,⟨⟨Z692,(R (R Z5485 u56 56) u120 120),Z692,Z692⟩,⟨(R u100 Z1860 100),Z6998,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2713 49),Z7815,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4592 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R (R Z5840 u56 56) u120 120),Z988,Z988⟩,⟨Z2130,(R (R (R Z7252 u44 44) u82 82) u108 108),Z2130,Z2130⟩,Z3082⟩,⟨⟨(R u86 Z285 86),(R Z4920 u78 78),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z6519 u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2356,(R Z7504 u88 88),Z2356,Z2356⟩,(R u127 Z3249 127)⟩,⟨⟨(R u90 Z501 90),(R (R (R Z5180 u56 56) u78 78) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6825,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R (R (R Z7692 u44 44) u94 94) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3496⟩,⟨⟨(R u79 Z742 79),Z5694,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,Z7058,Z1912,Z1912⟩,(R Z2778 u22 22),Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4740,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),(R (R Z5860 u56 56) u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2167,(R (R (R Z7284 u44 44) u82 82) u108 108),Z2167,Z2167⟩,(R Z3118 u108 108)⟩,⟨⟨Z353,(R Z5024 u102 102),Z353,Z353⟩,⟨(R (R u91 Z1390 91) u95 95),Z6608,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2380,(R Z7527 u88 88),Z2380,Z2380⟩,(R u63 Z3274 63)⟩,⟨⟨Z579,Z5261,Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6867 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),(R (R (R Z7725 u44 44) u94 94) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3582⟩,⟨⟨(R u15 Z766 15),Z5738,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,(R Z7145 u104 104),Z1934,Z1934⟩,(R u49 Z2932 49),Z3762⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4810 u56 56) u120 120),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1150,Z6095,Z1150,Z1150⟩,⟨Z2189,(R (R Z7346 u94 94) u104 104),Z2189,Z2189⟩,(R u127 Z3164 127)⟩,⟨⟨Z390,(R Z5061 u78 78),Z390,Z390⟩,⟨(R u91 Z1427 91),(R (R Z6687 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3328⟩,⟨⟨(R Z616 u108 108),Z5297,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1785,(R (R (R Z6954 u44 44) u88 88) u108 108),Z1785,Z1785⟩,⟨Z2662,(R (R Z7761 u44 44) u108 108),Z2662,Z2662⟩,Z3633⟩,⟨⟨(R Z887 u22 22),(R Z5796 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2001,(R Z7185 u82 82),Z2001,Z2001⟩,(R Z2990 u26 26),Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R Z5802 u102 102),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z2024 u104 104),(R (R Z7203 u82 82) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2997⟩,⟨⟨(R u100 Z182 100),(R Z4850 u102 102),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6147,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2236 u108 108),(R Z7355 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3194⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z5070 u56 56) u78 78) u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1432 90),Z6738,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2478,(R Z7590 u104 104),Z2478,Z2478⟩,Z3372⟩,⟨⟨(R u79 Z656 79),(R (R Z5304 u56 56) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1796 100),Z6974,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2681 100),Z7767,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3642⟩⟩,⟨⟨⟨Z35,(R (R Z4040 u56 56) u120 120),Z35,Z35⟩,⟨Z977,(R (R Z5820 u56 56) u120 120),Z977,Z977⟩,⟨Z2096,(R Z7235 u82 82),Z2096,Z2096⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z238 65),Z4892,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u91 (R u90 Z1265 90) 91),(R (R Z6331 u44 44) u108 108),(R u91 (R u90 Z1265 90) 91),(R u91 (R u90 Z1265 90) 91)⟩,⟨Z2343,(R (R Z7429 u44 44) u108 108),Z2343,Z2343⟩,(R Z3228 u94 94)⟩,⟨⟨Z459,(R (R (R (R Z5162 u56 56) u78 78) u102 102) u120 120),Z459,Z459⟩,⟨Z1471,Z6775,Z1471,Z1471⟩,⟨(R u113 Z2527 113),(R (R (R Z7668 u44 44) u104 104) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3456⟩,⟨⟨Z697,(R (R Z5506 u56 56) u120 120),Z697,Z697⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z7014,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u113 Z2733 113),(R (R (R Z7825 u44 44) u104 104) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4620 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,Z5848,Z1006,Z1006⟩,⟨Z2136,(R (R Z7265 u82 82) u104 104),Z2136,Z2136⟩,(R Z3094 u44 44)⟩,⟨⟨(R u15 Z320 15),(R (R Z4963 u56 56) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z6548,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2361,(R (R Z7512 u88 88) u94 94),Z2361,Z2361⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z539 79),(R Z5188 u78 78),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1627,(R Z6835 u94 94),Z1627,Z1627⟩,⟨(R u49 Z2548 49),(R (R (R Z7700 u44 44) u94 94) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3524⟩,⟨⟨(R u79 Z748 79),(R Z5719 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),(R Z7091 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2806,Z3735⟩⟩,⟨⟨⟨Z152,(R Z4751 u78 78),Z152,Z152⟩,⟨(R u86 Z1112 86),(R (R Z5869 u56 56) u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2172,(R Z7292 u82 82),Z2172,Z2172⟩,(R Z3123 u108 108)⟩,⟨⟨Z365,Z5031,Z365,Z365⟩,⟨Z1412,Z6623,Z1412,Z1412⟩,⟨(R (R Z2398 u78 78) u102 102),(R (R (R Z7541 u44 44) u88 88) u108 108),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z591 u44 44),(R Z5277 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6877 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z7745,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3595⟩,⟨⟨(R u79 Z791 79),Z5746,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1939,(R (R Z7158 u44 44) u108 108),Z1939,Z1939⟩,(R u113 Z2952 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z951 91),(R Z5807 u102 102),(R u91 Z951 91),(R u91 Z951 91)⟩,⟨Z2029,(R (R Z7207 u82 82) u88 88),Z2029,Z2029⟩,Z3003⟩,⟨⟨(R u100 Z187 100),(R Z4868 u102 102),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1187,(R Z6184 u82 82),Z1187,Z1187⟩,⟨Z2241,(R Z7363 u104 104),Z2241,Z2241⟩,Z3201⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5135 u56 56) u78 78) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1436 90),(R Z6752 u82 82),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z7638 u44 44) u94 94) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3395⟩,⟨⟨(R u79 Z660 79),(R (R Z5310 u56 56) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1800 100),(R (R Z6985 u94 94) u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2688,(R (R (R Z7798 u44 44) u104 104) u108 108),Z2688,Z2688⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z981,(R (R Z5829 u56 56) u120 120),Z981,Z981⟩,⟨Z2112,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z2112,Z2112⟩,(R u127 Z3056 127)⟩,⟨⟨Z256,(R (R Z4901 u56 56) u120 120),Z256,Z256⟩,⟨(R u91 Z1273 91),(R Z6379 u88 88),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨Z2348,Z7450,Z2348,Z2348⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z483 u26 26),(R Z5167 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z6799 u88 88) u104 104),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2532 113),(R (R Z7673 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩,⟨⟨(R u15 Z730 15),Z5657,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1881,(R (R Z7028 u44 44) u108 108),Z1881,Z1881⟩,⟨(R u113 Z2744 113),(R Z7832 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4663 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5853,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2145,(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),Z2145,Z2145⟩,Z3099⟩,⟨⟨(R u79 Z335 79),(R Z5003 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u91 Z1375 91),Z6555,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2365,(R (R Z7518 u88 88) u94 94),Z2365,Z2365⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R (R Z5219 u56 56) u120 120),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨(R (R (R Z1653 u88 88) u94 94) u95 95),(R Z6841 u104 104),(R (R (R Z1653 u88 88) u94 94) u95 95),(R (R (R Z1653 u88 88) u94 94) u95 95)⟩,⟨(R u113 Z2568 113),(R (R (R (R Z7713 u44 44) u94 94) u104 104) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3547⟩,⟨⟨(R u15 Z759 15),(R Z5723 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1927,(R (R Z7121 u94 94) u104 104),Z1927,Z1927⟩,(R u127 Z2849 127),Z3741⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z4765 u56 56) u78 78) u120 120),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R Z6012 u44 44) u108 108),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2182,(R (R Z7313 u88 88) u104 104),Z2182,Z2182⟩,(R u63 Z3140 63)⟩,⟨⟨Z373,Z5042,Z373,Z373⟩,⟨(R (R Z1416 u26 26) u27 27),(R (R Z6656 u44 44) u108 108),(R (R Z1416 u26 26) u27 27),(R (R Z1416 u26 26) u27 27)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3318⟩,⟨⟨Z602,(R Z5281 u102 102),Z602,Z602⟩,⟨(R Z1736 u36 36),(R (R Z6910 u82 82) u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),(R Z7750 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3615⟩,⟨⟨(R Z810 u78 78),(R Z5789 u102 102),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1943,(R (R Z7166 u44 44) u108 108),Z1943,Z1943⟩,(R u113 Z2958 113),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u81 81),(R (R (R Z5811 u56 56) u102 102) u120 120),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2045,(R (R Z7212 u82 82) u88 88),Z2045,Z2045⟩,(R u90 Z3007 90)⟩,⟨⟨(R u1 Z213 1),Z4877,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z6212 u82 82),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2319,(R Z7380 u104 104),Z2319,Z2319⟩,Z3211⟩,⟨⟨(R u65 Z440 65),(R Z5144 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1440,(R (R (R Z6759 u44 44) u82 82) u108 108),Z1440,Z1440⟩,⟨(R u49 Z2510 49),Z7644,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3432⟩,⟨⟨Z689,(R (R Z5461 u56 56) u120 120),Z689,Z689⟩,⟨(R u100 Z1847 100),(R Z6994 u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2700,(R (R Z7803 u44 44) u108 108),Z2700,Z2700⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4504 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R (R Z5835 u56 56) u120 120),Z985,Z985⟩,⟨Z2121,(R (R Z7247 u82 82) u94 94),Z2121,Z2121⟩,(R u127 (R u91 Z3063 91) 127)⟩,⟨⟨(R Z272 u22 22),(R Z4915 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1318 90),(R Z6396 u88 88),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2352,(R (R Z7501 u88 88) u94 94),Z2352,Z2352⟩,(R u63 Z3242 63)⟩,⟨⟨(R u90 Z495 90),(R Z5177 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1504,(R Z6818 u94 94),Z1504,Z1504⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7681 u44 44) u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3491⟩,⟨⟨(R u15 Z735 15),(R Z5678 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,(R (R Z7046 u82 82) u104 104),Z1896,Z1896⟩,⟨(R (R Z2775 u22 22) u56 56),(R (R Z7844 u44 44) u108 108),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4712 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),(R (R Z5857 u56 56) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2155,(R (R Z7277 u82 82) u104 104),Z2155,Z2155⟩,Z3110⟩,⟨⟨(R u79 Z344 79),Z5011,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u91 Z1383 91),(R (R Z6583 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2369,(R Z7523 u88 88),Z2369,Z2369⟩,(R u63 Z3268 63)⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R (R Z5255 u56 56) u120 120),(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨(R (R Z1657 u88 88) u95 95),(R (R Z6858 u44 44) u108 108),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u113 Z2573 113),(R (R (R Z7718 u44 44) u94 94) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3555⟩,⟨⟨(R u15 Z763 15),(R (R Z5729 u56 56) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1931,(R (R Z7132 u44 44) u108 108),Z1931,Z1931⟩,Z2912,Z3759⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4781 u56 56) u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1130,Z6071,Z1130,Z1130⟩,⟨(R Z2186 u108 108),(R (R Z7338 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3154 127)⟩,⟨⟨Z377,(R (R Z5051 u56 56) u120 120),Z377,Z377⟩,⟨(R u91 (R u90 Z1424 90) 91),(R (R Z6680 u44 44) u108 108),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7551 u88 88) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3325⟩,⟨⟨(R Z613 u108 108),(R (R Z5289 u56 56) u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1763 u102 102),(R (R Z6948 u88 88) u94 94),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2645,(R (R Z7754 u44 44) u108 108),Z2645,Z2645⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5793 u56 56) u102 102) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R (R Z7181 u82 82) u104 104),Z1977,Z1977⟩,Z2976,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R (R (R Z5815 u56 56) u102 102) u120 120),Z973,Z973⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R Z7227 u82 82) u94 94),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u90 Z3011 90)⟩,⟨⟨(R u65 Z227 65),(R (R Z4886 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1259 u26 26) u27 27),(R Z6219 u82 82),(R (R Z1259 u26 26) u27 27),(R (R Z1259 u26 26) u27 27)⟩,⟨Z2330,(R (R Z7390 u44 44) u108 108),Z2330,Z2330⟩,Z3220⟩,⟨⟨(R u65 Z449 65),(R (R Z5158 u78 78) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1455,Z6769,Z1455,Z1455⟩,⟨(R u49 Z2521 49),(R (R Z7655 u44 44) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3451⟩,⟨⟨Z693,(R (R Z5491 u56 56) u120 120),Z693,Z693⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6999,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u49 Z2719 49),(R (R (R Z7818 u44 44) u104 104) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4596 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,Z5843,Z989,Z989⟩,⟨Z2131,(R Z7254 u82 82),Z2131,Z2131⟩,Z3086⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4926,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z6535,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2357,(R (R Z7505 u88 88) u104 104),Z2357,Z2357⟩,(R u127 Z3250 127)⟩,⟨⟨(R u90 Z505 90),(R Z5181 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6826,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R Z7693 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3498⟩,⟨⟨(R u79 Z743 79),(R (R Z5702 u56 56) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,(R Z7075 u104 104),Z1913,Z1913⟩,(R (R Z2779 u22 22) u56 56),Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4742 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1053 86),(R (R Z5861 u56 56) u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2168,(R (R (R Z7285 u44 44) u82 82) u108 108),Z2168,Z2168⟩,Z3119⟩,⟨⟨Z356,(R Z5025 u102 102),Z356,Z356⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z6611 u44 44) u108 108),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2386,(R Z7529 u88 88),Z2386,Z2386⟩,(R u127 Z3291 127)⟩,⟨⟨Z586,Z5262,Z586,Z586⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6869 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3585⟩,⟨⟨(R u15 Z767 15),Z5739,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1935,(R (R Z7147 u44 44) u108 108),Z1935,Z1935⟩,(R u113 Z2940 113),Z3763⟩⟩,⟨⟨⟨Z178,Z4811,Z178,Z178⟩,⟨Z1153,(R Z6103 u82 82),Z1153,Z1153⟩,⟨(R Z2212 u44 44),(R Z7350 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z400 u88 88),(R Z5062 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u91 Z1428 91),(R (R Z6688 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2454,(R (R (R Z7559 u44 44) u88 88) u108 108),Z2454,Z2454⟩,Z3352⟩,⟨⟨(R Z617 u108 108),Z5299,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1786 u36 36),(R Z6955 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7762 u44 44) u108 108),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3635⟩,⟨⟨(R Z888 u26 26),(R Z5797 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2002,(R (R Z7188 u82 82) u88 88),Z2002,Z2002⟩,(R Z2991 u26 26),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z948 91),(R Z5803 u102 102),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z2025 u104 104),(R (R (R Z7204 u82 82) u88 88) u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u90 Z2998 90)⟩,⟨⟨(R u100 Z183 100),Z4853,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z6151 u44 44) u108 108),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2237 u108 108),(R (R Z7357 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3195⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5072 u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1433 90),(R (R Z6743 u44 44) u108 108),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2479 u44 44),(R (R Z7592 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3375⟩,⟨⟨(R u79 Z657 79),Z5306,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1797 100),(R Z6975 u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2682,Z7768,Z2682,Z2682⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4156 u78 78) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,Z5824,Z978,Z978⟩,⟨Z2104,(R (R Z7238 u82 82) u94 94),Z2104,Z2104⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z239 65),Z4893,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1267 90),(R (R Z6332 u44 44) u108 108),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2344,(R (R Z7437 u94 94) u104 104),Z2344,Z2344⟩,(R Z3229 u94 94)⟩,⟨⟨Z460,(R (R Z5163 u78 78) u102 102),Z460,Z460⟩,⟨Z1473,Z6776,Z1473,Z1473⟩,⟨(R u113 Z2528 113),(R Z7669 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3458⟩,⟨⟨(R u15 Z726 15),(R (R Z5507 u56 56) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,(R (R (R Z7017 u44 44) u104 104) u108 108),Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R (R (R Z7826 u44 44) u104 104) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3696⟩⟩,⟨⟨⟨Z88,Z4636,Z88,Z88⟩,⟨Z1016,Z5849,Z1016,Z1016⟩,⟨Z2141,(R (R (R Z7267 u44 44) u82 82) u108 108),Z2141,Z2141⟩,(R Z3095 u44 44)⟩,⟨⟨(R u79 Z328 79),Z4991,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u91 Z1369 91),(R (R Z6549 u44 44) u108 108),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2362,(R (R Z7514 u88 88) u94 94),Z2362,Z2362⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z543 79),(R Z5189 u78 78),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1629,(R Z6836 u94 94),Z1629,Z1629⟩,⟨(R u49 Z2549 49),(R (R Z7705 u94 94) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3536⟩,⟨⟨(R u79 Z751 79),(R Z5720 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R Z7094 u88 88),Z1923,Z1923⟩,(R u63 Z2826 63),Z3737⟩⟩,⟨⟨⟨Z158,(R Z4756 u78 78),Z158,Z158⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z5870 u56 56) u120 120),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2179,(R Z7308 u88 88),Z2179,Z2179⟩,Z3124⟩,⟨⟨Z366,(R (R Z5033 u56 56) u120 120),Z366,Z366⟩,⟨Z1413,(R (R (R Z6635 u44 44) u104 104) u108 108),Z1413,Z1413⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z7542 u88 88),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,(R u127 Z3300 127)⟩,⟨⟨Z593,(R Z5278 u102 102),Z593,Z593⟩,⟨Z1712,(R Z6887 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2623 113),Z7746,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3596⟩,⟨⟨(R u79 Z792 79),(R (R Z5747 u56 56) u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1940,(R (R Z7163 u44 44) u108 108),Z1940,Z1940⟩,(R u113 Z2953 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z952 91),(R (R (R Z5808 u56 56) u102 102) u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2032,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2032,Z2032⟩,(R u90 Z3004 90)⟩,⟨⟨Z188,(R Z4870 u102 102),Z188,Z188⟩,⟨Z1188,(R Z6196 u82 82),Z1188,Z1188⟩,⟨Z2295,(R Z7370 u104 104),Z2295,Z2295⟩,Z3203⟩,⟨⟨(R u1 Z426 1),(R (R Z5139 u78 78) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1437,(R (R Z6753 u82 82) u94 94),Z1437,Z1437⟩,⟨(R Z2504 u104 104),(R Z7639 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3397⟩,⟨⟨(R Z669 u78 78),(R (R Z5311 u56 56) u120 120),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u100 Z1801 100),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2689 100),(R Z7799 u104 104),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4244 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,Z5830,Z982,Z982⟩,⟨Z2113,(R (R Z7244 u82 82) u94 94),Z2113,Z2113⟩,(R u127 (R u91 Z3057 91) 127)⟩,⟨⟨Z262,(R (R Z4902 u56 56) u120 120),Z262,Z262⟩,⟨(R u91 Z1277 91),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u91 Z1277 91),(R u91 Z1277 91)⟩,⟨Z2349,(R (R (R Z7469 u44 44) u104 104) u108 108),Z2349,Z2349⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5169 u56 56) u78 78) u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R (R Z6801 u44 44) u88 88) u108 108),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),(R (R Z7678 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩,⟨⟨(R u15 Z731 15),(R (R Z5660 u56 56) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1892,(R (R Z7029 u44 44) u108 108),Z1892,Z1892⟩,⟨(R u113 Z2745 113),(R (R Z7835 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4680,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1020 u82 82),(R (R Z5854 u56 56) u120 120),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2146,(R (R Z7274 u82 82) u104 104),Z2146,Z2146⟩,Z3101⟩,⟨⟨(R u79 Z340 79),Z5006,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u91 Z1376 91),Z6563,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2366,(R (R Z7519 u88 88) u94 94),Z2366,Z2366⟩,Z3264⟩,⟨⟨(R u79 Z551 79),Z5247,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u95 95),(R (R Z6843 u44 44) u108 108),(R (R (R Z1654 u88 88) u94 94) u95 95),(R (R (R Z1654 u88 88) u94 94) u95 95)⟩,⟨(R u113 Z2569 113),(R (R Z7714 u94 94) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3550⟩,⟨⟨(R u15 Z760 15),(R Z5724 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1928,(R (R (R Z7123 u44 44) u94 94) u108 108),Z1928,Z1928⟩,(R u127 Z2850 127),Z3745⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4767 u78 78),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z6031,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2183 u108 108),(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3151 127)⟩,⟨⟨Z374,Z5043,Z374,Z374⟩,⟨(R u91 (R u90 Z1421 90) 91),(R (R Z6675 u44 44) u108 108),(R u91 (R u90 Z1421 90) 91),(R u91 (R u90 Z1421 90) 91)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7548 u88 88) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3320⟩,⟨⟨Z603,(R (R (R Z5282 u56 56) u102 102) u120 120),Z603,Z603⟩,⟨Z1737,(R (R (R Z6912 u44 44) u82 82) u108 108),Z1737,Z1737⟩,⟨(R u113 Z2634 113),(R Z7751 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5790 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1944,(R (R Z7174 u82 82) u88 88),Z1944,Z1944⟩,Z2961,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R Z5812 u102 102),Z970,Z970⟩,⟨(R (R Z2051 u36 36) u56 56),(R (R Z7214 u82 82) u88 88),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,Z3008⟩,⟨⟨(R u65 Z221 65),Z4878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R (R Z6213 u44 44) u82 82) u108 108),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2326,(R Z7381 u104 104),Z2326,Z2326⟩,Z3214⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5145 u56 56) u78 78) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,(R Z6760 u82 82),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z7645 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3434⟩,⟨⟨Z690,Z5463,Z690,Z690⟩,⟨(R u100 Z1848 100),(R (R Z6996 u44 44) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2706 49),(R (R Z7808 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4532,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R (R Z5836 u56 56) u120 120),Z986,Z986⟩,⟨Z2122,(R Z7249 u82 82),Z2122,Z2122⟩,Z3071⟩,⟨⟨(R Z273 u22 22),(R Z4917 u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 Z1324 90),(R (R Z6476 u44 44) u108 108),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2353,(R Z7502 u88 88),Z2353,Z2353⟩,(R u63 Z3247 63)⟩,⟨⟨(R u90 Z499 90),(R Z5178 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1510,(R Z6822 u104 104),Z1510,Z1510⟩,⟨Z2541,(R Z7689 u94 94),Z2541,Z2541⟩,Z3493⟩,⟨⟨(R u15 Z737 15),(R (R Z5690 u56 56) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1897,(R (R (R Z7048 u44 44) u82 82) u108 108),Z1897,Z1897⟩,⟨(R (R Z2776 u22 22) u56 56),(R (R Z7846 u44 44) u108 108),(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4728 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),Z5858,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2156,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2156,Z2156⟩,Z3112⟩,⟨⟨(R u79 Z346 79),(R Z5021 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z6584 u44 44) u108 108),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2375,(R (R Z7524 u88 88) u104 104),Z2375,Z2375⟩,(R u63 Z3270 63)⟩,⟨⟨Z565,Z5257,Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3557⟩,⟨⟨(R u15 Z764 15),(R (R Z5735 u56 56) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1932,Z7134,Z1932,Z1932⟩,(R u49 Z2920 49),Z3760⟩⟩,⟨⟨⟨Z175,Z4783,Z175,Z175⟩,⟨Z1132,(R (R Z6083 u44 44) u108 108),Z1132,Z1132⟩,⟨Z2187,Z7340,Z2187,Z2187⟩,(R u127 Z3162 127)⟩,⟨⟨Z379,(R (R Z5054 u56 56) u120 120),Z379,Z379⟩,⟨(R u91 Z1425 91),(R (R Z6683 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3326⟩,⟨⟨(R Z614 u108 108),Z5293,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1765,(R Z6949 u88 88),Z1765,Z1765⟩,⟨Z2647,(R (R Z7759 u44 44) u108 108),Z2647,Z2647⟩,Z3620⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5794 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1978,(R (R (R Z7183 u44 44) u82 82) u108 108),Z1978,Z1978⟩,Z2977,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3984,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z974,(R Z5816 u102 102),Z974,Z974⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z7231 u82 82) u104 104),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,Z3012⟩,⟨⟨(R u65 Z232 65),Z4889,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1260 u26 26),(R Z6220 u82 82),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2338,(R Z7399 u88 88),Z2338,Z2338⟩,(R Z3225 u94 94)⟩,⟨⟨(R u65 Z450 65),(R (R Z5159 u78 78) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1456,Z6771,Z1456,Z1456⟩,⟨(R u49 Z2524 49),(R Z7660 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩,⟨⟨Z694,(R (R Z5496 u56 56) u120 120),Z694,Z694⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z7009 u104 104),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2727 113),(R Z7821 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4608 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R (R Z5844 u56 56) u120 120),Z990,Z990⟩,⟨Z2133,(R Z7255 u82 82),Z2133,Z2133⟩,Z3089⟩,⟨⟨(R u15 Z305 15),(R Z4928 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u90 Z1337 90) u94 94),Z6536,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2358,(R (R (R Z7507 u44 44) u88 88) u108 108),Z2358,Z2358⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z507 u78 78),(R Z5183 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6829 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z7694 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3505⟩,⟨⟨(R u79 Z744 79),(R (R Z5706 u56 56) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1918 u102 102),(R (R Z7084 u88 88) u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u86 Z2788 86),Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4745,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),Z5862,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2169,(R (R (R Z7286 u44 44) u82 82) u108 108),Z2169,Z2169⟩,(R Z3120 u108 108)⟩,⟨⟨Z359,(R (R (R Z5026 u56 56) u102 102) u120 120),Z359,Z359⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z6612 u44 44) u108 108),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2395 u102 102),(R Z7530 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z587 u44 44),Z5264,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6874 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z7736 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3587⟩,⟨⟨(R u15 Z768 15),(R (R Z5740 u56 56) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1936,(R Z7152 u104 104),Z1936,Z1936⟩,(R u113 Z2943 113),Z3764⟩⟩,⟨⟨⟨Z179,Z4838,Z179,Z179⟩,⟨Z1154,(R Z6115 u88 88),Z1154,Z1154⟩,⟨(R Z2214 u44 44),(R Z7351 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z401 u104 104),(R (R Z5064 u78 78) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u91 Z1429 91),Z6695,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2475 u44 44),(R (R (R Z7560 u44 44) u88 88) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3353⟩,⟨⟨(R u15 Z621 15),(R (R Z5300 u56 56) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1787 u36 36),(R Z6957 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2671 u36 36),Z7763,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3637⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5798 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2015,(R Z7192 u82 82),Z2015,Z2015⟩,Z2992,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z949,(R (R (R Z5804 u56 56) u102 102) u120 120),Z949,Z949⟩,⟨(R Z2027 u104 104),(R (R Z7205 u82 82) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u90 Z3001 90)⟩,⟨⟨(R u100 Z185 100),(R (R Z4856 u56 56) u120 120),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z6152 u44 44) u108 108),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2238 u108 108),Z7359,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3196⟩,⟨⟨Z406,(R (R (R Z5099 u56 56) u78 78) u120 120),Z406,Z406⟩,⟨(R u90 Z1434 90),(R Z6748 u82 82),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2496,(R Z7612 u104 104),Z2496,Z2496⟩,Z3378⟩,⟨⟨(R u79 Z658 79),(R (R Z5307 u56 56) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1798 100),(R (R Z6977 u44 44) u108 108),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2683 100),(R (R (R Z7777 u44 44) u104 104) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4180 u56 56) u78 78) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R (R Z5825 u56 56) u120 120),Z979,Z979⟩,⟨Z2108,(R (R Z7240 u82 82) u94 94),Z2108,Z2108⟩,(R u127 Z3050 127)⟩,⟨⟨Z244,(R (R Z4895 u56 56) u120 120),Z244,Z244⟩,⟨(R u90 Z1268 90),(R Z6371 u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2345,(R Z7446 u104 104),Z2345,Z2345⟩,(R u63 Z3233 63)⟩,⟨⟨Z470,(R (R Z5164 u78 78) u102 102),Z470,Z470⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z6794 u88 88),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2530 113),(R Z7670 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨(R u15 Z727 15),(R Z5654 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1873,(R Z7020 u104 104),Z1873,Z1873⟩,⟨(R u113 Z2739 113),(R Z7828 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4640 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5850 u56 56) u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2142,(R Z7270 u82 82),Z2142,Z2142⟩,(R Z3096 u44 44)⟩,⟨⟨(R u79 Z331 79),(R (R Z4999 u56 56) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u91 Z1370 91),(R (R Z6551 u44 44) u108 108),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2363,(R (R (R Z7515 u88 88) u94 94) u104 104),Z2363,Z2363⟩,(R u127 Z3258 127)⟩,⟨⟨(R u91 (R u79 Z544 79) 91),(R (R (R Z5191 u56 56) u78 78) u120 120),(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,⟨Z1630,(R Z6837 u94 94),Z1630,Z1630⟩,⟨(R u49 Z2550 49),(R (R (R Z7707 u44 44) u94 94) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3545⟩,⟨⟨(R u79 Z755 79),(R Z5721 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1925,(R Z7100 u104 104),Z1925,Z1925⟩,(R u127 Z2846 127),Z3738⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4757 u78 78),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z5871,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2180,(R (R Z7309 u88 88) u94 94),Z2180,Z2180⟩,(R u63 Z3127 63)⟩,⟨⟨Z369,(R (R Z5039 u56 56) u120 120),Z369,Z369⟩,⟨Z1414,(R (R (R Z6636 u44 44) u104 104) u108 108),Z1414,Z1414⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z7544 u88 88),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,(R Z3316 u120 120)⟩,⟨⟨Z594,(R Z5279 u102 102),Z594,Z594⟩,⟨(R Z1733 u36 36),(R Z6907 u82 82),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2624 113),(R Z7748 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3613⟩,⟨⟨(R u79 Z793 79),(R (R Z5750 u56 56) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1941,(R (R Z7164 u44 44) u108 108),Z1941,Z1941⟩,(R u113 Z2955 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z960 91),(R Z5809 u102 102),(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z2034,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z2034,Z2034⟩,Z3005⟩,⟨⟨Z194,(R Z4871 u102 102),Z194,Z194⟩,⟨Z1190,(R Z6204 u82 82),Z1190,Z1190⟩,⟨Z2300,Z7375,Z2300,Z2300⟩,Z3208⟩,⟨⟨(R u65 Z434 65),(R Z5141 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1438,(R Z6754 u82 82),Z1438,Z1438⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7640 u94 94),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3399⟩,⟨⟨Z686,(R (R Z5451 u56 56) u120 120),Z686,Z686⟩,⟨Z1808,(R Z6990 u94 94),Z1808,Z1808⟩,⟨(R u100 Z2693 100),(R Z7800 u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4360 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,Z5831,Z983,Z983⟩,⟨Z2115,(R (R Z7245 u82 82) u94 94),Z2115,Z2115⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z270 u22 22),(R Z4909 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1280,(R (R (R Z6384 u44 44) u88 88) u108 108),Z1280,Z1280⟩,⟨Z2350,(R (R Z7479 u44 44) u108 108),Z2350,Z2350⟩,(R u63 Z3239 63)⟩,⟨⟨(R u90 Z488 90),(R Z5174 u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1499 u95 95),(R Z6802 u88 88),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2535 113),(R (R Z7679 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3488⟩,⟨⟨(R u15 Z732 15),(R Z5674 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1893,Z7032,Z1893,Z1893⟩,⟨Z2750,(R (R Z7836 u44 44) u108 108),Z2750,Z2750⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5855,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2153,(R (R Z7275 u82 82) u104 104),Z2153,Z2153⟩,Z3106⟩,⟨⟨(R u79 Z341 79),Z5008,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u91 Z1381 91),Z6568,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2367,(R (R Z7520 u88 88) u94 94),Z2367,Z2367⟩,(R u63 Z3265 63)⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R Z5249 u102 102),(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨(R (R Z1655 u94 94) u95 95),Z6846,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u113 Z2570 113),(R (R Z7716 u94 94) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3551⟩,⟨⟨(R u15 Z761 15),Z5726,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1929,Z7129,Z1929,Z1929⟩,(R u127 Z2852 127),Z3756⟩⟩,⟨⟨⟨Z172,(R Z4775 u102 102),Z172,Z172⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z6035 u82 82),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2184 u108 108),(R Z7316 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z375,(R (R Z5044 u56 56) u120 120),Z375,Z375⟩,⟨(R u91 (R u90 Z1422 90) 91),(R (R Z6676 u44 44) u108 108),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7549 u88 88) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3322⟩,⟨⟨Z605,(R Z5283 u102 102),Z605,Z605⟩,⟨(R u100 Z1752 100),(R (R Z6927 u44 44) u108 108),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2635 113),(R Z7752 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5791 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1946,(R (R Z7177 u82 82) u94 94),Z1946,Z1946⟩,Z2965,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z5813 u102 102),Z971,Z971⟩,⟨(R Z2052 u36 36),(R (R Z7220 u82 82) u104 104),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u90 Z3009 90)⟩,⟨⟨(R u65 Z225 65),(R (R Z4880 u56 56) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1208 u22 22) u56 56),(R (R (R Z6215 u44 44) u82 82) u108 108),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2327,(R (R Z7388 u44 44) u108 108),Z2327,Z2327⟩,Z3215⟩,⟨⟨(R u65 Z446 65),(R Z5147 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R Z6761 u82 82),Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R (R Z7647 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3437⟩,⟨⟨Z691,(R (R (R Z5478 u56 56) u102 102) u120 120),Z691,Z691⟩,⟨(R u100 Z1854 100),Z6997,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2707 49),(R (R Z7810 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4544 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z987,Z5839,Z987,Z987⟩,⟨Z2125,(R (R Z7250 u82 82) u104 104),Z2125,Z2125⟩,Z3080⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4918 u56 56) u78 78) u120 120),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1330 90),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2355,(R Z7503 u88 88),Z2355,Z2355⟩,(R u127 Z3248 127)⟩,⟨⟨Z500,(R Z5179 u78 78),Z500,Z500⟩,⟨Z1516,(R (R Z6824 u44 44) u108 108),Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R (R Z7690 u94 94) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3495⟩,⟨⟨(R u15 Z741 15),Z5692,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,(R Z7057 u94 94),Z1911,Z1911⟩,⟨(R (R Z2777 u22 22) u56 56),(R (R Z7847 u44 44) u108 108),(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4733 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),Z5859,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2159 u44 44),(R (R (R Z7283 u44 44) u82 82) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3115⟩,⟨⟨Z349,(R Z5023 u102 102),Z349,Z349⟩,⟨(R (R u91 Z1389 91) u95 95),Z6607,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2377,(R (R (R Z7526 u44 44) u88 88) u108 108),Z2377,Z2377⟩,(R u63 Z3271 63)⟩,⟨⟨Z568,(R Z5259 u102 102),Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6866 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2593 u82 82),(R (R (R Z7724 u44 44) u94 94) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3560⟩,⟨⟨(R u15 Z765 15),Z5737,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1933,Z7135,Z1933,Z1933⟩,(R u49 Z2921 49),Z3761⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4804 u102 102),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1133,(R (R Z6084 u44 44) u108 108),Z1133,Z1133⟩,⟨(R Z2188 u108 108),(R Z7343 u94 94),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3163 127)⟩,⟨⟨Z380,(R (R Z5055 u56 56) u120 120),Z380,Z380⟩,⟨(R u91 Z1426 91),(R (R Z6684 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3327⟩,⟨⟨(R Z615 u108 108),(R (R Z5295 u56 56) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1783,(R (R Z6952 u88 88) u104 104),Z1783,Z1783⟩,⟨Z2656,(R (R Z7760 u44 44) u108 108),Z2656,Z2656⟩,Z3632⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5795 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1999,(R Z7184 u82 82),Z1999,Z1999⟩,(R Z2989 u26 26),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,Z5817,Z975,Z975⟩,⟨Z2083,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2083,Z2083⟩,Z3018⟩,⟨⟨(R u65 Z233 65),Z4890,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u91 (R u90 Z1262 90) 91),Z6256,(R u91 (R u90 Z1262 90) 91),(R u91 (R u90 Z1262 90) 91)⟩,⟨Z2339,(R Z7401 u88 88),Z2339,Z2339⟩,(R Z3226 u94 94)⟩,⟨⟨(R u65 Z452 65),(R (R Z5160 u78 78) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1468,(R Z6772 u104 104),Z1468,Z1468⟩,⟨(R u113 Z2525 113),(R (R Z7662 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3454⟩,⟨⟨Z695,(R (R Z5500 u56 56) u120 120),Z695,Z695⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z7011 u44 44) u108 108),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2731 113),(R (R (R Z7823 u44 44) u104 104) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4611 u56 56) u102 102) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z5845,Z1004,Z1004⟩,⟨Z2134,(R Z7256 u82 82),Z2134,Z2134⟩,(R Z3092 u44 44)⟩,⟨⟨(R u15 Z308 15),(R (R Z4934 u56 56) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6539,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2359,(R Z7508 u88 88),Z2359,Z2359⟩,(R u127 Z3253 127)⟩,⟨⟨Z512,(R Z5186 u78 78),Z512,Z512⟩,⟨Z1606,(R (R Z6832 u94 94) u104 104),Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R Z7695 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3517⟩,⟨⟨(R u79 Z746 79),(R Z5717 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1919 u102 102),(R Z7085 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u86 Z2797 86),Z3724⟩⟩,⟨⟨⟨Z139,Z4747,Z139,Z139⟩,⟨(R u86 Z1058 86),(R (R Z5863 u56 56) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2170,(R Z7287 u82 82),Z2170,Z2170⟩,(R Z3121 u108 108)⟩,⟨⟨Z360,(R Z5027 u102 102),Z360,Z360⟩,⟨Z1394,Z6615,Z1394,Z1394⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R (R Z7534 u44 44) u88 88) u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z588 u44 44),(R (R Z5265 u56 56) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6875 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z7741 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨(R u79 Z789 79),Z5741,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1937,(R (R (R Z7153 u44 44) u104 104) u108 108),Z1937,Z1937⟩,(R u113 Z2946 113),Z3765⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4846 u56 56) u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1167,Z6131,Z1167,Z1167⟩,⟨Z2229,(R Z7352 u94 94),Z2229,Z2229⟩,Z3175⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5066 u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1430 91),(R (R Z6726 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2476 u44 44),(R Z7563 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3357⟩,⟨⟨(R u15 Z622 15),Z5302,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1788 u36 36),(R Z6958 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7764,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3639⟩,⟨⟨Z917,(R (R (R Z5799 u56 56) u102 102) u120 120),Z917,Z917⟩,⟨Z2016,(R (R Z7195 u82 82) u104 104),Z2016,Z2016⟩,Z2994,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25923 ok25923)
