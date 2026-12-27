import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 14496628828) (lf 90117)) (node (lf 1315106069256880132) (lf 1117015860944044056) (lf 107759387836464) (lf 1315106069256880132)) (node (lf 663631) (lf 1135043453861691456) (lf 663631) (lf 663631)) (node (lf 16443662515) (lf 882810542271004722) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 95668450738200) (lf 765693306687799316) (lf 5033271307)) (node (lf 26941189349415) (lf 8855446047466539712540) (lf 1098997068951617596) (lf 26941189349415)) (node (lf 119311441649815) (lf 122606687682598) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 1044943972181205062) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 95661806960675) (lf 801730896981262372) (lf 1220629)) (node (lf 11437512784544503578646) (lf 1008901985586118702) (lf 1098993765584699474) (lf 11437512784544503578646)) (node (lf 827459) (lf 1004406080929234964) (lf 827459) (lf 827459)) (node (lf 8658034801) (lf 12818677852) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736230924) (lf 1135026963804553306) (lf 7453331373773036159014) (lf 85837127663781805736230924)) (node (lf 680003) (lf 7896161322331974303790) (lf 680003) (lf 680003)) (node (lf 136904835915945) (lf 105014500917286) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309863) (lf 93467616051242) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3514795) (lf 6936714439023520940044) (lf 1597575)) (node (lf 6715398561535624495238) (lf 927836091707932700) (lf 134148203872304) (lf 6715398561535624495238)) (node (lf 133605092925651) (lf 8855446074954330406990) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 122608163618876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946263557) (lf 837759151358033948) (lf 801722102901522452) (lf 1946263557)) (node (lf 8781505959233624260750) (lf 6862972514117985091624) (lf 118760409890884) (lf 8781505959233624260750)) (node (lf 136354476007636) (lf 14966390864) (lf 136354476007636) (lf 136354476007636)) (node (lf 68727732019261) (lf 1044946171204460618) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1237015) (lf 954870335600754742) (lf 7453331372673524531236) (lf 1237015)) (node (lf 67623924949019) (lf 117659287601216) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925283) (lf 81370236551188) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 846753704886894604) (lf 3260675) (lf 3260675))) (node (node (lf 221207) (lf 1134992876326060056) (lf 91266713616422) (lf 221207)) (node (lf 127008023109831) (lf 954863182198341686) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 105014501277734) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 97865662332978) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3506545) (lf 972880883000770572) (lf 11074084997)) (node (lf 128104447385737) (lf 8855256896282189807644) (lf 882803389674061874) (lf 128104447385737)) (node (lf 51132995624981) (lf 9298239993616737894484) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 1004413780731969604) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301723143) (lf 92363473551400) (lf 891794097328144404) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 954855485616947240) (lf 1098987168514834502) (lf 11289920813158002606098)) (node (lf 53332555816989) (lf 105012756086796) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105000128700) (lf 7248535632) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 153933305790484) (lf 116559171977280) (lf 972886382169604132) (lf 153933305790484)) (node (lf 68723839311901) (lf 1008926174841929818) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241445) (lf 122606552743972) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 945837294735736852) (lf 3277077) (lf 3277077))) (node (node (lf 1564823) (lf 1008901980485435416) (lf 972886382572257322) (lf 1564823)) (node (lf 12175328519692063694914) (lf 1135009369000771642) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 122606955757610) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 1098981672299167804) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 738671705970737172) (lf 13355786375)) (node (lf 6862972516324592599178) (lf 8265069172313467502620) (lf 8560181066288524214332) (lf 6862972516324592599178)) (node (lf 119311307415701) (lf 9298276029010826690656) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693423836756623464) (lf 122608700719172) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1225023082331373580) (lf 117659288232022) (lf 1044916484390486036) (lf 1225023082331373580)) (node (lf 16443138197) (lf 8265123222106065813544) (lf 1044950569250865232) (lf 16443138197)) (node (lf 1843423) (lf 1044912086343999500) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 14496268351) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 1080977171206242382) (lf 1044925280483508260) (lf 14698373275)) (node (lf 1564735) (lf 837765192497971246) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 1004418176631062564) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 90169081167908) (lf 3359007) (lf 3359007))) (node (node (lf 15100813469) (lf 954876376337989656) (lf 97862709297200) (lf 15100813469)) (node (lf 13557596300) (lf 1080977167783411776) (lf 13557596300) (lf 13557596300)) (node (lf 111225898279995991730552880) (lf 6375997488) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3293515) (lf 118760812904522) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 90119) (lf 3539291) (lf 127552476479580) (lf 90119)) (node (lf 8412490009117514285188) (lf 1135043453861691416) (lf 108857825738800) (lf 8412490009117514285188)) (node (lf 794705) (lf 8855392031758801862734) (lf 794705) (lf 794705)) (node (lf 9224480056519836713138) (lf 118760075051058) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033517067) (lf 13086752792) (lf 882786895388868628) (lf 5033517067)) (node (lf 25841409253391) (lf 9298239962830412316700) (lf 1044938474891575356) (lf 25841409253391)) (node (lf 9076798002144061571222) (lf 97865662455858) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 122608834936902) (lf 16980599019) (lf 16980599019))) (node (node (lf 46730922074117) (lf 954858784151683107) (lf 909817289648767012) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 100067101376566) (lf 127557845221480) (lf 9076653868811560468630)) (node (lf 876611) (lf 1004411578487455764) (lf 876611) (lf 876611)) (node (lf 8657969217) (lf 134155384815708) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638221) (lf 1117024659922944112) (lf 882796791798988838) (lf 103914654638221)) (node (lf 1728707) (lf 9150539919346505515054) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 1004406082137194534) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 107761266884656) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3260771) (lf 747674509326467084) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1080958479038808092) (lf 14496268336) (lf 8486322024707295297670)) (node (lf 133604958691475) (lf 9298239990318203011150) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028053) (lf 105015977672764) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11610988683) (lf 1008895937198424092) (lf 7305757411287486660628) (lf 11610988683)) (node (lf 4362477615) (lf 8264925063722461151272) (lf 1044942872669552708) (lf 4362477615)) (node (lf 104576584825608357357895706) (lf 14967046280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 1099000918181838922) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 1080963977066709046) (lf 8560136017098110894116) (lf 5838675991)) (node (lf 138001394393259) (lf 136350985551936) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 1044957719029415956) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 118756652154892) (lf 3326211) (lf 3326211))) (node (node (lf 778263) (lf 1116985074618007576) (lf 846770192460939306) (lf 778263)) (node (lf 963883583311200390) (lf 8855392018564662329398) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 1098983323579875366) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 1044932979212484658) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 882782498147827724) (lf 13221601413)) (node (lf 32438747488267) (lf 8264979100320919928860) (lf 118759202062386) (lf 32438747488267)) (node (lf 64327672045637) (lf 8855446079352376918102) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 945863686705791044) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 1080956277062172707) (lf 945837291111841812) (lf 11745222791)) (node (lf 16308986035) (lf 1134999473396121640) (lf 1044943972449714246) (lf 16308986035)) (node (lf 68725987057749) (lf 882810539720867852) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 134155384815696) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 123158389325888) (lf 909817290051633188) (lf 3959660571)) (node (lf 1423205656265465884) (lf 1117015864433901664) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1099005867796758692) (lf 882810541331480612) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408153) (lf 81372988145684) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140627507527822) (lf 981884780365135896) (lf 118758664962090) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 8265105217603160948794) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 1099000916034355242) (lf 16175194287) (lf 16175194287)) (node (lf 3178821) (lf 118760410251332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 972867689397911572) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 8043735265026314502172) (lf 909830484996472892) (lf 8633913991695749628042)) (node (lf 1098997070630109332) (lf 105014769737770) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303956283625) (lf 909835989198389318) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570207763) (lf 131952938975267) (lf 9003056024455457079316) (lf 5570207763)) (node (lf 1351829) (lf 9150593959243499175976) (lf 127557845188688) (lf 1351829)) (node (lf 1843297) (lf 860277698713649172) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 127557845901416) (lf 2023663) (lf 2023663))) (node (node (lf 51129237069845) (lf 1008922877850550356) (lf 1098968476817391652) (lf 51129237069845)) (node (lf 516143) (lf 9150422825756193669166) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 105014367060004) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 891803994811842598) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 1080977167783411736) (lf 103359462211632) (lf 319523)) (node (lf 100949364644900102929465358) (lf 1117009263874179136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17181843694) (lf 14497079344) (lf 17181843694) (lf 17181843694)) (node (lf 3457359) (lf 1098989368880562250) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1099005861554978920) (lf 1106053)) (node (lf 56628540137479) (lf 756690503600504860) (lf 111056043720752) (lf 56628540137479)) (node (lf 50033618231379) (lf 8265105228598277226574) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681444) (lf 1044932977064927282) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624254603) (lf 123158389325848) (lf 118757188304916) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 94569274802216) (lf 118760409792580) (lf 91277957943850287122137102)) (node (lf 136903762043093) (lf 122608700948548) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846315707) (lf 111057050402890) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 1008901984982138926) (lf 90166127886372) (lf 10537312403)) (node (lf 2039977) (lf 1080963977670688822) (lf 134148204101724) (lf 2039977)) (node (lf 1990885) (lf 122605479264276) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 1099005865245966440) (lf 17249050849) (lf 17249050849))) (node (node (lf 846764701413228692) (lf 783712100156669976) (lf 891803991053746214) (lf 846764701413228692)) (node (lf 14295801989) (lf 8265123225404600696878) (lf 14295801989) (lf 14295801989)) (node (lf 1117024664621449384) (lf 909832139229970470) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359023) (lf 115457848393776) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 118756651433996) (lf 1409392645)) (node (lf 57727649128487) (lf 783712101364776988) (lf 127550328897584) (lf 57727649128487)) (node (lf 8929206034056162730178) (lf 8855401042256591503444) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 103361341546556) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11611119757) (lf 94569275613224) (lf 7453367392674450538516) (lf 11611119757)) (node (lf 62126769446953) (lf 8264961092519480180776) (lf 9003056050843736145988) (lf 62126769446953)) (node (lf 138003407855771) (lf 127558315212904) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 14496292944) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 927843788759089210) (lf 882795692287361060) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 1117005968829251662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 1098983322371915796) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 1098955284020101132) (lf 3293453) (lf 3293453))) (node (node (lf 1319055) (lf 123156845821976) (lf 118758664699946) (lf 1319055)) (node (lf 5436399685) (lf 8855446061760190873654) (lf 5436399685) (lf 5436399685)) (node (lf 1639378441600868452) (lf 882810541734133802) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178813) (lf 891816089439748156) (lf 3178813) (lf 3178813)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 118756651696140) (lf 7231862348606289805445)) (node (lf 10994736874783047434250) (lf 927827290380304412) (lf 882808886426894396) (lf 10994736874783047434250)) (node (lf 12544308438262509879316) (lf 8855446081551400173658) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 122610043617348) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288457229) (lf 95669055676462) (lf 81371108868116) (lf 3288457229)) (node (lf 1548467) (lf 9150512894450206359592) (lf 111056849076298) (lf 1548467)) (node (lf 12839492374438441861204) (lf 76972189941772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974959) (lf 115461539463250) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 136352529055808) (lf 90166128148516) (lf 10537361555)) (node (lf 103916399599773) (lf 1135043457082949752) (lf 103916399599773) (lf 103916399599773)) (node (lf 7986798631) (lf 891802892548751396) (lf 7986798631) (lf 7986798631)) (node (lf 3522841) (lf 846766899026427940) (lf 3522841) (lf 3522841))) (node (node (lf 4362346525) (lf 113254932676632) (lf 1098971775352045610) (lf 4362346525)) (node (lf 15772377291) (lf 9298140900131284402234) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 103360468844592) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 1098986070345678916) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9195012228) (lf 3539327) (lf 6567788569145960087572) (lf 9195012228)) (node (lf 103915460010125) (lf 8043744272225569259548) (lf 103360267681852) (lf 103915460010125)) (node (lf 1761367) (lf 14497079391) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 108858027147334) (lf 16712114409) (lf 16712114409))) (node (node (lf 10134659219) (lf 136350985904248) (lf 7231871364596804927524) (lf 10134659219)) (node (lf 16443220117) (lf 9298275998224501112872) (lf 7248511056) (lf 16443220117)) (node (lf 12987084341976450596896) (lf 860280997248581652) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1958079) (lf 14496399455) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 1135024764781297750) (lf 846767993437683750) (lf 51129237020685)) (node (lf 11806208975238779502624) (lf 963865983540789294) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8121032805) (lf 1044925280483532836) (lf 8121032805) (lf 8121032805)) (node (lf 3227941) (lf 1044926382142717990) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 1080980466318344216) (lf 103361341259824) (lf 1368227)) (node (lf 131405532684431) (lf 1008926169741606976) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 6376095792) (lf 7852679251) (lf 7852679251)) (node (lf 3277139) (lf 127552476479568) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 666609716033650700) (lf 1597573)) (node (lf 100617059377319) (lf 9297915703657241051164) (lf 14496170032) (lf 100617059377319)) (node (lf 102158438002440724053245970) (lf 8265123242996786741326) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250566740) (lf 882810542942093372) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624369291) (lf 756694358065217564) (lf 1098959680723877908) (lf 13624369291)) (node (lf 855780147877691534) (lf 1008900885806055464) (lf 1098986069003206724) (lf 855780147877691534)) (node (lf 123159866687700) (lf 111063493312586) (lf 123159866687700) (lf 123159866687700)) (node (lf 9298289549712696230074) (lf 118760812568650) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 117108525670533) (lf 1135002774548742190) (lf 801730898994544676) (lf 117108525670533)) (node (lf 33539064487963) (lf 1116994973712973882) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990887) (lf 118760074805268) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 134155384815724) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 981870486713761816) (lf 1044926379995037734) (lf 270363)) (node (lf 5839118407) (lf 9150593962542034059310) (lf 5839118407) (lf 5839118407)) (node (lf 7315742763) (lf 945860936248999974) (lf 7315742763) (lf 7315742763)) (node (lf 3195187) (lf 9127690288) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 7748434228663000907788) (lf 4630683653)) (node (lf 11342766217) (lf 9297942725255005323292) (lf 1099005860212703280) (lf 11342766217)) (node (lf 8929206034056095482002) (lf 9298140914424935563348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513108) (lf 891820484734795844) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 122887) (lf 819747502097350696) (lf 882786896999645204) (lf 122887)) (node (lf 1466419) (lf 8855274917277769089064) (lf 909835983628353606) (lf 1466419)) (node (lf 1126021967331803290) (lf 1004384090159480844) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140754468946164) (lf 127556167467088) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429905047) (lf 1008908582051905594) (lf 8560172045895129923620) (lf 14429905047)) (node (lf 1548349) (lf 1117009267364134996) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 1004393987374891044) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 846758102933405716) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 837765192095219736) (lf 972880885014036522) (lf 1269903)) (node (lf 180326886850628) (lf 954865381221597242) (lf 180326886850628) (lf 180326886850628)) (node (lf 7584210991) (lf 118760074985514) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 118759873380412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3506553) (lf 1098955282677628940) (lf 4765048839)) (node (lf 129204361732267) (lf 1116978477548437532) (lf 882808888305942588) (lf 129204361732267)) (node (lf 134704470319301) (lf 9298239996915272777818) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259515496) (lf 1044942872669577284) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1225023081257484300) (lf 11544059968) (lf 945837292856688660) (lf 1225023081257484300)) (node (lf 12685041813) (lf 8043744278822639026216) (lf 1044946171204436042) (lf 12685041813)) (node (lf 794719) (lf 118756651819020) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 115455969452114) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 945846087875969060) (lf 12550627475)) (node (lf 16980091053) (lf 8264961095818015064110) (lf 16980091053) (lf 16980091053)) (node (lf 15638257863) (lf 90166329475108) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 945846090828759076) (lf 3440925) (lf 3440925))) (node (node (lf 6509830169) (lf 123151745286168) (lf 846774590507466800) (lf 6509830169)) (node (lf 1654980) (lf 954876376337989696) (lf 1654980) (lf 1654980)) (node (lf 62129722695761) (lf 122608834625584) (lf 62129722695761) (lf 62129722695761)) (node (lf 3457353) (lf 1044943974328762438) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11275411588) (lf 10939293760) (lf 6567806583544469602324) (lf 11275411588)) (node (lf 103365704237196) (lf 8265123215508996046876) (lf 945859282015502396) (lf 103365704237196)) (node (lf 119311441748167) (lf 122605479723028) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018073) (lf 118760544133190) (lf 17249018073) (lf 17249018073))) (node (node (lf 14161207443) (lf 819750800632234030) (lf 6936741473815424745508) (lf 14161207443)) (node (lf 30239992635415) (lf 927837192293302318) (lf 134148204101712) (lf 30239992635415)) (node (lf 1153045214564909216) (lf 122605479002132) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067577) (lf 134155385634932) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 1080983768276009050) (lf 1098969576328527910) (lf 85837127537679366701088780)) (node (lf 11806492703664705503264) (lf 1135002771931004974) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 8121032745) (lf 1098983323445657636) (lf 8121032745) (lf 8121032745)) (node (lf 3162407) (lf 93467615821866) (lf 3162407) (lf 3162407))) (node (node (lf 1315073083908046852) (lf 1080983764853276696) (lf 945863679390810160) (lf 1315073083908046852)) (node (lf 1071978770998018190) (lf 1117015860944044096) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 14966161456) (lf 7718199347) (lf 7718199347)) (node (lf 3359063) (lf 115457848475730) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 127557845450856) (lf 155653)) (node (lf 11611218085) (lf 1135030259721961496) (lf 1098986069003108400) (lf 11611218085)) (node (lf 6510223439) (lf 7896161339924160348238) (lf 6510223439) (lf 6510223439)) (node (lf 16577880275) (lf 1004410480989077554) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885804043) (lf 107214061027352) (lf 8560054943508725055508) (lf 2885804043)) (node (lf 61026184060971) (lf 9150593952646429409308) (lf 1044938474623041596) (lf 61026184060971)) (node (lf 135804116164807) (lf 105014770073642) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 1044957722384859206) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074131) (lf 95668450885678) (lf 846766893926055972) (lf 46730922074131)) (node (lf 11437512784544503480342) (lf 1080959579624177710) (lf 1098993765584830546) (lf 11437512784544503480342)) (node (lf 876647) (lf 882810540257738772) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 7248535644) (lf 8658034785) (lf 8658034785))) (node (node (lf 86322065875085) (lf 1080987066810892384) (lf 846767994779959334) (lf 86322065875085)) (node (lf 1614019) (lf 8043735274921919152174) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 860285396503117862) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326247) (lf 1098971776694517802) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3539297) (lf 7305649320498383061004) (lf 1204363)) (node (lf 8486322024707362447522) (lf 954857689472204828) (lf 115454895603760) (lf 8486322024707362447522)) (node (lf 118211795902611) (lf 9150593980134220103758) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549875) (lf 1004418178241675324) (lf 16980549875) (lf 16980549875))) (node (node (lf 1206980094170578948) (lf 89620667170844) (lf 801722103706828820) (lf 1206980094170578948)) (node (lf 35737416622121) (lf 783718698434543656) (lf 1044953873959944260) (lf 35737416622121)) (node (lf 1794139) (lf 115457848500306) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 1044957722653294666) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910035) (lf 963870386754863158) (lf 846766895268331556) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 119858310889536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 122605479362580) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 882782501905924108) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 94569274605592) (lf 1044926380263669798) (lf 221199)) (node (lf 118211393151111) (lf 1080963973643763766) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 1044940128051331110) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 945853787410153522) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 8560136003903971360780) (lf 13221568645)) (node (lf 15637749897) (lf 9297978754052024352796) (lf 909824987438334002) (lf 15637749897)) (node (lf 64327135158341) (lf 8265123247394833252438) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986798647) (lf 107764957970500) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 963862690173468712) (lf 9002902902068126203924) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 1008898681950699560) (lf 1044953874094161990) (lf 11289920815357025861650)) (node (lf 68725718605909) (lf 122604942131212) (lf 68725718605909) (lf 68725718605909)) (node (lf 140754468896956) (lf 14966161488) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 153933775577110) (lf 117658683621440) (lf 891802892347424804) (lf 153933775577110)) (node (lf 1423172670715281436) (lf 1080983768879988826) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16443547845) (lf 860285396368900132) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 118757189025812) (lf 3293461) (lf 3293461))) (node (node (lf 1826967) (lf 1080959575597105176) (lf 891806191956049962) (lf 1826967)) (node (lf 12175256455500754599946) (lf 8265069188806141919290) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 1044940128319766570) (lf 16175194347) (lf 16175194347)) (node (lf 3506497) (lf 891820487486259268) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 7231862348601457147924) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 8855364982673246896156) (lf 891816087560699964) (lf 8633913991695816810658)) (node (lf 134704738771093) (lf 9298276037806919712880) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693423836756607080) (lf 1098986074036666436) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1204243) (lf 119858311487578) (lf 81371108966420) (lf 1204243)) (node (lf 1548453) (lf 8855419032465845207080) (lf 115455969345616) (lf 1548453)) (node (lf 1827035) (lf 1044957718492545036) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 14497079388) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 1117005968225271886) (lf 1098968476817260580) (lf 8043618171440365453450)) (node (lf 532543) (lf 7822257252446690033710) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 118760074936356) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 1098968478159634468) (lf 3408159) (lf 3408159))) (node (node (lf 15033704604) (lf 963883575726948376) (lf 1044932977064558640) (lf 15033704604)) (node (lf 1605772) (lf 1117005965339246656) (lf 1605772) (lf 1605772)) (node (lf 140753663541480) (lf 14965932080) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342667) (lf 111059801964618) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3178845) (lf 9127690332) (lf 155659)) (node (lf 1368103) (lf 774711505353768988) (lf 1044943972181000240) (lf 1368103)) (node (lf 925777) (lf 9150539936938691559502) (lf 925777) (lf 925777)) (node (lf 2007157) (lf 118759201955890) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 113260637044760) (lf 909808493555744788) (lf 9597722763)) (node (lf 61026049810471) (lf 9298275991627431346204) (lf 9003056046445689634876) (lf 61026049810471)) (node (lf 9076798002144061472918) (lf 105015978033212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599003) (lf 1098987168514957382) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182728842672787832836) (lf 954858789453594670) (lf 90165322580004) (lf 10182728842672787832836)) (node (lf 1499305) (lf 927841590339813430) (lf 134154915053676) (lf 1499305)) (node (lf 106994141370981130044981282) (lf 1004413777510744084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 127556167499880) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914386137229) (lf 1135039058432458864) (lf 972885282792177702) (lf 103914386137229)) (node (lf 1613893) (lf 9298113871936450363438) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 882810541465698342) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260715) (lf 108860778528816) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3309923) (lf 846753699786522636) (lf 1597587)) (node (lf 1384489) (lf 1116987276057837596) (lf 127557845188656) (lf 1384489)) (node (lf 133605361377491) (lf 9298276019115222040654) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980582645) (lf 1044940129527726140) (lf 16980582645) (lf 16980582645))) (node (node (lf 95118293049477) (lf 1008913529384468508) (lf 846758099175309332) (lf 95118293049477)) (node (lf 62126769446959) (lf 8855220874082240544808) (lf 107759388033092) (lf 62126769446959)) (node (lf 104576584825607806998102042) (lf 9127583836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727329235005) (lf 115461539381328) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691175943) (lf 1135007172595253302) (lf 846766897147379748) (lf 3691175943)) (node (lf 138001260109995) (lf 138550008840256) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 105013293449236) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 76974941503500) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 95669054717976) (lf 882798990016774186) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 8855401025763917086774) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639371844329750628) (lf 1099000915765919782) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3440955) (lf 97865662562354) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 891789697402585100) (lf 11074183301)) (node (lf 58827831894059) (lf 8855274910680699322396) (lf 1044932977064902706) (lf 58827831894059)) (node (lf 51132995510293) (lf 9150593984532266614870) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 945863680263340100) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 1080956280485314600) (lf 118757188567060) (lf 13892706439)) (node (lf 16308920467) (lf 8043708250025619996712) (lf 9003056051943247773766) (lf 16308920467)) (node (lf 53332555767837) (lf 882782499154460684) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 118761350226002) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 131952334995520) (lf 9002920925262728740900) (lf 6107144219)) (node (lf 12685107373) (lf 1135030262943416416) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 882795693293994020) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 1098959682066612244) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 102258876825624) (lf 93464663031850) (lf 1318945)) (node (lf 14698537163) (lf 8265123232001670463546) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 105015306240048) (lf 16040943823) (lf 16040943823)) (node (lf 3227973) (lf 107761267081284) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 738671708923527188) (lf 13356032135)) (node (lf 103915460059301) (lf 8265096193911231774748) (lf 8560199080687033729084) (lf 103915460059301)) (node (lf 9002984002601856041108) (lf 105015306608690) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303956283609) (lf 909835982755938374) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570224147) (lf 131952939393136) (lf 747687701318516772) (lf 5570224147)) (node (lf 2007205) (lf 9298167911833444024360) (lf 14496399440) (lf 2007205)) (node (lf 12986944728738600452128) (lf 1004392886789505044) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2023647) (lf 127557845188703) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569883) (lf 1080980466318344259) (lf 765703199339659302) (lf 51131384569883)) (node (lf 1564859) (lf 9297996778346138517550) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 90166329573412) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 91268592566310) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 1117005965339246616) (lf 118759872757808) (lf 352291)) (node (lf 100949364644900102929432590) (lf 1135023662652096576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541480) (lf 14496292912) (lf 140753663541480) (lf 140753663541480)) (node (lf 3490127) (lf 115457848393808) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 134149546344556) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 8264898035527627112476) (lf 118760812396592) (lf 88859811120685952419553314)) (node (lf 63228026216531) (lf 8855401038958056620110) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681428) (lf 1044957721042681906) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11476787339) (lf 131952334995480) (lf 81370034864148) (lf 11476787339)) (node (lf 96218744414351) (lf 927836092513239080) (lf 107758314192964) (lf 96218744414351)) (node (lf 136904298930391) (lf 108864470057030) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250203) (lf 945866978798223434) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670547) (lf 1080959579020197934) (lf 1044925280483147812) (lf 117108525670547)) (node (lf 16644489384) (lf 1135007173199233078) (lf 1099005860212736104) (lf 16644489384)) (node (lf 1876163) (lf 945860935041040404) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 1099005860212703327) (lf 17249018097) (lf 17249018097))) (node (node (lf 846764701413228684) (lf 837755296490422296) (lf 972886382303821862) (lf 846764701413228684)) (node (lf 15369543813) (lf 8855419035764380090414) (lf 15369543813) (lf 15369543813)) (node (lf 1925227) (lf 1004413778718703654) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 14496628784) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 76971988353036) (lf 2483134469)) (node (lf 57727649128485) (lf 7822203199355556839452) (lf 7248511024) (lf 57727649128485)) (node (lf 8043744303020015894674) (lf 8265123246295321624660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 122608163848252) (lf 16980549861) (lf 16980549861))) (node (node (lf 774704907278172292) (lf 783718697226534947) (lf 882786896194338836) (lf 774704907278172292)) (node (lf 7583703081) (lf 8855256902879259574312) (lf 1098986069003436100) (lf 7583703081)) (node (lf 1126021967331868874) (lf 9127690335) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852675792889672121417788) (lf 14967046224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 954865386523361338) (lf 7748515306650433257508) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 981901278542774356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 1098959680724262932) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 738671711876317204) (lf 3326221) (lf 3326221))) (node (node (lf 1564833) (lf 131952938975256) (lf 93464662769706) (lf 1564833)) (node (lf 7047012421) (lf 9298167919530025418806) (lf 7047012421) (lf 7047012421)) (node (lf 1957999) (lf 891817740988891178) (lf 1957999) (lf 1957999)) (node (lf 3244349) (lf 909830487949262908) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1105927) (lf 3408249) (lf 76971988615180) (lf 1105927)) (node (lf 10994736881380117200906) (lf 954848888547180572) (lf 972885284268572732) (lf 10994736881380117200906)) (node (lf 119311307530437) (lf 9150593986731289870426) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 107764958068804) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219405) (lf 107214062059566) (lf 1098959680724140052) (lf 5436219405)) (node (lf 1466533) (lf 8265096200508301541416) (lf 1044946171204337738) (lf 1466533)) (node (lf 12839366271999406669852) (lf 122604942393356) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974943) (lf 115455097012306) (lf 974943) (lf 974943))) (node (node (lf 10537361547) (lf 138549404860480) (lf 1044925280483409956) (lf 10537361547)) (node (lf 139100906021037) (lf 819750793988456494) (lf 139100906021037) (lf 139100906021037)) (node (lf 6912794663) (lf 1004411579561197604) (lf 6912794663) (lf 6912794663)) (node (lf 3277083) (lf 882795696045457444) (lf 3277083) (lf 3277083))) (node (node (lf 6509830173) (lf 116553870213144) (lf 1044928579018391594) (lf 6509830173)) (node (lf 14698504331) (lf 9298167921729048674362) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 107764957872176) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 108860778610758) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92368171745412) (lf 11544059971) (lf 6936723450620822208532) (lf 92368171745412)) (node (lf 846771849111306380) (lf 8265105201110486532124) (lf 1044938474622943292) (lf 846771849111306380)) (node (lf 65426781003799) (lf 12818571356) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712114393) (lf 122608834707526) (lf 16712114393) (lf 16712114393))) (node (node (lf 10403094675) (lf 138550008840227) (lf 747687703466000420) (lf 10403094675)) (node (lf 16443023509) (lf 819750801236213806) (lf 134148203970640) (lf 16443023509)) (node (lf 140752589668568) (lf 1004396185324437524) (lf 140752589668568) (lf 140752589668568)) (node (lf 1827007) (lf 14967046252) (lf 1827007) (lf 1827007))) (node (node (lf 51131384569877) (lf 1008926174237950042) (lf 91264834207782) (lf 51131384569877)) (node (lf 11806492703664705601584) (lf 1008901980485582894) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8121098345) (lf 1044957720103157796) (lf 8121098345) (lf 8121098345)) (node (lf 3260709) (lf 1098969577671262246) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 1135023662652096536) (lf 1098981670956531760) (lf 1400995)) (node (lf 1071978770998051014) (lf 1080983764853276736) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 127556167467056) (lf 7852679219) (lf 7852679219)) (node (lf 3293523) (lf 9127690320) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 7748299120674179547148) (lf 1138823)) (node (lf 96218610196615) (lf 783720903631814684) (lf 6174670896) (lf 96218610196615)) (node (lf 102158438020455122562727954) (lf 8855419053356566134862) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 882808887433527356) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624500363) (lf 94568940011548) (lf 7231925398996240449556) (lf 13624500363)) (node (lf 1071961176664260774) (lf 1080958479844114472) (lf 972892981386952772) (lf 1071961176664260774)) (node (lf 1117015867454570708) (lf 111059801989194) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2072701) (lf 122610043666506) (lf 2072701) (lf 2072701))) (node (node (lf 14295474325) (lf 837769597188259894) (lf 8560090981101837107236) (lf 14295474325)) (node (lf 67624059232283) (lf 1135009372222488634) (lf 67624059232283) (lf 67624059232283)) (node (lf 1892547) (lf 118757188689940) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 666609719791747084) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 1008892084880637976) (lf 91266713518118) (lf 270359)) (node (lf 6912860231) (lf 9150666020136072118318) (lf 6912860231) (lf 6912860231)) (node (lf 7181262891) (lf 1004418176765280294) (lf 7181262891) (lf 7181262891)) (node (lf 3227955) (lf 134149546344496) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 972875385442549772) (lf 4630814725)) (node (lf 15637749927) (lf 6863008536317934354460) (lf 134148204101680) (lf 15637749927)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1004411581708681284) (lf 2023543) (lf 2023543))) (node (node (lf 385039) (lf 837761900606865448) (lf 8560172037099036901396) (lf 385039)) (node (lf 32439284424723) (lf 9150422822457658785832) (lf 118760544010310) (lf 32439284424723)) (node (lf 9224371956382669815962) (lf 860277698176778252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 127550328922192) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1261025489527685140) (lf 1080966176089964602) (lf 882795694166409252) (lf 1261025489527685140)) (node (lf 35738222026781) (lf 1135023665873649748) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 860280998322323492) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 882786899952435220) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 95661806960664) (lf 846770194608521258) (lf 1564827)) (node (lf 180326886932550) (lf 1008908577555349562) (lf 180326886932550) (lf 180326886932550)) (node (lf 7449960495) (lf 118758665084970) (lf 7449960495) (lf 7449960495)) (node (lf 3375425) (lf 103363220570172) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 118756651794444) (lf 9597689991)) (node (lf 129205167038635) (lf 1134992876326354972) (lf 9002893916859104002108) (lf 129205167038635)) (node (lf 117112149942421) (lf 9298276025712291807322) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515496) (lf 1044957722250641476) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1225023082331226124) (lf 11543273536) (lf 9002956945263654748180) (lf 1225023082331226124)) (node (lf 16443220147) (lf 8265105207707556298792) (lf 1044946171472969802) (lf 16443220147)) (node (lf 778331) (lf 122610043158540) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1098993770618060882) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 981897979403911246) (lf 118758262407204) (lf 14698111123)) (node (lf 16980091037) (lf 8855256906177794457646) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 122606553006116) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 118758262767652) (lf 3473693) (lf 3473693))) (node (node (lf 532513) (lf 131948912050200) (lf 882803388063301680) (lf 532513)) (node (lf 13557596300) (lf 963883575726948416) (lf 13557596300) (lf 13557596300)) (node (lf 62129722695729) (lf 111063492804656) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162443) (lf 108860778840134) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 92369915805720) (lf 7231889370199221420052) (lf 1138699)) (node (lf 846771849111306380) (lf 8855419025868775440412) (lf 945859283089244220) (lf 846771849111306380)) (node (lf 135804250415315) (lf 105014367420452) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712016089) (lf 122610043633734) (lf 16712016089) (lf 16712016089))) (node (node (lf 14161240211) (lf 837765192095219747) (lf 765702101975515172) (lf 14161240211)) (node (lf 65424633258023) (lf 954858790057574446) (lf 118761349414994) (lf 65424633258023)) (node (lf 843877) (lf 860285395295158292) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 127556167467100) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 1080983764853276739) (lf 6936777503711955402790) (lf 85837127663781805736280084)) (node (lf 565315) (lf 7822347324439237607470) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 1098968476817285156) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 118758665420842) (lf 3211559) (lf 3211559))) (node (node (lf 1315106069458231330) (lf 1117012562409111576) (lf 118760409694256) (lf 1315106069458231330)) (node (lf 8781650092016033906830) (lf 1135030259721961536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 134153237332016) (lf 16577896691) (lf 16577896691)) (node (lf 3408215) (lf 1044950571398529106) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 14496628844) (lf 286725)) (node (lf 15369314469) (lf 1117024657037197336) (lf 108857020432432) (lf 15369314469)) (node (lf 7583965263) (lf 8043735292514105196622) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 1004411580500721714) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885902347) (lf 102265520603160) (lf 801722100888240148) (lf 2885902347)) (node (lf 26941189316623) (lf 9298167905236374257692) (lf 103361341521980) (lf 26941189316623)) (node (lf 9076798002144061571270) (lf 12818907184) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 108864469827654) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944596496389) (lf 95662008434734) (lf 882795691481890852) (lf 15944596496389)) (node (lf 12282388647) (lf 1116988376643207214) (lf 14496399452) (lf 12282388647)) (node (lf 942183) (lf 882786897200971796) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 134153237332060) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386186381) (lf 1135030262339436640) (lf 972880884745601062) (lf 103914386186381)) (node (lf 1630403) (lf 8265096203806836424750) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 1004400584578973734) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162411) (lf 97865662087216) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3162467) (lf 738667310071709708) (lf 1335435)) (node (lf 8486285992611741450374) (lf 963864888726962204) (lf 1044950569250865200) (lf 8486285992611741450374)) (node (lf 133605361361107) (lf 9298167932724164952142) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662549) (lf 118760075132988) (lf 16443662549) (lf 16443662549))) (node (node (lf 95118293049483) (lf 927831143905607708) (lf 8560090972305744085012) (lf 95118293049483)) (node (lf 3288719401) (lf 7600842277067709333544) (lf 118760410021956) (lf 3288719401)) (node (lf 51133398278219) (lf 122609640472658) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889492541) (lf 111057922941002) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1677910023) (lf 981884785264377910) (lf 972880884611383332) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 123156845822016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 1044940126843371540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 76974941405196) (lf 3293443) (lf 3293443))) (node (node (lf 778267) (lf 92363272028184) (lf 1098969576329019430) (lf 778267)) (node (lf 127007486173319) (lf 1116992771199598646) (lf 127007486173319) (lf 127007486173319)) (node (lf 15772246187) (lf 1044957720237375526) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 118759202291762) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000375941) (lf 3178869) (lf 846753703007846412) (lf 10000375941)) (node (lf 1044928033423917192) (lf 837755296893321244) (lf 97862709542962) (lf 1044928033423917192)) (node (lf 46734814781461) (lf 8855419057754612645974) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 107758515519556) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 981877088682983464) (lf 909808493958610964) (lf 11745222795)) (node (lf 12550856883) (lf 1080956277062369320) (lf 1044943972181180486) (lf 12550856883)) (node (lf 51133398294557) (lf 860285394758287372) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 134148203872319) (lf 1056891) (lf 1056891))) (node (node (lf 153933775577108) (lf 119857706909760) (lf 8560181053094384680996) (lf 153933775577108)) (node (lf 1423205656265465914) (lf 1135026964408533082) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16443547813) (lf 1004400584444756004) (lf 16443547813) (lf 16443547813)) (node (lf 3326229) (lf 81372988014612) (lf 3326229) (lf 3326229))) (node (node (lf 1564815) (lf 1116988373152940056) (lf 909820588586516522) (lf 1564815)) (node (lf 12175328513094792527882) (lf 8855392020763685584954) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 1044957720505810986) (lf 16175194343) (lf 16175194343)) (node (lf 3522881) (lf 107761266982980) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 738671708118220820) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 9150512887853136592924) (lf 909830484191166524) (lf 8633859947400709554314)) (node (lf 134704470204565) (lf 105013293342740) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456473) (lf 1098986069003329604) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675923) (lf 123156846370912) (lf 1098959680724238356) (lf 1543675923)) (node (lf 1548437) (lf 9150566937645734903848) (lf 1098993765584617552) (lf 1548437)) (node (lf 1827031) (lf 76973062479884) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 14496292956) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 1135020366734786638) (lf 1044925280752042020) (lf 1286173)) (node (lf 516155) (lf 8264979110216524578862) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 118758262431780) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 91268592304166) (lf 3440927) (lf 3440927))) (node (node (lf 1335331) (lf 981897974504865816) (lf 882808885621522480) (lf 1335331)) (node (lf 1695823) (lf 1135020364117164096) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 115461539381296) (lf 140753663541480) (lf 140753663541480)) (node (lf 3359055) (lf 1044946173352017994) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 286739) (lf 3244381) (lf 134149546344540) (lf 286739)) (node (lf 30239724216359) (lf 6420223628153316507676) (lf 108858899480624) (lf 30239724216359)) (node (lf 7584096337) (lf 9298113889528636407886) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867123) (lf 122610043469874) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403029131) (lf 119857706909720) (lf 81369229557780) (lf 10403029131)) (node (lf 91276186993368266130636814) (lf 783720904437121064) (lf 972886384317087812) (lf 91276186993368266130636814)) (node (lf 9076798001593970114710) (lf 107764958429252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 1099000917913403462) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981044251920580612) (lf 963865988708352046) (lf 945846087204601892) (lf 10182981044251920580612)) (node (lf 2039991) (lf 954863188104085558) (lf 127550597431388) (lf 2039991)) (node (lf 1892581) (lf 105013293219860) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 127550597431391) (lf 17249050873) (lf 17249050873))) (node (node (lf 6936696433977169445004) (lf 1135043456478969976) (lf 882796793678037030) (lf 6936696433977169445004)) (node (lf 11953940565910645915652) (lf 8855401021365870575662) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425576) (lf 1004410480183771174) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309867) (lf 111059801817136) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 891789696731316236) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 1135001674567352348) (lf 14496399408) (lf 26940786663461)) (node (lf 120410953375891) (lf 8043744303011894837332) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114405) (lf 1044957721713770556) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537246853) (lf 1080953531236483100) (lf 972880883537641492) (lf 10537246853)) (node (lf 7583703087) (lf 9150368779262130241576) (lf 1098986069003305028) (lf 7583703087)) (node (lf 138003407855819) (lf 127556167729256) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 115455096930384) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838659591) (lf 1135014320695902262) (lf 9002857874867945439268) (lf 5838659591)) (node (lf 138001260044443) (lf 1008919577772163150) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258181) (lf 81371108990996) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 1044912088491556876) (lf 3178765) (lf 3178765))) (node (node (lf 1319067) (lf 11543248920) (lf 909820588183650346) (lf 1319067)) (node (lf 1035945575395639430) (lf 8265123229802647207990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441600868458) (lf 105014769352746) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506491) (lf 1098976174741028914) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3342709) (lf 891789698207891468) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 9150422815860589019164) (lf 1044932977333436466) (lf 10994520702000933650442)) (node (lf 64327672045589) (lf 9298167937122211463254) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 1004418178778546244) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 1116985077504344104) (lf 81370035126292) (lf 13892968591)) (node (lf 133603213598867) (lf 8265069178910537269288) (lf 1098987168515063878) (lf 133603213598867)) (node (lf 68725987057693) (lf 891789698409218060) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 118761349439570) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 131948912074816) (lf 945846087204864036) (lf 6107389979)) (node (lf 12685107357) (lf 1117024660526923888) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 1004410480049553444) (lf 7047274567) (lf 7047274567)) (node (lf 3473689) (lf 747687707224096804) (lf 3473689) (lf 3473689))) (node (node (lf 2214830105) (lf 1116994970222805016) (lf 1044928579018293290) (lf 2214830105)) (node (lf 15772278987) (lf 8855419042361449857082) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 122607492284464) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 1044942874817134660) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 8560027921910960783380) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 8855392004271011168284) (lf 945859281344397372) (lf 95119232770189)) (node (lf 1098995421161226388) (lf 107764958093380) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018101) (lf 1004413780866187334) (lf 17249018101) (lf 17249018101))) (node (node (lf 3422773267) (lf 131952938975299) (lf 6567788577942053109796) (lf 3422773267)) (node (lf 2007189) (lf 9150666016837537234984) (lf 134154915053648) (lf 2007189)) (node (lf 12987084341976450695200) (lf 860278798225293332) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 127558315868264) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477269) (lf 1008923975214694486) (lf 6936741474914936373286) (lf 33537319477269)) (node (lf 1564855) (lf 927837185984954414) (lf 1564855) (lf 1564855)) (node (lf 8121032807) (lf 122606553104420) (lf 8121032807) (lf 8121032807)) (node (lf 3178789) (lf 118758396985382) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 1135020364117164056) (lf 103360267518000) (lf 417827)) (node (lf 131405532717255) (lf 1080981565829988416) (lf 131405532717255) (lf 131405532717255)) (node (lf 17181843688) (lf 14967046192) (lf 17181843688) (lf 17181843688)) (node (lf 3162451) (lf 14496628816) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 666609713886167052) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 8855193845887406506012) (lf 1044946171204288560) (lf 88859811084653856798556166)) (node (lf 102158438020456222141603906) (lf 9150548944137946316878) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272316500) (lf 122607492759602) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624270987) (lf 136350381572120) (lf 1044916484390125588) (lf 13624270987)) (node (lf 131403384971431) (lf 954857690277511208) (lf 1044942872669454404) (lf 131403384971431)) (node (lf 136904298930389) (lf 108860778733638) (lf 136904298930389) (lf 136904298930389)) (node (lf 16846250171) (lf 1004418179181199434) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295408787) (lf 1116988376039227438) (lf 90167201628196) (lf 14295408787)) (node (lf 1531963) (lf 102266124632122) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 945837291984273428) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 1099005867393450088) (lf 17249018081) (lf 17249018081))) (node (node (lf 846763051944411276) (lf 85766202163224) (lf 118758396526630) (lf 846763051944411276)) (node (lf 1026937276495052932) (lf 9150566940944269787182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 91265841102886) (lf 7449976939) (lf 7449976939)) (node (lf 3244337) (lf 9127559216) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3260781) (lf 1044912086343614476) (lf 4630618117)) (node (lf 11342766245) (lf 8855220867485170778140) (lf 134148203970608) (lf 11342766245)) (node (lf 8929188018558074372242) (lf 8855419056655101018196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549845) (lf 1099000917242314812) (lf 16980549845) (lf 16980549845))) (node (node (lf 1171471) (lf 783718705078321192) (lf 7748515297854340235284) (lf 1171471)) (node (lf 7583834161) (lf 837761893963087912) (lf 972888583474593862) (lf 7583834161)) (node (lf 999919527894007962) (lf 134149546344543) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067245757) (lf 6376095824) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 963872585778118714) (lf 972885282657959972) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 1008922876307046484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 1099000914557960212) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 81372987654164) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 136350985551896) (lf 1044928579018031146) (lf 1826977)) (node (lf 7047094343) (lf 9150666024534118629430) (lf 7047094343) (lf 7047094343)) (node (lf 7584211047) (lf 1004411579963850794) (lf 7584211047) (lf 7584211047)) (node (lf 3277117) (lf 103363220471868) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617368583) (lf 3424633) (lf 1044912086343876620) (lf 2617368583)) (node (lf 102816082665643) (lf 1008892084880932892) (lf 882808887232200764) (lf 102816082665643)) (node (lf 134704738771155) (lf 9298167939321234718810) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577650871) (lf 107758515617860) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436219425) (lf 100067102187574) (lf 972892978165727252) (lf 5436219425)) (node (lf 1466517) (lf 8855392010868080934952) (lf 111057922818122) (lf 1466517)) (node (lf 12839492374438441861148) (lf 945832893937762316) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138689183988937637950) (lf 1044950569250971730) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 954876381639639118) (lf 90167201890340) (lf 12550643867)) (node (lf 139100906021021) (lf 7822239238048180518958) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040927463) (lf 1004413778584485924) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 891802895300214820) (lf 3375389) (lf 3375389))) (node (node (lf 270361) (lf 117653516058648) (lf 1044928579286925354) (lf 270361)) (node (lf 8634058124478159274122) (lf 9298239979323086733370) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 107758515421232) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375433) (lf 118760544469062) (lf 3375433) (lf 3375433)))) (node (node (node (lf 92368171745412) (lf 95668450910254) (lf 747678909252026388) (lf 92368171745412)) (node (lf 103365704237220) (lf 8855401011470265925660) (lf 103361341423676) (lf 103365704237220)) (node (lf 12618104422856248672278) (lf 127558314950719) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956185305) (lf 945864779774967878) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013707411) (lf 138550009159804) (lf 747687705345048612) (lf 12013707411)) (node (lf 1098981675118133396) (lf 837765199745728558) (lf 127550597431376) (lf 1098981675118133396)) (node (lf 123709958062240) (lf 105013292957716) (lf 123709958062240) (lf 123709958062240)) (node (lf 9445859000902036996286) (lf 134154915668084) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 1008926176385433690) (lf 91265639514150) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 1080959575597252654) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642281) (lf 105014367191076) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 93467615559722) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 981902372551442456) (lf 891820483057057840) (lf 1466531)) (node (lf 999912930287337614) (lf 1117012562409111616) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896947) (lf 12818677808) (lf 7986896947) (lf 7986896947)) (node (lf 3342675) (lf 134149546344528) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 972858892767887372) (lf 1204359)) (node (lf 127005338443943) (lf 819749700650844188) (lf 127550328799280) (lf 127005338443943)) (node (lf 102158438020456222074355730) (lf 9150566958536455831630) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641320661) (lf 1004411581171810364) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1155085) (lf 783715955829489692) (lf 7305712375291212873748) (lf 1155085)) (node (lf 1071961176664260750) (lf 1116987276863143976) (lf 945863680062013508) (lf 1071961176664260750)) (node (lf 136354006221012) (lf 12818907216) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727732084845) (lf 111057050501194) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14295408773) (lf 100066497396790) (lf 801730900873592868) (lf 14295408773)) (node (lf 32439015923739) (lf 113261241024576) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 122610043224084) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 738667313829806092) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 1080949679992307736) (lf 1098969576328790054) (lf 270351)) (node (lf 5302181895) (lf 9298239972726016966702) (lf 5302181895) (lf 5302181895)) (node (lf 16040943819) (lf 118760074952742) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 846774595607822386) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 846753701128798220) (lf 9463472261)) (node (lf 11342749833) (lf 819740898383806492) (lf 846774591849726002) (lf 11342749833)) (node (lf 51132995625029) (lf 9298167936022699835476) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 909834889686761540) (lf 8121147479) (lf 8121147479))) (node (node (lf 647183) (lf 92363272028195) (lf 9002893894868871446548) (lf 647183)) (node (lf 63225878470707) (lf 9297996775047603634216) (lf 1044943972181082182) (lf 63225878470707)) (node (lf 53332555817045) (lf 860278797688422412) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606975676) (lf 127558314950736) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1261025489527685140) (lf 1135009371618508858) (lf 9002893903664964468772) (lf 1261025489527685140)) (node (lf 68723839311931) (lf 1008923975818674262) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 1004396186398179364) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 891794099207192596) (lf 3522833) (lf 3522833))) (node (node (lf 1826971) (lf 954858784151683096) (lf 882798991627550762) (lf 1826971)) (node (lf 180326886932548) (lf 1080966172667019322) (lf 180326886932548) (lf 180326886932548)) (node (lf 7449927759) (lf 122610043404330) (lf 7449927759) (lf 7449927759)) (node (lf 3408193) (lf 1044938476770623548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 1044912086343974924) (lf 10134560903)) (node (lf 102816082649227) (lf 7896134290838605381660) (lf 891816085681651772) (lf 102816082649227)) (node (lf 134704470319253) (lf 9150666047623862812768) (lf 134704470319253) (lf 134704470319253)) (node (lf 1693423836756623476) (lf 107764958199876) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10035389090458612383756) (lf 13087637568) (lf 118757188665364) (lf 10035389090458612383756)) (node (lf 12013838485) (lf 8855401018067335692328) (lf 118761349333072) (lf 12013838485)) (node (lf 778327) (lf 105012756447244) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1098993765584724050) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 1008919577168183374) (lf 1044953871812460580) (lf 12550627467)) (node (lf 139100905906333) (lf 9150404811357684154414) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911047) (lf 945860936114782244) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 90169081036836) (lf 3490077) (lf 3490077))) (node (node (lf 794657) (lf 136347495432216) (lf 97861903990832) (lf 794657)) (node (lf 13557596300) (lf 981897974504865856) (lf 13557596300) (lf 13557596300)) (node (lf 62129722499121) (lf 111057050353712) (lf 62129722499121) (lf 62129722499121)) (node (lf 3244363) (lf 1098987169857306694) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1812045835) (lf 11544059928) (lf 7453250299084138692628) (lf 1812045835)) (node (lf 103365704188044) (lf 9150566931048665137180) (lf 118759873019964) (lf 103365704188044)) (node (lf 119311441748119) (lf 90169081061412) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 108864469696582) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161436819) (lf 837765199141748782) (lf 765702103854563364) (lf 14161436819)) (node (lf 65424633258007) (lf 963865989312331822) (lf 1098997070428012626) (lf 65424633258007)) (node (lf 876645) (lf 1004400583371014164) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 127550328922204) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280076) (lf 1117012562409111587) (lf 801732000385220646) (lf 85837127663781805736280076)) (node (lf 581699) (lf 8265069182209072152622) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 1099000915631702052) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227943) (lf 93467615920170) (lf 3227943) (lf 3227943))) (node (node (lf 10773348921001831055364) (lf 1135026961187029016) (lf 107758314094640) (lf 10773348921001831055364)) (node (lf 6510223439) (lf 1117024657037197376) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 134148203995184) (lf 16846332147) (lf 16846332147)) (node (lf 3424599) (lf 115457848606802) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 134154915217524) (lf 548869)) (node (lf 15369347237) (lf 1135039055815114776) (lf 118760543928368) (lf 15369347237)) (node (lf 7584096337) (lf 8265096221399022469198) (lf 7584096337) (lf 7584096337)) (node (lf 16309182643) (lf 1004413779524010034) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033385995) (lf 10939269144) (lf 846758097833033748) (lf 5033385995)) (node (lf 61026184060967) (lf 9150666010240467468316) (lf 1098981670956793916) (lf 61026184060967)) (node (lf 8191327264458147414166) (lf 105015306944562) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599027) (lf 108858899685446) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190542357) (lf 927837191689322542) (lf 891802890870849572) (lf 46731190542357)) (node (lf 12282290327) (lf 1135002775152721966) (lf 134154915053660) (lf 12282290327)) (node (lf 942187) (lf 1004410478975811604) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 134148203995228) (lf 8657969249) (lf 8657969249))) (node (node (lf 88521223348365) (lf 1135030264486920288) (lf 9002857875967457067046) (lf 88521223348365)) (node (lf 1663171) (lf 8855392014166615818286) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 860290894061338662) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195179) (lf 103363220308016) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3228003) (lf 8560027917512914272268) (lf 1597579)) (node (lf 8486322021408760414342) (lf 1008900885000749084) (lf 1098993765584617520) (lf 8486322021408760414342)) (node (lf 120410819158163) (lf 9150666037728258162766) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028069) (lf 122610043551804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246859) (lf 981874339434151964) (lf 7231970434992514236436) (lf 10537246859)) (node (lf 62125695688745) (lf 7822203205952626606120) (lf 1098997069488488516) (lf 62125695688745)) (node (lf 104576584825608357357961242) (lf 14496628831) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 1098989367538212938) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 1008906383028650038) (lf 846766896073637924) (lf 3691192343)) (node (lf 103916399583387) (lf 131952938975296) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 1044916484390510612) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 945832896689225740) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 1080956277062172696) (lf 801734195516145706) (lf 188431)) (node (lf 1035945575865442498) (lf 8855364996966898057270) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 105014501408806) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 97865662431282) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3228021) (lf 9002857861673805905932) (lf 11074117765)) (node (lf 1400875) (lf 7822257242551085383708) (lf 97863783284786) (lf 1400875)) (node (lf 64327135158293) (lf 9150566962934502342742) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 122608700489796) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 1008898686447255592) (lf 909808494763917332) (lf 13892706443)) (node (lf 12550824083) (lf 1116985074618204200) (lf 108858899660870) (lf 12550824083)) (node (lf 68725718605853) (lf 860290892316508172) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 134148203995216) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 123156241842240) (lf 891802893421166628) (lf 1269787)) (node (lf 1423205656064114716) (lf 1080987067414872160) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15369543845) (lf 860290893927120932) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 1044916486538067988) (lf 3375385) (lf 3375385))) (node (node (lf 1826959) (lf 100059853537304) (lf 9002920928561263624234) (lf 1826959)) (node (lf 12175328519691862294538) (lf 9298113878533520130106) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 122606955888682) (lf 16175194319) (lf 16175194319)) (node (lf 3547567) (lf 945863683014803524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 7748371182666264117268) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 9298086840443081441308) (lf 972888582803505212) (lf 8633913990596238000266)) (node (lf 1098997070630109380) (lf 105014367084580) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130793) (lf 1099000917779185732) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422724115) (lf 123158389948512) (lf 1044916484659019796) (lf 3422724115)) (node (lf 2007229) (lf 8855446054063609479208) (lf 14496268368) (lf 2007229)) (node (lf 1827023) (lf 1098955282677751820) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 14967046236) (lf 2056383) (lf 2056383))) (node (node (lf 15944730714125) (lf 1008922875703066708) (lf 9003056033251550101540) (lf 15944730714125)) (node (lf 516151) (lf 8855274920576303972398) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 122610043355172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 882796795557085222) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 1008919572671741976) (lf 891816085010481200) (lf 303139)) (node (lf 44535523139655) (lf 1080980466318344256) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175186152) (lf 122609640030256) (lf 16175186152) (lf 16175186152)) (node (lf 3440975) (lf 111059802095690) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 127552476512360) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 6862945485923151052828) (lf 1098987168514752560) (lf 30239724199943)) (node (lf 1728595) (lf 8043744299713359953998) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 105015306584114) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 123156241842200) (lf 945837291111579668) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 837764099965665320) (lf 9002902928456405270596) (lf 91277957943850287122169870)) (node (lf 123709622509781) (lf 107761267105860) (lf 123709622509781) (lf 123709622509781)) (node (lf 16846315739) (lf 111063492853834) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046450943836164) (lf 981880387217866798) (lf 118758262046756) (lf 10182981046450943836164)) (node (lf 16711606441) (lf 1008906383632629814) (lf 1099005860212703324) (lf 16711606441)) (node (lf 1925349) (lf 81370236452884) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 127558314983528) (lf 17249050865) (lf 17249050865))) (node (node (lf 720662262378037388) (lf 94568469200920) (lf 9002893904764476096550) (lf 720662262378037388)) (node (lf 15369674949) (lf 9150548926545760272430) (lf 15369674949) (lf 15369674949)) (node (lf 1117024664621465768) (lf 1004411579695415334) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326251) (lf 9127460912) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3211625) (lf 76971183046668) (lf 1089541)) (node (lf 57727112241189) (lf 6862972507520915324956) (lf 134154915053616) (lf 57727112241189)) (node (lf 133605092909203) (lf 8265105231896812109908) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114389) (lf 105015977803836) (lf 16712114389) (lf 16712114389))) (node (node (lf 11610988677) (lf 1134996726765027356) (lf 8560136008302017871892) (lf 11610988677)) (node (lf 4362477609) (lf 9297942731852075089960) (lf 1044942872938086468) (lf 4362477609)) (node (lf 120410684874907) (lf 127552476479583) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 122609640030288) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 102265520652346) (lf 7305793448880598712356) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 1080977171810222158) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 122605479493652) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 76974941634572) (lf 3244301) (lf 3244301))) (node (node (lf 1319063) (lf 116559775957016) (lf 93463857463338) (lf 1319063)) (node (lf 8486466157489704943750) (lf 9150566945342316298294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 122606955397162) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522875) (lf 882808890184990780) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 945832893065330700) (lf 13221798021)) (node (lf 10994736881380318601250) (lf 9297996768450533867548) (lf 7305793462074738245692) (lf 10994736881380318601250)) (node (lf 64327135043605) (lf 9298239994716249522262) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 118760409915460) (lf 16577880279) (lf 16577880279))) (node (node (lf 927837190347636870) (lf 1134999476013858856) (lf 1044916484390387732) (lf 927837190347636870)) (node (lf 8929061901273685835922) (lf 8855364989270316662824) (lf 118760812445770) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 1004411577950584844) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 122610043732050) (lf 1007711) (lf 1007711))) (node (node (lf 85232590957988797898440714) (lf 136350381572160) (lf 118758262308900) (lf 85232590957988797898440714)) (node (lf 16980091067) (lf 1135039059036438640) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 891817740586237988) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 90169080676388) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 1135009369000722456) (lf 93465736773674) (lf 270365)) (node (lf 13893197963) (lf 9150566947541339553850) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 105015977410608) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 107761267212356) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92368171745412) (lf 3506559) (lf 747678905225494548) (lf 92368171745412)) (node (lf 103915460059277) (lf 9298113862040845713436) (lf 118759872921660) (lf 103915460059277)) (node (lf 1098997070629994644) (lf 115461539487826) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 136905641238745) (lf 108864469598278) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5570453523) (lf 131954482970736) (lf 6936723459416915230756) (lf 5570453523)) (node (lf 12684927125) (lf 9298239969427482083368) (lf 127550328897616) (lf 12684927125)) (node (lf 106390194929471084095471648) (lf 1004393986301149204) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 14497079404) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 1008923977362178134) (lf 801731996492890150) (lf 33537050976269)) (node (lf 1564847) (lf 954858784151830574) (lf 1564847) (lf 1564847)) (node (lf 7047274537) (lf 1044940127917113380) (lf 7047274537) (lf 7047274537)) (node (lf 3195173) (lf 91268592664614) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 981901273039798296) (lf 1044938474622779440) (lf 1351843)) (node (lf 113813078204559) (lf 1117010363385823296) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 12818546736) (lf 1990771) (lf 1990771)) (node (lf 3227987) (lf 9127559248) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 7231790286609372577804) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 9150341751067296202780) (lf 115454224498736) (lf 88859811120682653817520134)) (node (lf 102157552558725185994768402) (lf 9298122896727891165262) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936101522781798484) (lf 1099000916571226162) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476885643) (lf 138549404860440) (lf 81371108605972) (lf 11476885643)) (node (lf 131403384971407) (lf 963864889532268584) (lf 107759387934788) (lf 131403384971407)) (node (lf 1117015867454570708) (lf 122608835166278) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16846119099) (lf 118760813355082) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 1116999921649516590) (lf 1098968476816900132) (lf 10537312389)) (node (lf 33539064487979) (lf 1080966176693944378) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 1004418175557320724) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 134148204101727) (lf 17248952545) (lf 17248952545))) (node (node (lf 846764701413179532) (lf 927827290380009496) (lf 91265639776294) (lf 846764701413179532)) (node (lf 1630279) (lf 8855446057362144362542) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 122606687223846) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 127552476479536) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 1098955282677366796) (lf 2483200005)) (node (lf 92919941079177) (lf 9150368772665060474908) (lf 127550597431344) (lf 92919941079177)) (node (lf 8929206032956583854226) (lf 9150566961834990714964) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443547861) (lf 891820491177246788) (lf 16443547861) (lf 16443547861))) (node (node (lf 122891) (lf 783718698635870248) (lf 972885281584218132) (lf 122891)) (node (lf 11216124835161333678120) (lf 8264979106917989695528) (lf 909835982554611782) (lf 11216124835161333678120)) (node (lf 1126021967331868826) (lf 860268902083624972) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224719037) (lf 14966030416) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642887) (lf 981886984287633466) (lf 882795693092667428) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 1080980470345105492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 860278799299035172) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 801722106659618836) (lf 3440913) (lf 3440913))) (node (node (lf 1269911) (lf 138550008840216) (lf 6936777505910978658346) (lf 1269911)) (node (lf 7047094341) (lf 9298239977124063477814) (lf 7047094341) (lf 7047094341)) (node (lf 7584211023) (lf 105014769614890) (lf 7584211023) (lf 7584211023)) (node (lf 3309885) (lf 945859284968292412) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 76973062357004) (lf 2617434119)) (node (lf 96218878664843) (lf 1080949679992602652) (lf 8560172059089269456956) (lf 96218878664843)) (node (lf 119311307530389) (lf 9150666044325327929434) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 1044942878508122180) (lf 2039929) (lf 2039929))) (node (node (lf 1225005489071439884) (lf 102266125443130) (lf 945837291782946836) (lf 1225005489071439884)) (node (lf 2007219) (lf 9150539916047970631720) (lf 1098989367538090058) (lf 2007219)) (node (lf 1826911) (lf 118760074739724) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 1044957723190165586) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 963883580894396494) (lf 1098968476817162276) (lf 14698127515)) (node (lf 12684992669) (lf 7896026214343152943150) (lf 12684992669) (lf 12684992669)) (node (lf 16577798375) (lf 105014366961700) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 90169080938532) (lf 3391773) (lf 3391773))) (node (node (lf 4362346521) (lf 119852807749656) (lf 9003056036550084984874) (lf 4362346521)) (node (lf 13624713357) (lf 9298276008120105762874) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 108864469516336) (lf 1974385) (lf 1974385)) (node (lf 3424585) (lf 108860778709062) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11275411590) (lf 102265520676922) (lf 765693303735009300) (lf 11275411590)) (node (lf 95119165653132) (lf 9298122869240100470812) (lf 1098981670956695612) (lf 95119165653132)) (node (lf 12618104422856248573974) (lf 81372988039188) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018089) (lf 1004418178912763974) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161191059) (lf 138550008840259) (lf 9002758795676143108132) (lf 14161191059)) (node (lf 1499191) (lf 95669054865454) (lf 1099005860212703312) (lf 1499191)) (node (lf 140752589668512) (lf 81370236190740) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105473) (lf 134154915053663) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 1080983764853276707) (lf 91266713255974) (lf 85835946946058649289785356)) (node (lf 96718788228421268288176160) (lf 1116988373153087534) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584161833) (lf 90167202013220) (lf 7584161833) (lf 7584161833)) (node (lf 3326245) (lf 882798994580340778) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 1008926169741606936) (lf 107757508788272) (lf 1351717)) (node (lf 1071978770998050958) (lf 1080987063388209216) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332403) (lf 7248535600) (lf 8255332403) (lf 8255332403)) (node (lf 3539285) (lf 118761349775442) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 666609716838957068) (lf 1335431)) (node (lf 100617059360903) (lf 94568469495836) (lf 7248412720) (lf 100617059360903)) (node (lf 120410953392339) (lf 9298140911126400680014) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114419) (lf 1004413780195098684) (lf 16712114419) (lf 16712114419))) (node (node (lf 1946263563) (lf 819744752848519196) (lf 7453286327881157722132) (lf 1946263563)) (node (lf 1071961176664227982) (lf 1135001675372658728) (lf 9002956971651933814852) (lf 1071961176664227982)) (node (lf 136354476007638) (lf 9127583824) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727732084829) (lf 1044946177043005514) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 954848892909928580) (lf 927841589735833654) (lf 7231970443788607258660) (lf 954848892909928580)) (node (lf 67623924949035) (lf 116559775957056) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 105013293318164) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 76974941143052) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 1116978477548142616) (lf 1044953871946678310) (lf 778273)) (node (lf 98531217821735768159698950) (lf 9298276001523035996206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 122610043371558) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 882803392626851890) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 7748479264659274694668) (lf 10000343173)) (node (lf 15637749925) (lf 8264961085922410414108) (lf 8560136024794692288562) (lf 15637749925)) (node (lf 64327672045651) (lf 9150666041026793046100) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 909834883244310596) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723147) (lf 92369916002344) (lf 891794095449096212) (lf 5301723147)) (node (lf 11289668611578869858322) (lf 927833887450071080) (lf 108858899562566) (lf 11289668611578869858322)) (node (lf 68725987057755) (lf 1004393985764278284) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468946108) (lf 12818677840) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1261025489527685140) (lf 113260637044800) (lf 891802891542118436) (lf 1261025489527685140)) (node (lf 68723570860061) (lf 1080981569856733270) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 105014366699556) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 81372987916308) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 963865983540641816) (lf 9002893906963499352106) (lf 1237135)) (node (lf 1663051) (lf 1116994970222854202) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 105014769713194) (lf 7449927727) (lf 7449927727)) (node (lf 3440961) (lf 103363220701244) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 1098955282677858316) (lf 11208302727)) (node (lf 129205167055019) (lf 8043708243428550230044) (lf 972886383780216892) (lf 129205167055019)) (node (lf 134704738771141) (lf 9298240000213807661152) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693419988264583272) (lf 107759388057668) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1225023082331373582) (lf 113261241720910) (lf 1098997066267262996) (lf 1225023082331373582)) (node (lf 16443138213) (lf 9150548923247225389096) (lf 115454895603792) (lf 16443138213)) (node (lf 778319) (lf 76972190040076) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 1099000918718709842) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 1008919579315667022) (lf 118758262538276) (lf 14698111115)) (node (lf 1135011022429847708) (lf 9297978763947629002798) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040911015) (lf 945846088077295652) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 1044925282631090212) (lf 3522845) (lf 3522845))) (node (node (lf 6510092321) (lf 138546787123224) (lf 118759201587248) (lf 6510092321)) (node (lf 1654924) (lf 1008919572671742016) (lf 1654924) (lf 1654924)) (node (lf 62129454063665) (lf 12818448432) (lf 62129454063665) (lf 62129454063665)) (node (lf 3260747) (lf 945866981549686858) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2885787659) (lf 13087637528) (lf 765693305882492948) (lf 2885787659)) (node (lf 1433647) (lf 9298140883638609985564) (lf 118759873151036) (lf 1433647)) (node (lf 135804250415303) (lf 105014501638182) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 108858027245638) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 837765192699297838) (lf 9002776810074652622884) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 981880387821846574) (lf 115455969427538) (lf 65424633159703)) (node (lf 942181) (lf 860290892853379092) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 127558314950748) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663780156267462668) (lf 1117012562409111619) (lf 7231970444888118886438) (lf 85837127663780156267462668)) (node (lf 614467) (lf 9150512897748741242926) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 860280998456541222) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260711) (lf 1044928581165973546) (lf 3260711) (lf 3260711))) (node (node (lf 10773348921001831055364) (lf 1080987063388209176) (lf 1044942872669356080) (lf 10773348921001831055364)) (node (lf 7583965263) (lf 1135039055815114816) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 1004406082942500914) (lf 16443662547) (lf 16443662547)) (node (lf 3473751) (lf 1098993766927073362) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p34287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e3e385938ea793166c9e453ad8c0e4eb29adc37b26b550c629a8200a85f078427c538d86ca4e329cac4e327294d161b79344a85b14fc99840f386d603ca14dc36f05350a861b782a087f7139c1fd426183e60982132c1f304c9098e0f982628967138c25943d5870e0f521fac4e707e90fce27383f287f3139c1fc430986da0c22218c38908610cde1b5833686630dac198432f86d60cba113c1f1044d088e0f88222845307c4114426783e6099a21cc389087110ce1c48432844307c411043ad870a0eb2246c4e50919122e272848a8913139424442cf83ea0b3a134c1f304d10eae1c283aa874f0e141d343a9870a0ea221bc389086d12162728484890f139424344bb89c612ea25bc4e3096d12d627184b48973138c25c44f589c213d2279c4e109e513de27084f6875f0e141d753e587124f929eac1f327a94d5627293548b5b07c42d6542b81ce0b049db810ea85304fca13c81b0e97215c3a554258532032403747638ec606aa3d1c8570f45508e2e485e4a8430954197541f8e86212a1d7c06b0aca0ebaa0ec1f50d1a1a1c167541b81920314016541989b21c2c2765033a12647b40b79032a82f505c2238443216d505e86a844f2535505634586bc84131434104541383a20ceca08c14902f5503e223929c8ebf1f1c3af540d856a2a6aa05c68d066113c626c84f0872b010c1ca54098ab61632a03c5c50b861492a02c81b10ab215c42a540389b2074c26584eca8033ef4796816f1e8d4ffe9ff940102e605d478d54019e8a05bc79553ff9e723c840b88fbaa78b151c9e25301a1ca4ab42229300a7fb1b6437086b8a7f71c3c35d53f9a40642642229226a7ef0e1c2d2852486670dac19953f580824fce02f806ea7e3166403f850b04a220b43c7c7b90f1d4fbe07b8436a7db158c9f353eb807e047c9f4c01d00dd126e27284e109354f9e02f8226a7cb138c27284308ac7158c2af86f4a7c7095419842c183da0b028acc2ad16ed10d61c480f7086941ae3468332a0cf4564833843d20d54566225844522b14f861c48434a7bf00fc03a53dd870a15641d553db83e2156c111472b81760a422a8c5510bea0bec28582170e5620b219ac36b06694f661b5868d06694f5e0aa8192a7ab169404d8266853f0dbc14f53d385364f462e885cd0a494f3e0f5807f04a54f3637d86b0a6770dfc2cd933b27914f2e01a93c6a79307ac0448252a78f14cc1c647cf902a1f3a3a1c8150e851d163dc8744a78b013c1044ff99ff240342218fcaa7874f0c22684411ffd4f0e7fc844720191a6628b85190d314c962b293248e73207441f873901bd4f062dc8369055a02ec14753bf8dfe0dd29dec4d90e0e1034277482f8a6220ba9ddc5350b3207ac03f820104a24ee69a0876ca76f1e5c39f53b5870a139c27283aea767199c33b86f4a7630224128479790ba1e5a9d7d3af0a7214d495953afa27614c489e53ad81fa10e2180c36706014eae2a08208a71f0d8c9c753a9860a4c929d3c541274b09b49d1c04704114e86272932b005a05440e4539f8f761e464368790a73b20643abc8650ead4e6e34486870a4908260f78208844b07c4112532583e24c929ccc68b0d7d4e5e0a584a887ef139c06683f6a72b1a3c21284b6a7271f0c40fc821103d4e461b3938f83be0de2078c04501e200b29c6c685029a0c8a0cbc36b0d2a170c37a4195832a06b40cb53758a164dd42d7538b889e039c08741ff8a5e07fa9c4c5c90bd14e1e34686f4a70b1c3c35c538389fa4e064198770a6ff169c2838616a6fb1fe44368746a6f71a9c2d75379846607f29bbc50b26eb20c442e8824a6e7176c2d553718d4e113430b420183ce00cc100536f8bb24db62cb85aaa6d7079c10053698b3216aa9b3c6a909f94d960598183030e07229b1c7cb1067213c4195361831202ca9afc6a90c2d1c8e39188490c2d1f6e3ed885d0f914d7600d801300e14d6e29b8039089e0e329acc44701d2043a9abc53904014d5632a813909114d4e08793518ee61d0641d8740a69f04a431e934d82864d2e33093498e9e208442c53478b8e17a29a2c5c9053d4d0e1b381270c7e0c0c33086658f4221b442845ed8d1612da03cc08f016501de03c801100ed13e627084f88b63199433a86f48b5b156c11d830700ce089a27ec5b109fa16b22f3c5e70db617b299fc5970b5d03ce34a833081e303cc07881c8a6671e5c42e884487ef174c1fb429d86de0a72361c4e70ba60fea360c6c10dae1b0a42fc0070002217a3c1c4e707ed1cae39587828f0b4ccc3c247d390ba1f6a38dc71b0fa500160028003267d4d0642e8784a67b166499e482f8d5216ba3f8c7230fe11c7638e882ea67f0c5c2f982c28f3b1c8c3ce485f8b2e0f123ccc7dd109e1fba3bdc77b10be1e6299ec8310b5d4cee1e293398e4e1e3299bc5af266b1f6c999c85d10611f8642f877a85330dbc14c47278e4e1f823c3c77b10be1e1a998c4610f351de642e87788f370e0c1ca47898f36213c3c4532f903a4cb641f8738a65704cc09b802ca65304d4098802ca64f02ec15480dea64b01ac113532389c60f2c1fb48618f5221b4430437786c60dda990c1b10372064a98fc3b31fa907f60f381fca63b1b7c36b815506654c6e98d85dd0bb247ba98dd1f10bbe4a2298cc23504f94c5e98b8f3300663c6a98bc031006e3c7298ac1df06e9) (ReplayFast.packedGroup 6 0xd449eb552b825206aa9f8c4c903b24fc2a94c13909154fc6a1993f10d61549e05e80bb16fd549621c846caa47506c14f5519aa32107c37084b6aa430e241c384b4aa3f033414f551d834e037aa8dc6450601546620f84b509120f4c995551787965452a4ed49d0fcd545636b86db2a2712e4a88c1b90f0551fea3f817caa1f1d2c3a9550da8fe1ac2a85c0450165542612b829caa0f06e425c55058aca01ac1d6550384aa50ee066943aaa0300fc9f1802ca9ff4a04856844f24a553f601f9440a8cf1d2c3df8378a84f1a2ca33540383a6041ca139402a9f71d5c0be54f988ca1e6aa7bc157032551460ef9450a9eb041c0bc54f386ee05f4a78c75d0f8553be05e80dca9db1c44a3854eb8e2e4e22a74c70f2711520e3719482a9cf1fe4a72c81709e1538e2a0858c8247049409182c10f3a1c82a57c149067e52baa70c12702851d969968764a86f15dca1b5497a92e037aa6fc4f1284f509c0a254dd8db21b8435f54db8e6620e2a6cc7110d1a1afaa6bc6ff067a5212a6ac7e507d1534e32786f4a9a317041f4428f8b820a3aa67c76d0be61daaa66c6db053d532e3e1881f09e152d60aa94b4a9931c9c3b354c780c201c2a62c69506694f6612a948303724f62a61c149067605f2a60c3410dfe0ddaa5fc1cf2976522e19f948aa97b02ec15480dca977133437e84eea973095436b86db066a06e4a4154b78176037aa5ac255290652ce3718334a9630524a57c683064952b638b84f6a957150c3cd54a98e2e51c2a53c6ff294b0ddc35994a3905a1ef2a50c7d91039527e3879346a93b1ff423b549b82ae519aa4cc1dd09e2509c0a145cd85320a7c2e68266a92f1d2c39b549581c2524e99784f0a9230dd4a47d4450285523606183eaa9171a0c0a48365099a1bf40e984d9102e20643d48757105a0c94191817b02fa1acc358937100fe16642f980e70b5620c49a087970ed6094416086430b7e209aa44c40d056a51422dac7970ed60b0432185b5104d513e2db944ea90f0aa405d948586ee515c06e42cd8d2205641668336a907095414e54818e9604faa3fc75f10d151f60a68685064951ee0a684a8a8f3091c13b547780be0892a3ac55b044951ce0948142a8e3078427b546f8ab20fcaa24d449027951b60ab84b8a8d7052c26394698d0212a2a33c3cb0971519629a943128c74e042d754618796517e0b0869709715176083817a8ea304f43a88808a8b70744a2cc70906ed515e39d87c2a8ab1c2c1bb545382e24252a28c70b06ee4e4c277544f817a0fa2a26c53d0b19512e41d85e08f8f1c2c3e354498eae1d22a23c2af06e151163a787c2a8870e641dd5441a7c601caa1fc411094d210640f88408e7b1cf406f543d8b920a72a1dc5d3053950e629f85590b1950de06f873d0bc150d63f887cca8431a0425353f1905a20629f6c827102d4f8e02d805d0391210e0d588288e7b1cf442153d3803601ba9e3c5c70bc54efe05e80dea7631bf49cbc4cd28654e462219088a717172414d537b8f5e208a9bccf990a663e229b8c6b10a621aca9b2c04526c94d860f593f08aa307a42a8535786de4f4a99dc1f127d913b638184eca64f14c49b853158a724d7a438c53126f521be1b5942090db022499d472b86d21caa435c36f27c521961b193be90c70dec9e3485d8b364ec242bc4db272d213e01b9356909314e49b541ff83ce07fa41fc70b272120f601e9360904300e49c548158a5e4de215fc1ed057d07e60f381f886f30d8c1bc428f86d20a3a127c1eb049d094e0f5825284a307ac12843c986fe0f22403c1db264d13be26c84ee86070d9c181421783d2085a109c1e9042508560f4821485230da4148428d86d20a321e2c37f078907ee0f381fa849b07ac12642c383da0b0a3e3c36326290dd61b1837486e70d8c1b9437186c60dc21c6c37b071910661c08418873f0df41cf44158702105220ec3810839105e1c084168953136c25443e989be0fa23b0c7c70ec11f163e387c48f5f1f1c3d747a78f8e1e9a3a8c7c70ea11cf63e3873c835720840d5475d90421d723f5c8210fd51ee641088068e77208439d474f90421d3a007c7b9001d1dde3dc87768e671ee4399479f8f721e7a392c8150e49204640a88108e63205439847f3902a1fca41dc83f10791fa641f87e88fb320fc3ec47fd90ae1ff23ebc8570fad20b6432886290072194401482790da209a394c86d0e51200643688008ff321b43fc47e590da1f923d4c86d0f511e8643687a0829f20ec0a7482b90762122407c83b101d1ed641d87b4901b213c40647dd909e1f723d9c84f0f651e5642787948e5f213c397476b90ba1daa38cc85d0e311fb642e87ec8dab21c436a482990de1b52413c86b0da9142e414850a904b209c285476b904a142a3b4c82d0a151d9e415850a83571da40d547658ece06aa3b0c76b03551d4e3b281aa8e531d840d5414f8ea6053a007c729001d1c96392800e8e431c84007471f8e3e003a38cc719001d0c8e1b28322864b0d9419244ab89b612aa253c4db094d11d626e847488ef137423b43eb89be0faa1e1c37f07850f1e1bf83c687830dfc1e0441b8702106aa19c4d909d913ae26c84eaa833077ca0c540b86d6502a1cac383072917b627185eca7eb08dc9fa53e783e24f9a9fbc1f327ed41ae1b5906aa7df0e249f753a98aca4ea29dec1dd2779)) (q (ReplayFast.packedGroup 6 0x324e6eb83b51bbd321e1038c83197a3a141da8ebe99070824afe8207190e56941158df31e1614d464181fb0ee220cc64985aa990f57f46564c838b32165c6e18da11d3d1e2618b8788841308246438c829927177475c457b8bb615ea643c235040d320eafe8d6f040e32f46a783b51aad08de3e983c4841308dc10395a518f60dac1b7820706da088c28b8221003609a4ad28c83190e081c104836f06da0dac11185170442006c1348c8b85c609e2643c207041235fcad28cbd04e2324c6468c8719160f5c18b8c9d19320f9c4364237abfa081c65e95fb046e35bc1d98d4eabf757ec1035607855a0ad44dd56058bfe4f82b01c53d08be1e6ab00c6a72bd557fe35695eaabfb081c1b6836f04764f6aafdccbd19260ec464e55f98cde1622afbc07f010236c46d08e3c84130db41b7822100220822afac317162908261b6836f0412088a178c36b06da0dbc13182f104c108de11b95a4951b2a341548a90abe71c742bd55f186d60db407a82ceabdf4d2409f55ed856a0ab45b755e98be61aac30b4d7f86d60db41b78221044600746bf55cd84d209d299bc08f04d1369e3e8877703fd36861b5836f1b33169404d82689b2356bc9934d8b8eda07ea6c1c59b078935fe28c82ce9a6f17c420c4ced89be030c0d547f38fe61dd265ec36d06de31fe2b2806b04510bc628b801b0451081e1038d371b4e14d46bf82f1266e57346c582071a6e57a40198cbd1b4e35fc0dd86e707ae12e46c88c7f000236846c18ced078e12946cc845b27de14441ca55e99b4e57346c582071a6e57a465e83d71b220bc4af5c53526d64e0499f42f19b42360c67686a705e157a66bf82071a6e14d46d08d8319da50c43b888330b5e21c4178c6ad05e157366d08d8319da57a422495ccabd3081c69b8da9807614ec6c3c38d0fa21ddc9b542f19b0e0bc46d455e7a9e205eaaf2c0812bb136762ec85aa9b07360c6ce8da9089a3682af1c4792bc301841d655dd8112166c1e34d9d9b3a0b9c6c1843b0dce1b7c3398da1089611046c58d990a8617fc35f86389b0736841038d3703ce57746d4884f2bba36a46c1877310564c9c6d355dd98fe081c69b80372bba362c29d95e10eea4daaaf0c2071a6e14ec01b95df8f9e0e32aeec543072a117c6ce55db8f4a1d3c09f55d98eea1cc405155d78ee620ac30855d58cae0c4aae3c5ff0c71360e2f995c71b05574e1b5836d2ba303f430382ceab8f0dac1b685ef0be20b3c07e8d98a8f30274a3c542d809a50b26bfc5992b8e35faae7c8330b5157361768da88f13000400182530f120b0a6d1c36b06de570a6c0c04f0a8e1e6a103c20705c60bac16982e91b0e36a46c18ced1b0232f46d18d8b278a08f463f4da382de0dec22788210e821f349e58da69b03360417182eb040e573c11f8da31b52361c37386f10dbe5732ae7c04705d636a41718d87040e1b9c37886df2756368cae6c5e51b4e1aec2ed86a9169d081e373836b0dbe0dbc10182072b9a4e941388d811afe369c6c382eb05a636a435d8d830d520c5c55e8b6b05462f02ae6cd8105d233b465e82030dce06cc0dd836f05c60bac6c3818d1b5205bcae78a1114620a9c52b93fb2b9a369aae7c2031b52361c37386df06de369c35d86a914720a8c50c55cd8d52296aae5c52926e5572603f80a2ab8f0dac1b785930b2e09a404d8d90a79f16649e755b5809a56d2ad8d5b103f9571629f879aab87023c13055c182e2043aadfc5030af54d4601b810d26a207f2adec479086956ee23c95b98ab20eb2adbc54308be0e52adac54329f156ce9b595b18c2a56be4158772ab5b01343cd55ab8a860e52ad4c5f30c29569e29f8394ab4b0db41b7805f0441568e1b28683104d56863d087baab3f1c240ed82b5290910be28c83ab085d56760f981f1053510be217848cab371a0c3595509805a506ca845599806e07e2318c6210c624f42acbc29d053e096410e8524ab2b1b6424555938c7a1962ac8c5b908160ab42f0558f8e2e13e2ac6c1b10f0512ee0db84baa9a3030ca6847ff8dd217923f4c0bd0ffe1fe43f4881707d61b24abd558b82c21a5c25b55898e2a50baac3c71109ed5616a2b8378ab070524ac0c683064555fe38883530d7d194e3298308aafb1c2cabd54ef83ba100ca77557b83ba102427855798c8a04bc1815577825218f423a47ab8f461eaaabac4c702f955ce3bb8768aae30ae430582f481f303e401647a789e2559c3d38822aadf20ec3ad40f1811e07cc078556d898e131461e556b880e0ff45315569880e3162ab3c1270c7e0c0aab2c17302ea4072ab1c1390919558625f89a0aabf07640a1555d8c7a1972aadc1272aa903e607d80f9039155660218074aaaf107c24255558e0652625e6c6830d022f32aa9c23b0b1955460aa834d0319553e1b58155039155360aa8334984f10042058c26aa97055c1e884b8aa9302b41c883e2aa8f08641504c5d8ba603341fc45918b2253b4205840918b9546e097951aa8ab077ca2a4591a9da1642a3dc68528f51646387934708121004611458f8b1e14342c855458192087c14f47658eca0372a49c1dd2926037aaa1c03d0165550620f8488aa7f05241b281cf289205dc068953da9021d4aa8fc5d32a3d54ee14c9539837e0c22a9bc5a304cd54d634086b2aa67050ca98c74f0f4954bea248180aa5b00fc03853d78162) (q (ReplayFast.packedGroup 6 0x321e643876d03fa13fc27d82c10ef6084a643c7790f2e321a352c0830d4a1a842268e5298cf0d0c65646a59992319c16c8e01040e332435283431b62039c19c81e906d60dbc5b18b6f05ce0af47318c9d06ae0d644278e5d14662e2c3b681d10d4e1e5c15f4c9d86de2bea633c3431b62327410346a5868636c4103836d06de32745aa46a185ce398a2d4c0850b52020a2fad4c10e521eea2d4cda90b52112c2fa45a99b5216a468f45f588920b9c69845a9889e0b9c782457b83a253ca1a1c26f1b450afe161831d02fa53c4432424f90aa1d620a7c0ef029d093629d816d80764daa0a7c5f90835021604180851c3200ec29d814f0eea1f3c717886319fe112c714414f840e07f41168dce810b020c16c80851992331465b803b0a764dac3ba874301ce053c087844b19b9053e0b98cdc810b020c16c824d1a0600dc7008c6d040e0bd41a18e5d0a6a4dac3b687750ee61dc43b793410f2e1d0c419871d010a36c4686850f0a3e374c31c822d0cae19c472b854f0af502163da80e7040e0d8418b859902da0b0c15f824f04a61a9435085f505f20a041458289010a20a46ae81ab039a053a1a1cd030d36397401b8c6d0a6a4dac3b687730ee24d043cb87b5106605b46d88edb1a1905b6073820706c20c5c2cc824f04a60b0c1a28347057e16a41458289010a17d42fb870902da0be4421424d85ea093467d834318ce112c7074c6799f6081c0d981bb06de383c0c8817314660a046e54343807614ec9b587750f9e350c1c6424d807614ec9b5877110661db43cb93411b52319c1268cf11a1a34ac2c9850f0a3e33d42d793730d3634943388638849b0c5c1a1824f049a141c69dc00b05850d0e69d8206829f0c5c3da834303ae1bfc1bc87c30f7606ac41380ed010a1a040a74c67807614ec9b5877110661dcc3da87750e861db43cb9341040e0dac073844b1a860c5c15f82c305f2141c12782811e02319c6a786a51aba041c1a181d71ad3523c1bc4d5d86d6042c1a089ca9a9f0d1c08389ce9a8700ec29d936b0ee220cc6a18d0d0b26143c28f8d4f1dde19cc686850f0a2e35747478f0a9abb0edc75f4d4f8b5e1a6c31c86730ce237a49b98ee89a87112c6df4d3b850233d2674c03b1b0d32ee2cc85ae99331c1432e837917a31f1442d408385b2352465d80831931293e5e88bd30982293a64ccd471a86326467482ed1af214dc2f98d691a9e34ec6868d750b263c426abc82b1069353e1768d791ad217cc29b8d471aae000c6a795de9aaf0c5c2f982c30f2e211430b8d4f8d5235d264ccd430202326417a476985861e7c3b44c99993210ec2228d5d1ac619cc24e84791a9e355aaf8c20706c20a141438842a9af1c141bc4b1b86822c6a64cc0e71a8e35d42998c9881070b646a480831a85319e34d85ae8107535c1b582e505ce33a46bc80e7007217cc0418c6710961d0c08781652be20d7a633c53700720dac30b869b06be05943c7c10f0e821f341c640838be614dc01c833906f632ec633820704de35d469d8d3f0b320a0404193270f1e1f441c6478f81ce081c1b087450f1e1e7c02a810f021a093c1608149039a049cafd40838072020aafdc7290eaa05f2af8cd790be614dc01c869b2bbf185c041d5df109501560f4808300aa003aa6bc2e505ce33a42278d78a6bf03dc08f4d69889235a298ac50f0a3e18e276dc5930b5d3a7e252841a9cdf076ca6b4d4f8762353a643c2130a0a0b0216ccc8705a60b6416b8d78993300e41c687d10e8a043c0b98d6885b3321c1698d49193232ec16c95f119d2574c6ae8e9f1aea36cc76d42d99aea147c6868d3b0b32574c6ae84430be239bc67482d91a8e3c463548617108e20cc4174e6faba6357422185f11cde212c30b86a91db70b446a34eb984062b2274fce6f10953a161368da29baf1de410a4d138c2a507c0874c99990e326429b82d31a91326664382d705a635e2643cc870a7614e464c4c879bae0b5464382071a263a7c75c8e85045a37ca742c03b1d093ae616b8f109d3f3a7c32b803b2ba6081c75c844f26b61f443e68777105607f430a822d0be2379275cc03b2ba6081c75c838d0fa21ddc16b81fd045a37ea75cc4451d9619bc76d4e9faba63a7c222844f05ae3b6a65ec03b19793aae1c693630b553a7e1b68313007608ac65e4d13aba6344c16b8d31088633d401d8207045a32f2747c6f10dbe17a42c44e8583fa1dd4737c7cf26b539a6121836d1c9319ec1894dd785aa321cae982071c92340c01b8c991bae07f4721c22d1ba5375e2f8844701d21db43ba87730fda1d0c415841926b2043430a8617039a370e37c934e9b6f17747214db3888e17c49af4d0d86d60dbc99b4cbd997a07f2643c2d5190e36cc1db8d0c9b67321c01d8207045e07fcae98db3076e3aaa6d9c7750f9e11141c64cbdabbe1dd2643c207045e07ec6438e5c995b36c464ec2811ba5321e3b9882b190e326616b8e62990f574c72485f105a20b5470c8d03088e4c52641c59910e1082604084a5078d081e6438c83040e32f464c8cad1b4232741048599076a36ca104cc830bb208242978d7e993b32646568da11b6e166464e4cad8412320c2978207197a32b47378e690bb2165c6bfc1fb1adf4e042d54cad99060ed47478597193b320c104852f03f61dc441993731bbd32666418209040e08ac11995a51909) (ReplayFast.packedGroup 6 0x141cb08472181821c8475482011962324402a8507006a14b421e8daa8e4308040608cb1192200d402a852d087a0e343e487ed0e42371416a8e169b8b141c06082011962324421e803500aa14b46d5d6130719363620180bd292532466488e409ae71394273854f0a9a36341d78e3a9923399cb0c8e4d087e02046d58e3b192233f46c681e900b20b547018d7300660ba46a64dab89ca139c1d48061192135ce1bf872101de02fa658ce510182080402a852d006a32c41c687d10eee35cc1748d67045e07fa6b9cd9f1a5333f46544d0b89ca139c6cf83af1cf533f601f8ce384724fca658c4491df131d627284e71b560ebc74647af89ca138c9c342018f5e08043b0487180c24f7a3a0c4e109ca127a100c4611dcd0306060805504021d043b047af9d1e3b9a3b0c09d07b51d062a195ac840341ac6918d0b1a2e34bc294859704121f4c418845c818301540608d231a16020421d87410fda0bac675852f006608043ba87310f9e028c1c681751a0e340422c82db1a2e1c8467e47418eda08041758cea840314bc1004721894a053a22ed37319f105b6356933e81831174232843b00aa03041798d4d1ada35846aa852d006a0e3425287c90fda053c1708d448183015421d846508c63944019852f071a14bc3e8877702d9015602a93e51dda1384272862f093d015678a86ef0dca1b7427084e300aa396c0608eed1dfe4f942298ed71d7a0f5c7518f0f0d72178c25286a72ad23152060c0551cb63c546588eed2c163a0c67184e109ca06d40de84e309ce126422984611dfe3b5c694818f02e2030475184a514be0e6453840c189c2139424c84611a52114c76b8eff2bbe3714787859910e102fe3f8872080ab3c5402a843b0181015602a8039007634a41748d7280ab3c5429b838d0f9a20ac02a85f1017e18520b4d4050cc102fe27084e50cae529202ac0bf1e2a14dc1c687cd10561f243cb87d10e8231d427284d709c63b5c1c493ad1c26015469496191dd901562f987450a6e0dec41080e70c2e18540e6814b0bee0b0c16084c7094e0cfc093880510121e8c3d787612ace0154a5840bf9e2a14dc1c687cd10561f443a287c90f2e0dec3a08c7509ca138cb0a8ed707124eb470981ed0be63bfc77696191a5220840738615039a05a416080bf099a185a05fc4e109ca135c27184e7188630640979577017e1ff43a9561988ae10cab0bc5f30c2d585678a8537071a1f243f685f1083603a4694814f05aa384ab09c7cd1056584627084e50c2a195c24f53b580c24ed2060c44f08860304694560f88b241aab06c6730935582e27284e71e45582639187ccabfb116c21955fb88a60e52af8c4e109c629bc61c84c11879577e27184e72bab026c2d283d4993b00e464e935aab7f006c05953e59dda3a3e27084e5093103062198ed6817f02fc06087189c5b0ad49f247418e823bfc27084e31d1e280c0da81bd1c5a0bb40c84e2d85ce1d024f9d4a30d5d1d063a08d291e2a3bfc27084e31d1e280c08d82e5086638b476b86ab087e27ca3a0cf151dfe13842718e8f140605940da81bd020211340c882d105c6384c6b980e70be600dc29c810b0e7e1d043a187970ee6212c16081fd0c2a0bdc11595d4aac313942718ccea9e7139427184e7074e0ea428b801b07a9507ea0f86169d1f1b9436e86bf05ce1ae2501ce8f140627dc26689fc940713042638a02a94b127c776548f86b61af264ecc9d0fa10a3e061828ea7cb1c242db81db080a21069f283788e5f21042f0471f8e5e1c7aa25c6ef0dba17aa9f2d44b0f814edea5186b0a70f03dc21c443389ca138c219506b8bfe4f92219c0f70865333e1c493ac997f333c1d78cbe9e4701841d44d6982521c146b44f1194de29a625f8a689e171a5c0b0833493970d0419f89ca9e031bfc34094a49dd3165c755c5331d5517de2fb868305853b6e26c84c90c1e13b4a02865c9d7f0d3c8354e8f933255844cd4e5388b20e52721c70f270d043607385f3021a4edc1614e29862a099a707c059042936fe2c5858d0b8e4eca6cec67b0b19361e2ad8cdc9af34d4ca18487190e220d441585f1264d35d63538d5d89fa20e43bb94308fff1c4c3ff867c9a9f4ddc6ce4d438d5629ba698c0d31f3534ae0b7935326d534961ae827c9a3f1a6c27e4d0d84ee09f41a5826899f7128467d87130de933fe27e85ab0c1e56fa67dc4a10c961262678c0810b2e0f1266ec305044d32de34686ba8b5316a40fe4c9d8e8a0432643c6330d75319e04c809b06691f8632a95628f674dac1a387b30ee11a960198f228d4703bc1618c9d26d51a8601b831701ce094c3c593410f3a1db416184ff26d516d611681fc8b531f843b74343807614ec1c642bf8586208419f8616810b020c15f834301090d865e8865c868710ec6d442bf810a10ec04182d9040e38046648d030b520be417d86a518ce3974350803705b238040738cc9068636c49b587750e86043c08681cd0ee21e543b9882b0eda1e5c2cc833918da081c0f4836106de17cc1618617264e0c7418f86a3057e05f46e995f1120a1d5411685b5056d319e29c86a08d4b340c01b86a526d614d472e46a59c32380468180e7006e1a922d4c2071c8600dc2d48e1903f2039c352c43b0eea1d0c08781731ca516a601b80e7040e319c6434085810a16a43528d02995b0b0464ec7970ed9)))) (q (q (ReplayFast.packedGroup 6 0x3a7e32a95289d2b15542ab86f49d1b1db40fc4e898c7e0c02741c2551e1539de047808b053939ce0ab84b69cdb078427a4e678812100460c4e618382070c0d781b727c6396e02180709c9b1ba43718609280d146e28d85130b11391e03483a89c833f541d88fc89c7706dc0d7818e885f0074099842e98431024200840b184116762ce83d49c53090c03b4e138aba0eaa703c06503912f7e2008bde9c0b3fb479480d31f253766224844f21c136ae6ec8dab1f8a0ed47e64e03847a01da6eccdab1f8537261868311044537061d983b7227d36d66da83b307624bda6dad2cb076e4b026d7c54f042936ae6d58ff107663f4a6d5c3b707623f626cdc207045a32126cbc1d7027d364e0f883850aca4e6a6c7d563027211542454d85901a1fba625c4d909ba312a6b9c0bd0f861cec06f4d6d8b9614926b0c3cb1aab545c27b81ad036212e437187829aa7180431c4d45811e099a69ec6db0dc61ae2695c6ef0dba17a2691c14b1a23074c0be4d0183a2530a67cc8230f8a4e3a679cea92bbe372265fc5f3058132e638181d929ce55da24dc49b194a104a64bc0e91d3d14160b884fb806e4d4c0fe449b893613ec2824c819e2229aa63ac413076a365a3a0c23d00e91cce0f3884f27722172282c413076a391a24dc3b308273204b058e732c16126c20982eb1aa5104eb0585051c3a376468085170a5e104c1198cbf03f61ccc3b88e6d10664dbc744450585ce126a209d60b0936340428c85690a5e104c28280371a5610ec8358c97088a32e471d450589ca138c07180e90872325a24dcd010a3631d4282960b0935141627284e30be217cc64b93ad19e5126e2828d5303ce363c02f8c750a56340428e851b0a32145c24d856919f21d0406087db1a2232fc01f87af0e66325c73683810ed6166c6da808f005a03d46918cf28e8314146a98c75006e363c2958dd9046607f43b9882b1a16338c3a08e3b0cae113c30a4cf99b1e14ac3b6884519f200dc0fe8ce31c76113c69ac5790c29342602080749a0334246808cf29a4707b46914d2f8f2e07b43b582c30b2638a2691d5df1cda0dfc0fd876d0ed6165c7444d09a76a363c6758d090a0a354a684ccf91b1e08e402f84e509c614bc01b8dd9046607f43b687971a1217bc2fc8c970872005403a4d1795ce0ff45674d118466376267ccd8f0ad233f43ed4cf389ca139c67c449b8a9a153c2a5849b1ae633cc6c78c8119c7010c6714cb99a1613ee22f960c893715342a7849b09f610ec227844518ea41ac64b44fb8a9a153c68584fb18ea19cc65c4d0985ee0c1470280e7058132e62a6854f0e82342a27dc49b007215342a7854b09ca139c27d8cb9074e3204282d3f51b1d126e2a6854f1a1615a40e387db1972586424d803b192e31d422184fb89f614142b6856f2b61341ead781fc9a03582c6c7823900be337267cce05075e361264bc4e509ce366c1d78e76990313942738c97075e3202679c4e509ce0e9a65fc4e509ce32fa675c23927cd32e627284e71a2132460f5828110b9320e0478264893719cc24d4c05980a132460f449b88c6126a63cc05f2ab11cce27184e701220f52390cf191e121ab471a41c785d2348c69782eb1a6a1a9c37286dd0d72071c69780550dde1b7467c85e50bb62d3a22ecd931511071e6918d2f018232e402a86ef0dca071c36e827104da340435f8cf9053a179435685db05c32ffc1548b9c8413317c1fe8c28829f05d405140c1829e34742098ceb0182577c6798d0900aa348c17082091a6a320c6838547072a31e2104c0551a12053c06095df19e6347417082091a0e56ac63c42e19a461664648852908760b8469a845508be345c683838127961f2c419845c85c316640f58c830d4e341c2298d17070235520a7cd09082603041748d6700aa577c69e8d6d029e1c846a6414f8b3201fc294837b006a320c6be8d672c32358421e93cb0f921f443e587ed0e6620cc17080a30b5e3514263814e9aab17c49ba4c8386f6112464193632795293e18b8a4e9a13015468480c09a9f0c5c3558a4e8827030402a84131a1334246974d398822301a684d4f31d120ecc77987211cc1104e69c841319f1082610483b31a11104e6aa80c12bbe34e402a81f7013a1bbc36e85e504ee104c6f396191bd9104e0f3852f082653cc6ec44138b3215346f1838109ca138c2ec8d4f167e104c5a14d9398b2130462f4d558182577c6d78d398182577c0fb809d04ee1bbc36e85e500aa20543b888330a5e34e427084e30bb64dcc27e8b471686166425f8dc09a73034c761481580662052688c54f0a9a34e41d78d5299df077c385837927265062060c0c10fb5324627284e70a9e153467783af1a111f6e02a8d11076a3424104d60b18f1080600a879a8183030410082090fb6324439095fd0dba1bac33e84e109c6139c76784a518a630741fe8eb2992308246488055196332a4b058e7b194b0ed47594c918cae13842728461092d1f6e74d872188c23a3a104c20101820154658961919220dec29680350e42082474a8ea9087a17c41c687c90fb61dac0f381ed1aaa0b7470347db89ca139c2a7854d1b260ebc736420980aa14b46528035087a08243ed838c994b0154b0c8ca52c160ecc73b4721840203046588c91006a015429696190e423b7c224838d0f9a20ac6d54dc58e8e050a6d5d6191dbe) (ReplayFast.packedGroup 6 0x3d6a9fac20522422a6c878833927ea2d342bc8f5ea7eb0c3458889b303ae049c7af814304621d1c3a587a10f7e0c0c3638374830b061405953f1a6c6218a3c3c78704291f561cc944308ee1fe43ea4a97aace56841ba4a93952e2a4a965d4a109e1448687890752242090c7b085dd1ead448687890750b1e19ec890915ea4b3075ca4851218bba453a83ad0752242459254bc399152d41d62ed9074a34b075c88f518f811e0a628c6d42909e1461e1cc8476a3070ad44d6518183be447a8bfc579153544b6a0c9129a7261f1a88fc70b29961f1a87ec2b5165143e601180b2a1e30b8c1024b19839a54ba2a2c2ad056a2bda102cb19040a43c20b4c16909e1081610290f9164e151429e912921fa18cc5a750fd8dc61a6c1a094b129e628a287cc2050a8a14f489042058dc61b6c35d820521fa43e488f8b4f0d52459c1218f62a23f1b8c36d86bb040a43f488f86a92259458e31f8660a25b0ad459551218bba454a88fc5dd22ad43e687c8b4f0d5201dc7b150f98bba43e43549156a1fb081437186db0d7644a487e912ca23b01849ee50fda1fa090c7a850fda1fa43e45a750fd8d4e449a87bc403165d0ac615982b51521081637186db0d7608141584c67a80a13c2158c5410dc643dc88e8c6705622d3ca58834121f94476945911d169e1a9c941511d8bba49ca87cc2b3153d43de2a08b271656177493986a925ed43c658c90f10a7a15148b250f1963243c4102916521eb090c7b050f1963243c487a91650b1e19ec8af50f58dc61b6c35d8541262643d45a794b105a6530a87ac54118ce0ac459586ab261943c69448541225541d62ef91549dd3447454d4a8f95222a7c19e8a8e99bb559c31f87a12909319e3718a9f18ce2a3c66e8a9f18ce2a3c0aa940c98cf0cf45484b19a3062c641028c670bbe1b8c36d8ee90a860e3c35d8b37169e408489686ad22c53ba62ef85690a92537c774507380c20eaa633c5df040a1b8c36d8c670a860e3c35d9169166e2d3c810c60f06222d32633c5df040a44ac2b494e69633460c2ef86e30db62c646339021153608c483985430d762d3c3548f6319c643da839c5df0ad2143c2a4863329760edc87850218bbe143454d823121de3d4481093f128ee43e413f85992b9620c49a0885d22420f5c774c3b7223d319e2ef86e30db6151c2a286bb18ce2a6ca588b4f0462522435483b7231d319e17485450a8e177c2878a9b046241d4839917f230e00e4227935b1dd21f2c8c0883305a6572c633859927aa45b283ac6e30db6151435d8b4f0a8a4fd49654b198bbe41d489586e30db62a6c11890f529822c6431386baa0eb177c83a9258a2fb4f541ee50758dc61b6c2a286bb05d2151c54d94b104620c54a4491a5231a41d49ad82d30f9245f43cb94f78be6039c16154898a1e522292cc547076e4962a79c15505ae0ccaa73c54929bf18cc37194b1169e0b5ca61cb2706660d040aa8a28a97752c416b94baa7e3143c28693f0a23b15cc54e50fd9452055466ec2d306652c66287850d1ec2017ca3b8cdd052a52ec88e90fd062e2c5c2ba8b18a983143c2868f6100be51dc66e82952976447487e94b1062e0ac458a54bd821e529600580a2a9130b4ca5d5021a25640847a8947704fe0a5487c85991d521e14ae5544781ce32faa06ca9f294a282a965cfc10d4e3eea8c1d1832596321ca0685db169e1aa4356944722a15216428865ca88f151411e8ff4a81b455411e8ff2a597448c11e8fb4a3075034965918298cf1b8c6338331066609940b085d30b394fc614a822500360992965c50f0dc61b6ca449485259652ec9f886bb0a8615141ee915522324f542ed944721f54b2e37186ef0db60c1496582d31ead52ee371833106660a54a5ac09704c9522654d85db22aa151c1f153f18a1e521c9f8948529120a541315489a912176ca58cb4f162e0cf45935489a48e473c18b9489162d5036a069183990e460aa52c341152152560d68332a3074fc4118919b21e6460c2ed8545169e1aa48ce4c878dc61b6c643540d8ad2143c286940d044a1754a3b806300d60fd41eb8daaa81b14343718295281a0cc419a954d19ba023400880b2a81b5034023803d1ead52262ed82b12bea491aa42c6e30dde1b6c93a8fb50bb64b2c186857916995036a438295290a5032a43c5110a1a0c1466e801d059d52169f98f791fe63e842ed9447862e2c5aa06d3f31f694fc6a068a909ae7102c6b94d7f8a6a35fa351c5f90d4535e60198d78a7cf5674a8453e5a7a2565a9e5c1d929bd4ed60ea9494a75b076ca42536f8a6a4dba76dc6f91db51fa620087e8a70f1bf49f8537383aa53829a9c1db290d4cee2049498a597569499d4d238982348a960c03303f944fe01b81fc992f110464b4e4386d6390a897c035071941ae294936e99db0da46764fd9898255b27e9c35129693f0e0ed94bc9e530774a444f1983aa511a276c4d909d9363e32a8d8e9ca7150c72946a580761a9278ac33f2b053c4622b95bc9e1f1a34abf4f0b83a25302784c1e129ed36960e994ba86f70dec9e5485d83d62172427c1e7109d31d663a8da49dff15342a791909ddb3bb477f893d067622ba77fc33d06822282776c92f12a60cfc4514ee7876a0edc8974ed7876a450275ec8d9054622c2759c0170032501a674c53b089633a2754c07f0b320942751c5cd04c1)) (q (ReplayFast.packedGroup 6 0x58d45a7861b291d13ae2658107285213aa65cc5c9168e2cdc47588ef27a212844d985d30b9243dc5a681dd0e0613c440d88550dd2599465c8b3eaccb5994b1650fdacae0c4487e5597884a39ca318c6311a7943f68c190fd0e0215ccb2b830b2b2d599e0aa8ebeaca7594c9a1466390aa198c305955caccb086409c93550c0e0c22b31c4912cb9598637186e908421894304565f808a047a3bdc77b05855976210965b8912121409b83aaacb30e241c284848bef17dc30b487f90fa21fc29248e791ca239c29256578b920ac2b2ac03d00e9198e322812f0dc61ba43fe87a30cc532e60948cb92aba111c8c656538c7a59463fc88510cc1593e3f0838908424f42b26c421094145fe2b9917eac974cac245466388ea546c20782b90c11197e33186c70cbd58feb1f8b78960b0aa45825649867a1a0cb23c60f0d614e769ce84eaac27122cb098484ac8b024c1325643a32a0a048e452e9a5d24a441d992baac83030ca4ec12f293958fe5bb860f16dd58f60949258a93b0e64322949cac6b049ca4c4f71846608b47b854998dfa52629c3c3412ab14a3e229848ca3330d045134db59b6a4ac41da928ea1e743cc8a9822d233143ce119823121e53b6e0ec8edb0c1e1b349c34205ac6a08142c285e695f32c741548af8ac772c1c1548b2a935726ac15489ac96032c941548b008e3f1c7c0515639abde1972b1bc70309e158d610285c9151b2a3415782a515ed58ce09c8308ac63041c79f51d1a3a20a048ce562fa5ee08cc8ab518f825e11d22e6d18f0b9958b658890f72ab62d329ced39d1a2158ae03083f4ac530ec489c5627824e1c04aad955f0bbe58963a7885922c5588e37e84c92865588616282f4ac3f06b425b549da93a0faab0ec1272321586e6e09152ac3304a49a1937da6fa050ab0ac4cd068244b2b09c133086d44c66da92989b833704898534382524d0ab06c2c51d7d582e16295bd1d7d56fe7f882331ead56f60db8308ab4b049c74455a1897212cc0ad93e08f4f1c0c3d354c1824e559c0ea9532a6870e64964c63d08ed1e9e0ec87a6a57f1c1c2785297824e04fa6ebc5731bad47362a287e687fb0ff48c0519b935e53044db51918e1652628c4c6db09ed45761ff84071659412e31f8127269940a69a48142a043128420f849e9dff404c3998f489cc31c0c67fc143042b4d2432e42138ef2383a102c205056256f410a821296070a048cd4215842a174c3f3cb0305522c9a352cf2f01a63fca109c205056256f410a82130a7e14f45978243040a0ac4ade8215080208ac2938ff30d4a07f43ba87710f9e20cc7fa8fc510c6408427e471d8b2e35fa109c205056256f43f38215165e100405e850f0a1a175413f822b0a4e4a5c839823920524b043b687710ede4d043bc88330e3a473429384011dfe16cc37489b304260ecc1cc915d23122cfc8ca85431cc24674246845319fe2cda109c401017a464410983eaa05308ac825905520522c9c1d9915d03b641243bc80d90a861db439b89b320b2213c3a58140a52f09fc158822b040a07dc2938245052a56fc960876d1ef24d0475447e7842a2cbc200850f0a1a175413f822b252d084e10987e7257b1d2c9b952978a1a4bd482b8ff3102a41cc3b692bf0ef20ecc8ae929719c6466a8e6c50f0a1a1754839827f257a3aa48e682951c1e46626ebc70126850e6e01d81fc842b58341cd850d2b4215142e990730456149c6eb92c10eda1de42ed85450ba6102cb05827f0456085495e4dd78bb6102c82a4215842a56921cdd5a104861434ad085450ba641cc293839a9b17375c3b6439b8a8a174cb05822b1b160e6a1cec01d00e10e6e11c854504fe08ac1cd8573062243f21cdd2c9234608561ce839b042958463078662ab435684b06c53f07c556860fb95a0ac170ad458e435586aa1afaae7d5cf0ee157f60ee84f12beb4cbc06c4e0f8aa6383aadec2b12b7a2c9c1548b03013a56fe2e98b2f164e26cc20080bd03b6036439b874b26e65222ad0d5a1048956f61588311061656c687e91830ae61c04acbd34b2b2d568618890fd04165682ad2c31121fa56862b987010616460c9a19597856a2c22ac1c1d12aff0d04432556d90061ef26c5c7791b1554d60a5947f2a6944a659b81071365066633d858e83031b8c36d86be82ff05fc0cc8180833744a46d24145891e50ba0a0c14503360502ab4c1a102f551de2278da885630ac4a3b55638756032414c55598e0a4962aa6c3110941457602c8dae9daf453c76b915c830b02340c2552f80ba1232a94c70302d15426211802ca9e7058419b54e780d608927a6cf4d04623d7a9a5c63f26964dca8c7c0c5231d2a5e38281d7152d537e382863f03ae530e1ba8bd10cc12eae0948127175516762ce83d8a98318fc76d531fa0064c7c7e4448180d212041d654bb883e119aa58d2f70bb64be2890c5db252d43c689090f0a9434ba42ed92eaa92342ec6ec90e8a243177c2ee90e6a1e343442ed90ce840b448410290f106722c9c1888b4d13661c140eb83750f7e1d2c0a1812729130c2c58850f180ee43c2a42c63f024e210aa3bca9b055e2c9a88fc1d707fa447aa21c703281b076427853f5802256fa878d12121e2081419c8b2727ea0c441858b4d162226cc382863f03ae0dd43df87a310aa559c10582450ad219829fad121164e43c49fa858f0cf6) (q (ReplayFast.packedGroup 6 0x7ca03842b0b3903e64c3808703c602a405786e92cb2155437886ef2cda162428a932b2c9612241d183f101f1464e31f94c2930f090c4c3511f81ee119a5cfd3410ef22e7c7bd96871ed92e7e8c992b5192247025bec5991afd261e04382032d32021c10189870b8e59f424f85e70baa0f5c5cf826f093e08ec17282e7223e10245ef840105522df288fd14f2c86472496790cb0e664bb25cfc0a9040609d40f98e410dc61ba42c285d5070601243cd94070c4a0b2417a845b0c11261e04389872cfe127c7ea950515fb080c1224987893e261c04382032cf6091403585d4930f59b424f85d507da0f624a4ca372b362e7a455cbe3181630acb1c8a648ea705249ce469f8ea622a4455869e8ea7171c3a98afd0d3e04844a49387130d1d4e4a3898506821d4a5fdc6f917f51d4eaac8127124e447c48f469fa6562bf20b5d68b2d1e049c0b58bf715024e1c62f416b824e18fc1b384d903b2557c73087470e961e84413881b2ace50cc34f8bff15122e74aac828502d61d4ab4ec2032d370d5c13e569984ee09f41a592cb9b320f7a1ddd2cb07755a5e2ee930cad2b00ec01b90b6ad2726244a782ab12292eee382837494ab29545dd833f17f55a4693a85db24e55a3e5d18bb7148258545d8568dad1a177c2ed8ff2ad1b3fc42ee900ead171c0c3828bf6aca318f4b289576a9871c14a6156898dc609bc1998e40ad0f0a0470754a1884612227eacfed20060ed47ea5309a942177c2ee9308ad0b077c0e981d913295a0e66784689c83167c13445d59c823fb2010c6e30db6080c1ac85d504ea321c35d81f30c3a188cb3d802109d55a0629e861cacff14fc30e567d8aba0e9ab3dc203048a0c2cb2b45d584060d642ea859f04e959e65ff8a57067e2ef2b3bc3590c464feab25d6592c95248e38283750f7e21548b186610c7a248a8e8c60f23a159d624f8afd8dd2123457e8389280d59ce2a79192ace327640e68a54acdf07cc0f782768bab1754b36855f048959b637886e30dde1b6c74a861d0a1e1752b35cbef17c652745d256578de21b8c37786db2cad0236046808b039159a602480b2accb01941d5565d8b3e0992b2bc5630451593e1649660ac9b008c08f563b83720cdaa79c1f303ea2514a79892eab3758e45c4486190c2566aaf7c30b16a52c865908746aa7704841845395893a13ca898c63d025243f6af786609b6b1be40e681071adb183cb164b2189be568a57ed0fd09192be60238078840b07cc0f881f52a75021e04383110409021e0438a8c91bb15542c548d3a80e1f9e00f83aa8cc736d4898462188561822102c205010e26aa1f4c1d1068221945e882b6840b021c5828af9040a52a41f442058fce0fa404382050dc61b6c54688ef039a237431a86210d7a1c14469833906ea198c3df48dd810e2a34102963b0df223740e686f906820dd43df88d3010e198e18582a90f462bcc09386631d1235b457e48dd839a171c57b88d911ba2c741b4940701864e542e38b1d09be0c2c5908b09024e1d4a9cac14702964e54591462191b223743109406a91f04a49c34cb9868249623f3d64d07d2171c04387e711de041c65c964f291e234a3bec1cd0efa0dd2469c08711a60aa4468564f839a2bdc58e8b0906d2030c26f8127027e1d1c3d087291d12051c0a482b91d7e2c52469c087040a501c15488d2ac9b021c4778087039a2a34185963b0df21f9c083860f2c7258b458447e7963e0aa457d43e987d2021c3f35639820e075c1a084cf10ca1df63df87c30e961d743be562d824e18fcb1c5569867a44b2a72c1af091152d631a86bca91f188c69e5489866252d41995429ac2a288a310c6211a7943f6b26848a95f3021c5828af913552c165828b2895f3021c58083e90fce171c57c8403197243f4154955b161143f60ec963710361d2c9b98af296431e8c46c88dd1612501c09386631d122c846b6c2b92cc132e6043830b151923be50f82a9143523b60db85ec91d3041cb1c47e982aa0d343eac2c506651e56a02865e8f031b8c36d86bc8efb55a409f461d8aaa16222a2c5730cbd13ae2e78d6c87d31514043c5c921fa0814b2b80871366172447588ef27a2174c59785d10db61ba41f48b470efa2d3424a861d09d619f459f830f0ad204a4588864508021f523bec5c907d22d1c2e98b2f11d623bc9e8877d167e1dfe0ea96188efb174c2e886e9091e59721f4c5c903aa23ac47793d10ba62cbc2e885b321ee0fa42758b3f025202f41cc87e907d611dc3f286c729c913ae374966287d317242e990f703aa23ac47793d1169a1c0cb1b881b07d22cfc185866316210fa62e985c9165e43dc05e85b303aa2d34b1b88170fca0fac1cb88eb2c9e58b2043c5c921fa2cdc275808706371b6c279430194520d045a742b78df2183c32e40878ba6172487e8b2f017a595c2d989b3010e124c59f8401293a522210ac4012939021e2e490fd169a07542e985c921fa2cbc05e84df11da23a4b2b822b04fe16cc200821506162c441b3863f024e4dcc3a3874d0f421f94394932d06060c041f583e9010e0364707805901da1e043bf877d0e4a1ed43ca80a1056e1c14aac882706360d1a10ac6f90c1e0c2c588863f042a4dca275c5c921fa26cc87e85c9168e2cdc10296571972174c87b830f162243f42e481dd024e13ac514820511d623bc9e886e30db6) (ReplayFast.packedGroup 6 0x4dec7a75387a7f2111c22791f8a6f708bc7b252cf90564afe2f88616a56b3e247c783b11f154a3e55c833b1429482e7c78f97076e3e22903c309062547fe7cb8f8b07663e228fac6330c46501a7bfc31305a258ca7bbcf771efe0edc7bc51df9f7a3ebc1db8fb4a3a30a54b2e51918b2e46b286bc2d70d75220e3038882a05300dc79d4f838a6a07f27b9c533275d3ace91691b1245e48ac8189207221e42448ef852903d61664018837d0a9a533c9b54b8f9d662e3c8ff83b124153ace8fb920507664872643c4790931266e4cd8c868ea7074c3a94e6189424a3c24f4c87ad0a59c232fc7050cbe0de25a9cb5314511cbe95f85730e5d2fee2b985e097af435c22190b8974348ac90c83b723f52e7e384837897334e448474b8f876a0edc8fa4b7fa9964e3a5afc0f5023d2d5e0ef870b09e24e4ca2a4b5386762c5a590c6cd0649266eb4281d703a2266a58ccb19067a0d045244b1997a60cec54249d58942108c24f446b81fa11aa19ac25502aa0d4419a49d386b20954164940a938f1a040a584c7094d27160eb81d1133d26fe12a834b04e925466d2937b295d0b86170833d06822932170ca8b06762f5a0e5c2e1056a072a4a4c203125b0d6413e465f97a2197a491c071048924860f981ef04e500664908087040600641ef8d9904ed2486043820300320d2c13e4917825240a4aae48d382360652455c4cf28b9218637c93968fc3040409f431b90c252ba0b5c20304f903e63828bfa80330064043816902d62e348ac80f9130e102c17086f90616009c093863f03aa412c0a187470e9e1fe442c82b706361f842478b71076a11da448c5df0bba4c4a07cc0870162021c0b480f8911357b43f0c7e117cd03e68ac809d130e0c2c07c47e185522e1a07cc027024e075407c93730ae61d3499680d901762dd451a938717390e0e1a5833482d705ac00cc0190bcd05ae04380b1061616cc043838302d6261c3f08027804e0ad496747e18c7e049c1ac81d90f02182c730416b930e0c2c27487e12ab610340b547e1804e0ad4b474383938a0c2c043915907061f8444485c7013a2242277d5f509dd2246a9381d9081203649968891103a55f2448cc012c6a2e92444c6e32cee030ca03488381fa10da013c02717450ff6413869d0cb108561568a3083972ffc1568b7882d31b8c36d83590d7d03e607c8b9f055a4ad207cc2b505521c149a58b5a81870d64643402b807a01c2013c2ad16a5006604380b1003100860ee8703081205a200cc0210b8e03e411d82430ad2027404385b30032030c2478027067209bc185834b05ca0d64173802b042a072c4e889bb13a6277c20091d08397076c0e5421583aa072c10a88830c1e197c42c874f07fa3e0c1408f729107296c5f284012c6108565d08bb917d62f64444863f0df22c820e5c70505522eeca6187bf0c7e21545af961116a900ae4e281cb14b22e946008be9020e049c2678b18804f006407c80c3091e00842e18585047e15a404386e904ea07cc99b830b042a009c759940707120e140158f0f091a047c31c812105ea0ae444181d502861d1c3a787a110b2569432f892d0c1e2482013c5c3266e023c36d802691134dcc5d043fda6e62d4a10ac1f3138a0854a03838392a20aa448b421583aa171ca9385c3266e023c04386e32cee0b24455968909be051c0e58a5916ee2e945f48369024e041ca9e41cb85522522061c0190042161407c823f048615a404383fd04ea0ce424e85c7010e1b6c2d9830b05a20b941ac82e71122234c0618389070611b2061c43b0b8e1b6c2d98e4d09ee103c22981cb1112248c4e889bb13aa271c061821492470aa44df94c291131b6c27b81cb0b8e248c44484011eae36a47e2488997b622245f249238e0a0aa4a6196510c7e2d5a469d52711a60aa4b35840117c5234ea938b5d16fe08545c748918fc213dc0e589231286221c3bf893e91131be4b2843fd87fa1a7e1c3838307b10ff62c285c3266e023c0f986db280e009e1649689004b06b427b40198042171c2c280f90aaa027404384a1093e006419c830b05a20d64b308025070a234a012c49f07fa0094448888f280d00965cc8eb3004a501c013869e804b009434f43fd8b8e22241fe8883280d0ff644583fd110d22264449675280e04848e49190911347243f0c94f0552245200cc02101f2127c2508585047e027404386e9030209d4047939d07120e1400c87e1091a04848c8869f1107222415488828d3f472434f5191938a2e644a8840923214e762e1933703e61614b279406a59f0aa45ad4021810e02c40104bf9874601b2010c56904864564043830b0042261c5fc82ad05524ad65ff8cb91745472638184092676069cafe40f9810e02c407c4b9f973e2dd24dfc63d137d4706140873281f31b6c27980f899734dcc37c962497f345640438021173e2dd45ad8a35173a1c140938cb8973f0ad4380934b16a52dc65b882ad05522fb25c6d1c1056a2e7a5b8cb71056a2e325cccb9905522fe24e2c9dd055227128e0cbf705522e5a8acd15917fa0aa45cd5159856a45624c3d607130d2e7e1568b72930f276c15489c28b3b165c9ba40f9930e03e4043822b0aaa090c11f85850b8e02bc374965b2cb208ec2ce83d70f36108422d940703e6007c1d58f43173e1db4acc8f5a8b3b021c2e380a90dd2596cb2c85d50756))))) (q (q (q (ReplayFast.packedGroup 6 0x34d626d84dd0be2105223ec5270a1a136c26e847d1a6a0edc1d88caf1dd63a0403095e108f235ec76a4d3588fa143426d84dd1cb20ed471c8c8f1c9e0184af084791c9617c403b8071045600bc01f80411a0a352c22384150fe607fa684cd3503fd11f66848e5f1c9e323c23e87711066102c27e86a71ca911f672f85411a9611f4a188cca88fb397c2a08d4b18da1454289851109ae00f44278d051caa3614725845701ee4d7c9f08187030611f404695009b0b136c26e85f1087e3a2c6c284149d17136c26c86a7087e1342732c061005534ce047802c9a13150429383b11a6639946538e791aca447401d8d091d9a3a2c1c68edd88923b92745c0610a2a144c3e487d10fa61ddc65a8e99109e346c01f80f7079e00b2732c5410a22136c26c8e6518fa325401d8d0919463c4463b844f26b61f344078ea71955342626d84dd1a1139962a08e651d163542684c4430be234244314e8b9d1636a2753c6a709a13a2e2248e7e9ccb150428695e108f239946af8e8b08923b4a745c03b0a1a578423c806110c61f443bb802b19aa59ec427822b27be3452732c0610a4e136c26e8d7b888617c420a87f10f9a0e3401780709a671504293850d09b613747438d7719663bc4af0803b08f23b6422185f1071a3426a1a841499cf022c0488782996b137c26d8597078121c604083c28f3321c469987991cca00e41db83b1196a3c4c77b8e8b0ab20184af084791dba111420b87f10f9a0e3429d8d7b048234223ccccb510e234cc021972119ce3bdc3cc850d0a4e14fc2a38f131af60ed401b8f071d151e6678b84df09b61e6c1eb843b08a63a9c76e859707821e6420b4f0780c2578423c8edd00e61fc420b84411e0d01ce3b981fd045601cab52c171082e37f66c284d2882f136c26e80e9082d202e3e9880a90e321c47328dfd2e3e3c4a6fed7231d4e137c26d8f170b2e0f043e988312d4a37f2b93c3f9181d5c9638b84f2ae4721c473283d719ce5c860698dfc90e332d41db8f1307623a2c1218870ae3f50b477b42c18bf20b02b8ec597078d16d629d85b49e5313341a08f288c9b0db432686f4addf0abc38496eeae2701acb89571b86b61b02b8cc5830afa1492b8bc6db07f15c5638b85c709ee06c41fc57138aca0eaa9dcd3b926d55c46328848aaa6f0ca4a9b570fae1e0a6aad9c5392b65299e1cc8a668c07181430186f4ae1f0314133570da7ba1564b32806b26895c2e2fe85fb0de95c2611c8076ae0f08eca044119855e076c20080de8227044c08c941aae0b044408b941aae071c4c9c446498c92191c292570186f2069c3df96ff8e965bd2b7ec1db28ce4dcab7dc39708ed56160ed9584adf318f43305585ab0a037ab7bc2b5173d55de38b85eaaabf0abcaaf9445271d1ff6094863d0e0a0de43df874b0ffa21546cb9577088e1972964c12925915bd60ea8142ade71c1cb79483b8e1a1ae22f0c701081a5bcc40d881d10aa20ec32c86d10bc15bce0ee840d09e15bc6325848aaddf16e405d9436addb17547ea96eb80925712b73c5170a3e5b9ab74c117015a0652b73c437003a0eaa555d6e115560aa456256e58ac21bd2b71ce950b115b8615a82ad15455b7ea82829f0ba659f2b6ed59d005a506c02f829eadb72b1c15a8aecadb307c415056d783b635cc1bb4bfb8e022fea85fd0bf219d5b5628c8588ada72c7cb68c2b5166d4e469c891fa8fcf14743f356cf8a32599284cd09923fa48d42279092ad9b1014acf56cb874e01961d680650f055b261da8f8aad8f0d7436056c58dc61b5c2f256c38c6a1b02397c701080e1cbab60c1f704f95afe98d91e8ad7b18acb5dc3590d815ae63828b7f83be2dfab5bc6e30dae17a2b5ac5830afa4e6a147c28f29a21fac3c956b38afe16149cd56b189360152b57c71509f15ab62c396ab8e2617aab54c5590b155a9e11d8198ad4b165cae556a38aaa57e2b50c33d141d421e0b88175210d514ea299034a17f42cc1d990beaceb0e14b3a569fa226442c1da9106ad1f2844564833f15692c6619e8a8894ab2c6452a4a8198a2317c2638a809b6714c46d954cf8a76533a07cc70301f15a2e380968aad0f1a2c25c548d8b825232217c64f085d59ee29a92c0ab2f1a3cacb54e78aca539aaa5c6932a951da60f687689b7f139c6df5519aa425462a1bc40b286d048e0938122aa5f0184a975677891a127ab3ac55d0a494fa600a93e8a6f7155429f858aa1e743cc9bd49d393a64f4203ac017003e01d2b38c0611c2549861d883b724c159b60a1944506e159ae0db84b6acbb134440687caaca33dfc24f44af813212bc0b153f996c62dbc19d8a32a70f2a84506833b15452e669c38b9927f14266b28909908924222b28c44d0896480a9bdd10b243a08bc8b9455f8abe088a7a6cf4d26f5593e162940aac874a3c56256358aaa15042c5563185ae0c223bec1070ef9589654891811531581e224838c9a2f345c1ff8407159935a60eb8d68abfb18d431584a09b0702246c14b5396a62c9aafac449087a3ffa7b8c1f303de09d27a6cf711e9957b68a5885d21fd566e18282f4ab3314e491d55278a5e4c4aa67c5330a5a4592a65c52f0a6a14ec957545d8abe0892a19c45726bd3e8e2f885f31f454e769ce8f3b1e82110c7a5539da73a113c2228ffea73b3f442238fc6a72f17647cc5391a45e113c848537b9f2e) (ReplayFast.packedGroup 6 0xee41e5804119ca32ac60a84d918222f6c3cc86d3033e272460b94c30d523c0a655c4dd09be102c6558c1299cb137426c84df07720f2c6908c1112ae0e1c02087991aba125438a8c0328e2297420584cf1826305c69e8ce49abb137426f84d918222f6c369819f182a272460b86ab298534861dc83cb001a1e6426f8d5d1ae2386c24784931392302c6158d21089211343538c771cbd34866ae84df07720f2c70d849312c6123c6058d7107a200343cc84d718e6348476987df0e2e309a70dcd711aba0ee41e583d1001a1e6426f84d709b2257461184910cea301c70d8c730fbe38c67698d218886111c72a942d1a411f7e1c387de9c37137c26c83b9079635746118491180e35c433a895d07a20e1c006879909ae112421f844d18ee31b472587df895a10ac3ef4d719aba0ee41e58041001a1e6477e8d711ad6137c2498d27181535761dc83cb008200343cc84df1aba3bf46b88d2717e935c6020841f1ae23b526b5c4df09b2349c6034d5d877235740208d6a9bab1c3c37a4d6b89b20f2c26f8c9513cd35761dc83cb07a20e1c02084df091e1d245facc9513c11d2600680410f32183c64a874893931c443ecc68b0d711d2626f84d713da222cac387110d1611f40d98d3d0de90ee6020800d0f32137c26d819f19c235746b58dd51aee0ee44f289fb13ae38e430789fd061627248c983390d810ee600684df09b6386c60e8e390e920ee47184749ae2a144e2058c568773136c5fa84df183a01040068799034a067c0d486cb072e0e842898589027e52a43a4874d14fa1d5c3ec96fd0772034c22494f49c73163c2c685592e2938c61858bae9c37010464a4dfd8da6067c0d486cb21f9144e22684470a2639fa6bbc48f09b635da6eacce11ad6123c6ae8041001a1e6426d8d271aef30dc64a89ee9aeb3a041d88e589ae301043cc8d851e1935ae26d84d91aba01046b2c9f709b2136c64a8c529abf10ec2504d5d99c20104006879909b6136424884931866354633d8d269a97136426d8d2d8816314263bc395285a31da693cefd08921134684ce592b5a349a672c7130d725ad42f14cab9dfa32ac2c3807699c301043cc84df09b6135c0cf81a909ba13646078c4308163114a5497150b8e1c5c538839709ee06cc4fa8c95188e12546168107027a1d343ec83b9088611247698603086133563bb967a999718742c4855907f13256369819f03521b2c9a64c898dd20fb4246480d8b8e18723efce950a491d9e009964c88fb155c327852485df30743078c1e80830bbc23e80410f3214ac3b387df08a63b4c7838cab1c0635aa3efc47d0ece00341ca8caa8ecf00343cc8767087611341ca87408ecf1e6429580410bb21a9c6bd880f102220d4425937e88fb1d9c177879900820edc2ec852b1caa36143538e4b199a38fc23e8c8e8ecf0bbc3cc8041076e00341da8e391cfe32546c28c8907290bbe3ef8cd91dca1e6402083b71c9e176429586a7199a0f5c74c4073809a116c3cd4041808201cc1db83b51c723994647407380820bbc1db8ccb1c7e21c43f18777191e0ed471c807319c1134e1da8e3885df0edc3cc80410ece335466583b51c72323c72a84db09b211f47258d350fea1fbc3bb880d09a605d40b88e1b1a0a0bbc670cdd51a9511f603084792bc63c8c28c83cb08fa10e266ac3b71caa113421f8d051c960ed471c8c8f1e221464af14c7d807e531a3b3c0410ecd1f7e0698dea8ecf0edc7274741ab5a31da1e0c80f09a501063cc84db09b23bc43b3804119ca3c0c1e0846108a634b476c81711bfa34d21e0c00d0e8101063b38ef1001a1e6402480410fbe1fc469a8ed908a61e6a020cf0307ae3a9402487671de21e64295800d09be136c1e08507076a1e6c7438cb308c2114c0308d2d1db2325c3fa87ed0eee211468480411aed202e024879a8ecf003421d8741872a32ca393c71509e515be2268d1a8793137c26d80890b360f2223ec01500e101ce030804180821d02006c7990a1a11f429f800d1e1a0ed47438cb31de2578c76c85471aee14fc78685271e0617c426d84d9087e34d43fa87ef0fda1ddc406884509a234243558d2d05ca38c2006c5470a7e00346b8852700e60f5c6708efd0d4e50c43b88833081613f2039cea1196a1f4c4188efd0d4e4cfa006c5470a4e0ed4039880b1b0a3a742f8838109b613742cb8cb50fc61f7c39387770fe2107400680030ece15bc7c18d6a9017151c2868c7d1016335465a87d310624dba66acc9b1d32578c7354ccd8b2e32d499a85a690173a4c65a87d3106241aa071ccb5101635ea039c3b507ae038c0394c8988a639d2039c50d0a8e31f42888527071e0e4c0394c7d98fa35446b295e31abd01ce2ec8ccd19be0f2c03985f3191257842898cd51d9a220c7054c899946220c6444cdf874e41cc6538479194533366668d751cfd01ce0398ca7194611e4218407380c257842898cd519b23b3401993ef00e6346c415932699ab1a9c2ec84791aba3352289ced308f23b92071c3d7076a151c28a85130a4e143426d84dd0be20e4c6c28cdf1ad632ac73f803300c241cc03983cf0fe2038c0164f07887617c469a87f50fda1ddc4228d851a123b942308d209a1300dc6844ef78a06169a071c0e308393a9e00e811e9d170fbcb324dd5902a375223ec47d0f3121c626f84db10e135ee26d84d91d4d)) (q (ReplayFast.packedGroup 6 0x1fbc3ee83c9078621c46dd807b19b25a2464143ef8dd259642e5843b001a584c1d183ef0a861e6c00b967487df00345c884bb09d50ee621d800d09ae1e0c1fc83ef07420e8c3cc8b9109760e1c1dc4b91802e01c46534799870e150c3cd801707710bbe177932287df5c2c2ff85fb03821222177c799001a0fbc2ff86e92cb2172c2e782ef0a491e66006851b8a8612ee29e84839c9e0edc77543ef8dd212ec24242ef8b8e13646b0840b13050036177848309e6003417783ef0906325436c8b9117861c5c3cc84df0a3601062058c08801b0bbc1f78483192a1b645c88bc3001a1e6c00884f5035e122c02083aa97232e44aa04c9585de120c26f84dd178613cc38b840b18252f0e2418d6107dd056e0ad802c8a373b74727448387de0bbc00684df09ba13642418c1112ba257c28d856f1786329c1ca841f190f1944638c68f13ee25d42924bc385de136426f84830a3615bc26e8c1107de0034aab8395194d27de2158bc28a37136426f848309ba304417780410a3627dc5e1c64f2cb5010617780410ab23baa4fbc4d909be120c4af895d07de003434785250a3625d61e884b28a37103c66f44838a360fbc4ba842b083e0e24177800d090615bc3cd83cb002e13ac1f9456f9c9e0ec473c448387de0f2c2b783f712ea0e8428d848307de0e24177800d09ae31c465389f71786321c121858c990f1c4c2c386f500ea1a3a5e1c4d9171a37aa4fbc5c7048623724bac3ef05de0f2c4ba856f0ab25784653497589ba13645e1451b87de0f2c40683ee89771b8c1f684bb091112162438485037e1ba41fc43ef85de1e6400683ef0a36136c26c8c87008225d462989f705de0fbc23449f789b613640808dfd13ed25d628d84db09b20fbc17784dd1886192c2448657087625cc26f8c1912ea1e6476685f11a6a1fbc3f687dd108a325472785370c29325626f84db07224cac03d83cf07863a62643c4db09b230cc7668443088e393cad68d1a98ef5abc32594e4972306bc27a496fa9e20dd2326c71109e50fbe1f7851b85de003426f84db09ba146c27984f50db61c5438b81af0ade16242ac97112e4d15be17780411dd5146e1778425836213d21f7c2ef001a1e6426f84db09ba13646218c19084a0e8c28d80c707de19342b783dd015e2d022b7c4d909b625cc26e8c43071200b421180f7186615bc772464d89b2136c4b984dd18860e2432695090f3519360218ca68a37137c26d84d91832146c3c184dd1886109424183a112e60e241778041001a1e6426b83cd0a4a18147758d4b12de314c38985870dea1934570836f040e2eb41068b9092df136c26c84dd1886108461984d70c1e3154638870f0c05146e26d84d919c1109626c84db09be30641c48425192a0fe2212c4d909b625cc26f8c1909ba310c177800d037e5c4424586e90c9e0fcc1dcc3cd0a490bbe26f84db09ba13641dc82ef0a36310c60c842508f232541f9442587720bbc26f84db09b2146c60c897309ba310c4ba8425008200343cc84d718ee11fc1d08ce50f0606e40d881c508163144684896f190e4e6c6ea496f8876328c4b7879b0092063a68ac713268d25be4b78e4b089e34524b7c44312dd328e21d942d0942161c03b8ca30886323a684c43b1daa110c2238d0899cb136428d82ef09b6338626f8c19192b171c6964c8789b6136453c843b18aa133c7188d2698ef0fcc1fa86e917eb06fc246496f888e341228dc3b905de10944b7851a97870fcc2e3840b189125be21d880d190e25a61f983f50dc6541a406c4b3096a1b8ca88451b884a10ec17783b9008200343cc84df09ba1364608895d12be146c612860f1846192c6b5880d096612d434781b70ab21232406c799001a010426e84d909be0bbc60884250a3630943078c23087635ac4f383b90856137c26c945f1786257c4ae880d14c251b43499719184120362678107034a067c0d4833f289205ea28dc2ef084a0ee4020800d0f321a2c259843b0d1635ac81086750d711096177804109b61364212851b186612446b24665a2c61994ad2451b85de109402084df09b2146c603849113ce3254611451b8772109428d878307e606e423c84b48a370ee421286e30a36107c259451b8dc600341dc82ef084a13644b3896909d610ac259442585de137426c8c2f09ba136417783b909be304426d8c43001a10943c183f301960eb42058559189254542f1442589ba13644b684df1822136c621896f0dc613ac21284b285df137c26e82ef0a3612544068bf51ac2300a5fac51b092a01040068d510f3120361778ce08e931c44672451b85de33841dc8d5505de010426f84dd182a32544f142ef877201040068799091e124c5fa880d1a42349c6ae82ef18ee146c2c485170e92309a63bc79909262fd400680410772123c4068d211a4e357417784df29521c5c27b81ad2a4212e425a869308f21d244f58a651856041c2678c771caa0ec473f4d5d8f060fcc0d883a109ee1c5c2c44d218f32003402083b9091e124c5fa8d211a4d0bbe26f84db05dd348630e85550bae17242c680191bba37dc2988ccd0d4e37c2406d5871a4e06c44e48d21101a1e0a690c4df09b6307464a89e499cb0094b43468f8d1e1a4c2924bf58926123c02084df1aee2fd46b08c0a97eb010424784931aee137c6b08bf4995714e421f86ab257d0ee626f84dd1a42) (q (ReplayFast.packedGroup 6 0x120c08484910a26279a084c3c909060034084866f094104261e48483001a042433584a0821300a41f883c909b2137c08490730a3259c426e8c11090611fc23c848b09b6306400684d7078618e434586f5037617b21e1c3c90786120a1e4c02907e2122c28d879b00220eac28c93dd1c26003461083c90bc5146e26c802909be122c4af895d09ba304426d8c19001a117c20f839118e2546432881b72a810fc624584df09b200a44af895d09ba304426d8c19001a0fc42418ca7072a394c643955687e3136401484df001a182c369819f03521b2c4f383f10a2733fc61143f189b200a426f83f114c2122c26e8c11001a12443378c0707de041cadb874089a7013408f44838052329c241911d0add0fc601484df09b6136460c815712ba1374608800d09a60fc422f83912a310fc6006802909be136c26c8c1909ba30444ae895f0916134c289862d2a961494328815709ae1e6c1ca804d031e30840d9940707921bd43458ca707e218e2289c15707ae012425a841f0f35134e1f1802909be13640588b2c897751fc358448b801a14f42a1850d00520fbc839810887931c4c387863880530f24a8b80288793122c1e4802909b6136426984bb18aa1c3c5f8841d18a112ee1e4851310b61f1442887a1091600a436b84db033e06a426c8bf109762eea269c3c90a26122c014800d0c161b3c26d81a90d961364696870f18aa134c5f84513801a182c36986cb0cb9134e36b885110a61e8441686af09770ce41a0833d14f22f2c98e87e905723a245d6448b881600a438b83c9001a182c36984db033e06a43658cff13f11076006860b0da6067c36585d90bba10721e4c3c90052003426d84d90cda314a1e4c0290e2a136c38b851287431ac4a518bba87132fd41fc402989b200a426984db091500a628d84d30052003426c83cb101a25a41c485ff083e0e8423c89670976544c34983c907b112ee00685cb2cea0f2425d451b8052134c26c84dd185e136c621800d0796203422c83d889a7134c2798493091e00a4006860b0da6136c0cf81a90d9635844f78cff186d134e2798029001a182c36984db033e06a436584dd1ac227d4616849519fe311a014c4d30052146c32b843b2729146e2698657005210ec00684db09ba1364621861f0a3629cc31686390a860f2c1ec462d8bfa17fc739451b89ba1364626843b09ae133c639862d0b8e5c2c28d86388c5b137426c84db18861b3c0d2819f1892313430583cb28c220345e485ff067e18e431685430ec118b6a3f93cc8c3f00a400684db09b21374621868b08760f2cad085ff101918060b086970665134e01484d31896003426e84d909b6310c316843b07960f6440583de89a7358426945718d160bbc37a40bf868202fa269c0290876136c26e8c4713ea0f0ca178a71020e102c2698d1b188a329c2c393ea89a700a426d84dd08164f1c62243f18cde178a014c3f10052134a28dc53d0bc5134e26d84d90917102c9a38c50805300a4242c1b109ed04260848cae883b0de45e8865a87e30fc401481b9284e35840e284d7001a5c2c21d841d0c72128428d441d87e20f2c1f983a1070a00a40e284d7001a5c2c065843b0c961bd434983c9083a0f6c0158ca6883b0f2c23c880c87e300a40df843b001a1ba42e785cb07e2122c24683890bfe107433783c907dd10763748029037e0fc4246800d0bfe06e421d94270c7201ee2a1841c805301ec0148d5f00f60f0e339800c82130edc64740299ac200a205fc4cf2a1a22aa014c24900f610ec00680bf00521e0c1fa85cb0b8e0e1423c83a302120f0c1e4c5430f36005c29243c3801a124cb4083c3079104262e5800d09b613644b996750a860f62014c387017e092403d843b001a1e64084843708f200a41fc84eb083b14f41f74109801a10ec05f82490f3204221f6c53d0c7109262e783a107f1042603d80bf02120fb41fc83a104910fb600685c707da5a041f7cd75076e134a124c07b017e0424006824907de10741e4c3c91cb1107629e830b0b190fbe1fc83a3078509261fc83a304920f0e1db8e4b191e39540388441007e3412124c07b07f211fc05f8109001a136c26b86cb049231b472c83c30de9092603d83f908fe092405f8109001a136c26b86cb05de1bd41e183c99daa10f477e43c38b420e1c29e858927ee1494a1e890f111a24944a282a92df90bbe0d984f6849310ec03d80bf094204261c3800d09b61364249897302120fe41d083cd0c5a1492084c973070e18b427540bf80f60034177861f09b600342ff86010bde135c26e83c312fa25fc4fd83ef2e160dbc1b6836b040e36846378c6b18d20f245ca8baf179e083c077841d0212092405f43ef89b61364629800d0bfe32240d784f687930bb463243c3887612841e1800d0da6136ca3889990c4627f41f489d6878700341dcc60b0da606a4365865d10b21d3cb7a42ef80f61e0c2e3800d0a225a8c17785ef09b613641e18c5112ee25ec2498c57076e15c42b683b907de0f2471f43ef8bde56dc64d83c98b2e532465a43b9801a1444b5183b905df00342ff86010bde0bba1e1c00d0bfe18042f782ef0bb20ee61db8e5f2b6e32ca177c4db09ba3a847088ed501de10743f787dd196a3c3203dc00d09be136c26e82ef07721ba42e585d307de17bc30085ff090a12241f681b71d323b3470580ef083a) (ReplayFast.packedGroup 6 0x5b46b186cf1c4a081c0f486e706d61b7c0d981bb06da0dbc68c80e71dc606440b982711b7236647428e971dde1afc66b837f01021ab4018814f148628e4107872c84e3081c1b5836f1bd20c5c1408a2e82db1b4c77181b30dbe13e43678e2502da36e418b81f70572081c1b581bb06da0dbc68c82f5032205cc3058a4514762924517827105f6077c385828106220de41b08a4c8da70bb40808ee303661b7c27c86cf1c4a05b46dc8317040e1b9c1b5836f1dea1af43558b6b17822f4c4e782810e1614b20b6c6cf1c4a081c1b5836f1b323a5c7778de90a6a08b40fd8771106605b4771414f8102053a367c2e51a320b8c6b182e71dea213c3b9882b1dde17cc9938ee28d971124897466d9d0a0212316c51f086d0386070862c8cb71394a6940e1a9d2038230fc5190a221632070ca090c3e28044ee82af136a26a4365899f099a0d0433680cd13d6100c32d8da510321d5c10180e1013a09da336c66d053a102432d46cb93ba0abc4d489b50d8b02c4b4e419b8682066a30fc66d0c3e2814357c7170bd119b64ee866d0672172450285d313d619ae384866a8cdb172450289dd056a0604504866d133e277478585c9140a27142e98d7313d519b62e989eb0b9228144ee8181141226d438486e3066a273419e866b856a5b5a061c0c313a5196e123825512a22732316ca050c3f0ad44ee45cb840626fa070cd011a4627344fd834b1d05036e06d819d01c115ee37f814b098e15ea2b8c0bd2d9915be157938e8a5b050428dc1d728cd0b0607782c08a2714bc0fd44d783ae1ff2269c5870bcd129e92b9251076a493a245c3ff0b6e5272241c51d0a2a162223ac5330a5a14dc989442d8a2e143c2c4441d83e65b621f7c36f0e2e172437a420f841e1c62138c20706d60db4507820d147509ae1358483191909ae23a82d91c0233246e9826b07de36c42168e5d06d61bc436f836f1cae17942ed8b67062e3864138841c8907120c216826b04ea11d420e4483890611d416c8e011992374c13583ef1b6210b41b5836f04e2090470c83171541120e23a82d91c0233246e9826b07de36c42168e5d040e1b9c1b586df06de08b46a482711c320bac18b8e630d761aa45b5447584d610b404e82a7991609da135c42d1cba1b9c36f836f08ea0a9c24184a71a9209ac70c848b05e6398c35d86a904062aba253cdd308ea33246468483054e0dbc1b58d991c7a39742cb82072cf611fc3b685db0ef21f4c72b8e0f19e238dc1f2911c89170ce41b581b303760dbc0c68203270d120e1538475199210b472e8dd3040e1b9c36f81b303760dbc1168d4904d60ba470c8d03031a0bac0b78e630d761aa451c42a79ba6081c37886df06da120c15182a7041a17a45d1448386de0dac6cc8e3d1cba11d466495f70b2e10b46e986e70dbe0ab41548c8d08fe35241358e19090620dc398848b1a060bcc73186bb0d523ae2245c03102de028a241ce5d08ea3324216836f06d6366471e859708fe35241358e191ba606cc0dd882f2b9613f47318e570d360bcc120818d2d1d11fe29a8d6f2cf511d66e98207085a09b46a4822d1cba0dbc1b58d991c7a165c6db8d7e885b10b46d1836b22f910b66e98db107de10b470c82e5085a386472e82e31a924eec042442d86de0dac57a8af70dce1b7c19c833d062e2c1c86b8e00883b0b9404243ef840e0a046d843e98cde51321e1c5c12c810ee6843901502e640aa0f5c1eb00fe1c621c3cd2b09c2139c6108eb684a3139427383f0835314e468392be834b03a4223819f8be2106a0b4c78704a1057e6c581fc82135bcc9c996f6817f055c03dc1e1032100a636386c5082211d425388030ff50036084815f09ba136c01484df00f6303c249800d183a0ee44f2407b821210740af8029001a182c36984df033e06a4365847f092602fc4e88be317b201ec4748a5080f704240af847f0926107403d800c817f04240af847f0926107400680bf00f753b4a3881570c5a1b5c25b863908f201ea05fc10902be11fc249841d0052003430586d30d9e137c0d2819f03521b2c0b483871816299405f89ea870f00a4006860b0da6137c0cf81a90d960e1c67f8996870f04240af8493083a00a4006860b0da6137c0cf81a90d960e1c67f89e0870f182c36986cf09be06940cf81a90d9602fc1f489ec817f02fc1e1416989ae0424388815f08fe561c0d685ed08f615c43a48387083a00a400684df07de10b40b488a523ea102c531442d8052003426f895523ea01021f7c029001a137c44591f5081627a20b4c10902be11fc26b87112b0e06b42f6847b0ae205a4043800d0c6610b420e81070906057c0849587035a17b423c81b30e920f4438884930052137c26b83ef0ad21f7c6fe89628907134c67b447f821210740af8029001a182c36784df034a067c36584dd12b2255c6018bdb093a1c54337947113c6297420580bf1826305c8fa85e4883b057c0848029001a182c36984df033e06a436584dd091e125460a8cff13c50fc62ac83a6878730344748c2a82bf04240068483078619342a184f509e606b438a815f079317fc22c86388787137c01484db02122f74006860b0d9e067c3658e6d09e6297c38a87170e22307460d8c1f056a0d041bc841d13e5057e25b86d709e5056e0af815a8213137426c84df00523044006860b0da6067c0d486cb0792)))) (q (q (ReplayFast.packedGroup 6 0x477418b91ae920f07bc0f9890723020ce413a88ea883b041419b841d03ea07c40f9959d27160a64371963b1275243632181f103e64e2c4b0441d83ba190c0fa82b5083a5144a2a84d312622aac4ad84c1097e2294b33896489a70ad46b9441d83de07cc19c841d04ea235a19bc4d3020a190c4ae8907130616dc26f81f503e207ccace829911f21ba437180b50372081419b89271272251c485c36703ea07c40f982b50e12076c8ee91af22e60c74421c31f05f20bec421490783e207cc9c548fd820a07c40f9938b11f9240e31d830891fb041432188fd120623e420189609207145428e822b03de07c42c590f291fb041411584d303e207cc00b8983056623e4a128f8e91f3134c0828643081a10144ae48d1881a239245ac4cd28a1227619e88d69103226c19d88d690eb237c47588d9113623d40ed8d731e151f1e3fd849c8f1b183c93b441d83ea07cc197833103721b8c20e4725892a13ca359c33d06e5190e06685d3083915c60d8918889a70414ace86db03e607c4242829885771024a28410591a207bc0f98275020a0d6448c4105867221a444e8903069623f40a4810512221334b37809d05763442082c34b11fa041438b8903268e59bc3578907013a02f426984011cdd134e48182af116a0d46269888c85771d5c3de87c682ef1d5c3de8370820b0d4408281772d8e22720bbc105042223f41a8890312261c240fa81ef03a2052419d835905ea04041ba87c30eba05da108c1f503e60d4ca0541059232240c434889d068207441a881f503de55fc3e1875d020a0bd4080821111fa2aac48784c702f50846481834103a205240bbc177013a2482082c91910d22274489834b11fa220448181d12afe1efc42a870903ea07c408288f90ff60c34185890d122a2f2c45a410592060744abf87bb0f5252bc78a868302921ef441687c30eba1efc3d183410e1221d40f282bb057a049c48581050ae205f4359937100fe3aa49b0878d0c861c9410883028ae3240c1a084cd098e05c4488890f1ac215c4483490b92060744abf94810f7d1ac60588f0886a3240c62489190d620d0419e889d06a223f2358c6b1113a21a61ab8c428d63312448c860b12061ac4487886914e51ac64818913189224643058709155623f4341890b0d6221a643487c52b05242e55588fd0d06240c0e8870906c613342678911121635843178907122a137c2db8b9511f218fc41387bb2afd2e56481836303ea07c43fd890d0c7a209c3dd958294e7131c5ca435183ea07cc1a88a7298930d647b84c47813a59ba621c1ef03e630de058827a8f5756943d58f14955705845554c2f83ea07cc1a7940a985b1c14ac240c38d3e030a611c3990fca1fe41f586d1230d300e601957c827f18fc093874b0f46215409f95a50cba0404ab84c1f88f2541260ec6ff276e0dca34ac69f0d221a54b8c4c1b9f463eb42fc8ffe982b131426784cb18a90ee61dc9032981f40f4938817121552aae0fa81f30d2e0cda4e2c3ad07e525de4ab8aaa92cf259c4bb48418e1221024cfc99f1389302e1379536980f1f4c6c14c03a65e201a2fac363029617d25fac68d06a64fea5f8c63f0cb92f7692a844324f12f6e380857326952f66093950f26e51df6382877c97ab1c3c2f44b7f8e162dfa010c57900412f4e0ec918c97a300641f94bcf856650da06cc73501b12f2e2ba96f897930cfca0849e38162278a5e1c22d1ed12f061cc948c975f579c1b94ba3845a3e120bdc1d1029605ea5cac6810dfe1ac25c8c1bd0de90e6e29d839a96334b3c41a4a7382aa0cba538d2e907620edc9614a6583ce14d42cb957326d5298629d8cbc94bf3d6c1168f6c94bb505c95390df088a4bf2526c6e10d75292e04e86d2949318a43604a45836e06bc0c84a3ba5f64a842219306941f171c1f946c3819a1b0a504d3252a3d28161578a1e94030c342c744ad8dea12b44fe49f993f254124fec603086d27ee55482a9158527e623c846c93eb4a44976844f219527ce869844525c90eee2bc83ba813302641ea49efac2a2b124f5c8bf055222d24cfc2b3133d279e5638abb067a2bc24f2c2af17fd278e1ab8194938b27144d349e195322a445059615153d275eb3c89d714960d045ea49d786762c624e9d0f7168d27361548a34938b0abc4ed499f934a0ad44d349998bfe10da4cbc64b2941189ea6594cf227614a489c461b8c36189c292497f92fe177c890497fa52a1774957497dadb60acc1578bfc92f72ca415a8b4c92ef2b541578be692cf0acc15a8ac092c74c6cb48438583e601841c2803d1a65257e41984fc92b30a941578b6e8fbf147c3ef495785660a941578b7492ab17cc16148e98e1e17aa446c5c90031222e13e808f04e921c61368c8290a70c5c69d825290a3409c0b8906c901b04a49be92c890070774b1b47fd8e1e508a3fdc6552c651f7e12c93568f33146428885888f0f1fb420d4785a66a5c7206dd45701b51d062d7878527911b4e0a4833f02f91b3e263953486c3171c1d183f884e30acc15a8ac8841f0a04754416d8162064a0a7c14f1c1205b416a8d1882db05b47128ee3029e3824ae98ecb0dce1b7c0d981bb020205cc2208191041e358c16f8ef50d7a11a46a1420f829e3824ae98ecb1dc611040b68e2502e603a401b810f0e86212c65582d71de905b60a782d11c11053e0b68d6305d2) (ReplayFast.packedGroup 6 0x243e75e8104921b023c605490b801a343a483c00d1bc123e60068e4491e3003464f48d1801a3aea465c00d1d69230e0068d94917300346ac48ab801a334244ac00d1d81224e0068e90911f00347564881801a3b1a430c00d1ce120160068eb08ecb1a7c13f8105283513be1b3948483db0774277412383da048a2bac1cd1155154628c966289bb1bfcb24431f9dce370217ec6f92c210be620493b485470734430428985ce081213dc5330b4d0816151880504f60a24102810506d207d40f88c430aea1374a6e84db029a02ec0ee883f05fa027418f88df0b82100ca7787650e6a04843c887a906121cac9c682f911a90c7e151949f04090bf610282890d82145400b819529f20f8a155c10505520ab44a542a383de07cc13a827b05fa2014082836903ea07c40f988eb11b202ec2dc82ad03b61c24a2c91a922e237443dd831d063e1ca442188270242240c46a427b900a1544151827b09b605347b882aa8b2307d40f88127025222e43fd88c28557076c08280bb06d207d40f888b1062221f4478870505561f0c0d58127025223543fd88e084f709ec2bac2050e1e0a24621939911c515462a88575020a0a9448788048aeb100c102827b0e1e0a24621934711bd154613d84dd8512310ca5488e4890707d40f887fb12da04a444742ab85520de213dc48304f60aac00f81ef03e2005c49142ab8aa222fa13dc289040a041413f82ab09ba0c4444a96930b2226240ea88f104f62e7a26ec2ab09060a241028551119a18acb6388b08557120c0fa81f3040a502c082827f055625dc2a888cb09ba22ea2a8c01f03de07c400b888089bb0a2426e8575188622c2155c551051207cc0f78893055630dc4684893851253b410242ab820a02ec1558c2c8aa30a241028105055253b42a8413fa88604fc40d488180de3d322a8c9831126077c38581ef06220c2c9c789890aa224a226ec1f503e6478c18b91b48907041413f801f002e120c188867b00de25dc7c9428985123dc444d42899ee20a2415184dd0296136c08282a9039e02ec1b48881113b07d40f8889d11aa1fec470812910f92276093887c85130a247b882051012238a440c7290f760dc2404c7112731137626e833b054513760fa81f3040a502c4978f7111010a469cf8290851724bc0a488a285133dc440481f503e60814a05810503e220fc46b889b11ca05240e9889d05fa45c418f828b051223e446a84dd11b123e60828289051613641b488430e16236244ec1f503e60814a05888111b1137626c810506d207d40f8870b28aa1f0c3dd81ab09ba209a41fc10505522362404c1f503e60814a0581051ee2236444082a9235120160fa81f3040a502c7b888d68f3b228c26689468f171e74266878a8f3b229c25f88a88f17131c4b9427b8f861cec08281ef03e609ec7e1467f8cfe1a0434194f28d431eec3c887c306d202ec0ed872b05ff0bfc0d543378dfe0dca191c323066e0c92321c10506d20c2c18888d510fa23c431f8a970516209a102c1f503e60a8c7b888f5040a190c1a0832f02aa226a102cf7111ea0a8c10285230a2a148428e887f0616235418888f10dfe07bc0eb88650aa304fc3df44d38622253a20ec30b12390bf608281f503e207cc8db91d9050245ea151c1ef03e609d446c4205820a007c0f98017083a0a8c45f892f040a0a9417e84d3062e01bc7ba44d383ea007c0f78017220201bc5d142fd83ea07c40f9916b062e45ba102c8bf020a0a9410242a3820a0bf4151841d09a623d446b86430dfe076c1b98dd10aa1134e08282a3124208140588eec85fb1074082836904fe07d40f881f3119e22ec26986ff13d645c46e891a923b202ec0ed86b305160c743e187bb0356568c09082fd0c760c2445c4643913a23622a8c7c30f7604141b481f503e207cc8b891a923b208341458289063a2354ad181ab09bb18eca9d44d3919e0cf445d44a989ba54aa20ec10503ea07cc5558331065e107433f86d7028e06b40aa84d312a6233c4958981115e0a8c0e8820d0aa2190c25484c109ee2612321c80510121e8c3e29579271e0de45cf8971130a1c144c5958f092626322a8c4d3119e10744958315020a08344a982a303ea07bc0f881f30d4245c2269c1f503e60cbc0aa81ad028e0cc436b841d062a04140f781f109a61544321820d11f2228c151883f0d4343ac8b5916f2792166c04486a10f164d04837879d0eda0bb44839178907f04141518aab114e13dc45484bf107e55b4a344907800a212247ec0352b9123e608281f503e60cbc0aa84d30aa21074321820d15560d044a284c7020a07c415291748f1317e43c486a28c8724741a0889e8aa322fc1a0889889a704142a884d3041a3dc4458455183ea07cc1978155083a2aac08281ef123a235449288b9113e0a8c2a844d383e207bc87781f503e645b41978155066219fc55583151ee2134a2a8c27b0af5134e0828ebd11b2238c44d84c703a215ec60e8f01006614e49dc93ce883b07d40f881f306620cbc37095bc84f7027413d433784961542102c01f002e01bc7c34105820a0cdc10288f908062432102c41d11fa22fc082841d2b3a1ba4102891d066e107418888872ab6253a20ec33703ba1364082864303e207cc20e8907056a2444a2a84d32b3a0a6437485b3016a0814485891e9223041419b841d120e0ad4487c1f503e6)) (q (ReplayFast.packedGroup 6 0xb0487642fb9b0633c418d42918d061bec08285b906d21e4c3d688290e563c5417d841c84231bec08285b9040a01d41ab83391ac2137c10887930f5a1f0c9e0872b28b2251c206867e8423081403a83571ac2137c08285b901760ce440f83e128b2084414843e1928e1e749de4211840a01d41ab8d6109be1a0c37d81050b7202ec19c836928b21f1410888a902920f8400681ab05fe120c49343e180ea35841f045158d3601d410286430e5a201c28a835f15561e2a28ac2050b8e0ce429185150a42147441f81db0dfe0ddc3e1859111cd20fe00f851d128e12fc264894512820f2c0ab84b5083e2712403c6430e5a081419c85230a2a148428e88d90576239a396c5d700ea0f9410283392952358446c889b11c6076c37f83770af6131c34087c30f7a529c3dc882d28d61b569b886d48c8713bc4838075040a0ce429185150a42147447588d903b65164321821111cd190e08282050672076ca2c87bb0f224f0437d8d6111c61a04321467f89b2041405d8369040a0d5c1a588a30cfe24bc14589431e2a210c48e4591903e55ea277c8b1040a0d2c45d835711320d6446789eb117e3c2c3dd8149039e041405d836909de00342c8872889df08141ab889906b2233c4f588bf1e161f0c40f80751b4a231c6b084ef11891b56678933526d90bfe17f86d48d671cb4ae446a18e0a58f21f0c98307c2251a26fc1dd039e22a203ac6a109be322c03a46a1840a1a841ac88df080201d2350c2050d420d5c46f94a900ea100c47246a180ea1a8420088a48d4301d4350840112c91a8603a8401039e041405d8075001a081419c8369127e0aa419b88df0f860d2c49881490356048435084090d5e2572350c6b30f761bfc08281f503e21ba42d983092b461a8448f44ef988e15ea26fc40b00e9134eaee87d3267908463e1881f2de501d608280bb00ea0844102833909a6228cacf809d2cde226a269c20506ae20fa108c075100e08141ac821087c3041405d820506720f82108c1cf020a02ec03a821102ca16e443a892f12a624fc14586fb09a62f3c45f44d38df61a0c0e7888709be041405d85b90616247427784d290eb081403a8339020a02ec1f0cc472b3d084603a820506720f8441f821112a619ac4b2483f80ea201e102833911be19ac46c43e18d3601d44b08105055a05942eb887480eb081403a887b100e24a441f83e1069624e21f0cb7d07c208141a5892e87c3081419c810505521c2ca28945526a6133426084cb0f8602743f58b91126224f449b893329a21c3c34587d9077e0f8422c84b297232aac108898096fb081419c810511422e4455588af11461e2c154945092db235c55588e292c30d2c102492992c220fc4038b7d12da0794451887912512df6624883e92db041410283390e16311c9a94961907e01d4102896106b226124b0c07512c2257440388a9128e052408285c109be081419c833712da1bfc3dd86a12b4525864038075020a0aa44518947020a0aa441f81e510f23124494d4bf12a520fe41f807511ca081419c8b5711b1201e4b08075040a201c5be8929130a0d744724b7d840a254c1ae88d892db081419c810503ea07c44a3895d124e1bfc3fd837312da1f0c3f58bc0900f081419c810516fa251c37f83730f861cec4034b7d840a0ce45ab894f929e08124b0c205020a0aa44a7c35711b1250e082836903ea07c43fd830f1286253c31e93ed100524a6102833916ad21ee03a8983040a0ce41558b57129501d6646807512c221ec155898b115a2df44bc8aab12761a0c0a4894b115a073c08285c109be081419c836903ea07c437f83370f861eec6768827024218ec350830912512df6456894b0af60274b3788ea90f701d462488ea8b23164443d407580ea2df41a8c3510d5d2df603a822b03de07cc8d7910b16fa487a03ac0751f1e27ae082827f054a27aa646c20506ae52a44754c8b88022582644c0691c0d1f560b0869706961f52132c09b0b4a0992364c6d70dc61a542f140dd81ba1b24a6a8734990f082c2b1855b2d6131ee065802c91db107c476954098ef56bc0fd4c7381d2106a638c51d0ab61564036802c81b302f40948c2301b12fee24784f9035e550239ec1d50e7a2fea34fc5ff08b24f822aec55d2dc9186e34f861a98df1a7ca9147df8d3e1f7a347c69f0d1d11f634f847c82b71a7c0ad4c6d8d3e5b72089c69f022531ae34f96b298d31a7cb5a46498d3e1922632c69f2e0913ae34f84ea8c631a7c3184c578d3e3932628c69f27cd313634f93e481e31a7c0784c4b8d3e4f42621c69f2a0130de34f9406983b1a7c9ab4c0b8d3e4e825e5c69f27352e8e34f9328973f1a7c995402d8d3e00b2292c69f0a492e5635384fc97230814108835d114129ce01b85f32b6525c607385f3195912a61028339020a0da40fa81f106b20d5c495893d115e07544a987fb029202ec1b8897109521f0a4fbc20510fe0d6444b487f8a461454290851d10fd1da607385f30ed1265e0eb966c931306ec5c846b38dfe1aca4b9c34114e5008631f802092b70d4c9ec457b868215ea0efc51913ed04260ef81088b6b00ec2da492383b65bba08cc0bd0231191e15996e08aa3191c2a847258e2a1c92490c491132d24666cd8c7a86c3032c1b0484980662122365c5370d9524560ed96f687df13841f74913892631da488c34f2c9d) (q (ReplayFast.packedGroup 6 0x2e546ab8e352b5237fa1afc6e50dba1af42708a5502e60d7c355872086bf290cb0e8a5a866f1b7419182e90516070c37584690cfa5584903432385160ba417582e305a60a441af86570cf609440de81b503220c8c77c83371b1237fc70e8e1f1c6607a42f9837d0aa614c4353859c866f1aac74d837f1b3e38347798e7b03d217cc29885970aa64dd2191c28b08760efcaef8323066e14c43538619108e20cc65d8dbc86bf1bac0e182d3240d0cde37281bd066613842718e331c2a353c6e343238dca06f419984e109c6385c71a8721149e33ca18ec6710b1d0aae0088ea685170aac14586e50dba0b9c35f42c189c2139c6108cd285571b7437286b905170a2c16082ab2be10b0627084e3182a0b0425e84c315090b0627184e1182a29fc2648a7885570a2c27084e3055629a453542ab89c2138c26684c718650a2e14582e705550a2e74782ab05c60b4418e82c10516195c0b28ef91ace38342268539006e039c2f98d12863b0aac16882e30582059477c8d1d1ace38342268539006e039c08784fb0e7e08ac3cb831305ee32fa160c2e5055706d40de84e3032602c415582c105fe2cec25f8b3285ff132425e8b44858306f40da819301620b0427084e509c62cf45a0841116690b0616081b5037a06442198eae85830aac0da81bd032210cc27082c105fe388c19b831d064630f219bc4e109c63154191c6ab05da3b7a18ec4e109ce130c18dc40118490bfe15582c109c2139427184e70802306469c8c1085f71a9c3558e328583139c16084bd097e100c60642c189c6139c2018c0485571b9436e86be85231b9436e94b4851b333c6f3428b8fb619ec68e428988de1ebc233424b8a5614bc6be40d983aa0362106c6452a3604ac23b85f90ef6383a0f9c1272ab1079637e933a8313272c4c9833d132904ae322918e824300f4a20410d83ae1c1482540a185520abc554407584de062403c406f8be614c435485990c2e21149a0879710a5015e11f93c4803f03a42228418801f14dc22486a72c12218a006c00f020a0a940f2820503ea07bc0f8800d003e0d2c1ab893d10ee24bc45086ff1e161eec3c880571236083414482e522de43ac395917920de14e42df85bb0ed1015e102833903ea07c43fd89352c7a221200fc00d001e041415280bb03ca01d41f28205067207d40f9887311ea235c4b6834d09b6226c16088d90af6131c0a586ff066e17d404f80a1175e1f0c3de87b9105a51aca10897310da111c2f891a702460432006c00d00ae059410281e5062a0d7a006c057001a253c44d400d801e0414152822b003e07c400b800d00de3d92006c00f020a076c02b82a50456081419c81f5003e07cc00b83710f8601bc7ba8f85063a003202bc00f020a0a9405d81e5040a0ce41ab82c100ae22bc45183370f861cec62380d680af08141ab82c1001e041415280bb00ea015c095966f013a0484369875b265a035a090c79d098e35844a24057acde08141ab82c1001e041415281e500ea0ce402b81211316179c9a385690e2626348c9828a80af02740078105054a02ec102833900ae0cda0f2cc4903ca08141ad889a83cb08141ac8c2f039e07940a488d683cb1a6c1028359185e0a4439d8017001e08ac4878105003e07bc05d88d701ae07940378f4e83cb08141ac869b03ca1eec3c88105017607c4006828d049651948bb400d820a02ec39d836903ea07c4106887f11aa037c3fd800d2a562382148c00f0f860796102833911b23c644fb400f801e0a4410282ab06b6236416081e506720bec3e1837085f71d3c43e889d2de90b060ed81cf11450aae148800f11e90a4600781e5020a02ec2778075040a0ce41b4835706960d64095893d115e076c0a481211316171c48396ad131a1c141b987c303560a2c0938896851708141a584a913ed04860a481db020a02ec102833906d207d40f885b90e12516c3e187bb0f221ea439593c10516260426d938d0d0a06ac42188270242240c495428b840a0ce46b08985042310345ab41e5820a0aa446c812b840a0d644a9400f820a003c15488d9020a0aa44a782ad00ea08140f2834b055621e4451892f0b8e1abc4a380e5881252fa007c075040a0ce428a800f0b8e4d1c35788692cde1bdc04e80e51146251c3ce834b08121d4c49740e589be041405d820506720ddc02bc7c30e76035a007c51500ea0f94102833906ae0d2c007894b115a24ec0ed86ff06ee1f0c40f805712f235844c184cd2831015e37f83770f7a20b43e187b90d06131c2bd946b294e4dc49b6933505f5003e102851500ea0d2c1ab83e50672041400788a1125e516c79487c30f7624e43dc87911ac24f0449b886d28d5003e37d81050b72081428a807509de0d2c1ab80bb07ca0ce41b481f503e21a0c108800f03b651643e187bb0f8a1e443958057114e136c0a681ab104e0bfc090863b0612227a02bc1050b72081419c81db28b21eec3c8872b0f8a1f0c34186fb0176052402b8907020a0da40fa81f10356209c17f81210c760c2449240578292081419c94590f7a20b43dd87a90f861ee434186fb020a16e41b484db098e17d4a35882726e2015c1bf8322801f1bec08280bb040a0ce41b481f503de07940f8887911460a2c4a281cf09b6131c148875d0f7206ac3698bc928d65084072809f01420bec3f1879f0eee003c0fc80570256) (ReplayFast.packedGroup 6 0xdbc38986490519210e29d88429163078c1898307039122964529310915f112c25448758952113c980465b802221d2328c65b0ca21492347c44d20a518863478620915b3174aea48a9889e113495048a788660eaa452c44f089a4aaa451d13520d2112c8ad48a181fe1d9244fd665053d22767da8fb107623eba44ccc6b0d7d129e253926124e60ecc92e4897a83e043a443cb9f1c8d22164ea967690ff3ef47da83b51f6121f60d894cc90f321e481e487b80f20a6a43cc0d31f6921de315870d0d7521d600e8c6c90e7049c0ee95332acd21b60dc81b103210bee7ab8f53076e3d7a033c08f00ce542a078c08f0b4a4f54ac583d480cf023c17d818700ce03c2434c043298d213601b81a89087112c65e483fa6ba550a417c6a70d5a47ca25dc14b0d0212ea414c05b2c552096581921e902b4bbc403d2f10bb6486a3f8cbcb0d711f8e90f910b243640bcb3d81710fb71e2c3ba47af81520f7c04d82768f3f0174038479d8db21ba42f44791806e14d49b5877110661e448e5960123891e4629a8cbb0d4e4b448cb91c12435134e8a89149229a43ec8ab84a509a51e2e01887430e6252f23c4c77503f11deeaec81f88ed31ab435592f8864f09dc193827c8eb710242008b2c8ea719c42c683130aae58c23a0c6e709711cfe043829f0d5e4732396c48f0ac51cae29c913e8e4356bc95f45a79aae169a37ad67b0de74e045ca46ef8bba1c72375c5870dcb1c946104487973e121a36ec5dd17291a16325965a8cff48a4353922e8c87190c2924645810e17a2321c5c30bd116862d083d4896312c44c4463b8d5a13f231bc5990e810c6e204831a89a714c435384d28c5f1a3c25c46038a621a9c58c8b94865b0cb413445f98b2e0dfc29885f126ee4db22f1d45f087116fe1b586950519142e2f88c9683d3445c884911521d6444488681e9033f14c42cb837f094a17c4412850b0fba1fc40cf45bb85a20b4c13e45b182ba0564016459d8b8e23722c8c40108122b322b1c4f509e606bcaca455d88122dfa290ccf928850eee38181dd077511f623e964a8a3b0e9c0ef95d48a2b0d9c093953c89df4fdc1ee44e7883e25d212ec25d02ba52cc14e44e59f3608cc808428b899e0a2a271c7650541138603380630391137e22f8d80895b060c0e444a9895212b486d8449216912b621e843f217912a65eb90e4852b0a54720449badaa18e2241c53503f5015602a8c8882430154090443380aa157220ec0550959104e02a89fc882301542d843e180aa5b8a046c05501190ebe02a860287230154b85438780aa3a521c0c0551c850df602a8cfa86e70154aa740f180aa03c21afc05518850cde02a94fc864701549f142fb80aa4d92160c0550ac50a4602a93b2832f01540cb428d80aa1bd20e4c05503910a2e37c96468513041cb16425183a20cec4b794128497015464483aa83874e049b641bd980e1db202ac055070d06d611d8d86818302c48e640558182082c0e18d0b0386030414581b5037a0e3cb838ca500a906f614580c1037a070c27284e7075e11bc1448cfd0a225c1c98f41bd84161bcc37286dd190e5ac431b9552836b0a2c31781b5037a0b9417d41bd851618bc0de8250846b156c2c541b5851606d417281c305ce11bc1c7839105a208d4060843b1a3a00dc125970700aa3be4706828d109a1ddc0ff8ca904564fca125c1b5037b0c4414582e503860b9c2378391066e03020dac28b036a06f414882c1064604040b9819104950c8e0e18d1d038634a406042c18386389a128c23503ee070c14584e509c65a0c17a424b89ca139c5338a76846b092c19180c1058209441458391046a070c19bd3f319510bee17d87208647070c6b342c18496070c145838b08de0ba46b3424b8182082c37986e50dba092a128c1c305163534174846e8497321cb58853d0ce2554a113c3170f11070e060828b09c2139427181c3049608e4671805f19fa127c9f4846d0872146418682268497092c02a80c10416104c1da8ca08387082c37986e50dba321cb58823b07d1030627084e501820c8c0e18d6704a20b0402a824b1b3e394429d828b08760cdc65e425181820b0402a81e70516117c232960f04a2367c68e8ecf1cf6016401b838101d20d7c74d95df07ae36f466d807f02e21c7a1afc2511cf6129419b835f048632a21afc4e509c6139c565839915b10cde1168dec8583030414582c108be32c2160c0c1093608bc27084e505820c8e339849e858314bc145843b197a3942060c2c10182092c65442c19c5203020cfd71d0016067a146c5392c2d092e27084e50cf6127a118c1fb0ee61dc44158833038f185c283882e818331d40e181c700aa1b9436e84e109c6512c06086b90462092c76185db0d4e2d3c62f8c5901621304544424b89c2139c610423189c2139c6f18df90bb21a9c10440c180aa092c145843b09ca138c1188d41198608bc060817109f6039c074828d1b9908c6a258055049608c4160832309c2139c6108d5a86470154145843b018200cc0b888150eea13ec39894a4838f512c27084e718423b220e1c1c3047e08f4a2584e109ce308465041c385d60b8c19182d3066e1384272849f0dca06f419986dd0d7a06d417481910dd6070c18481c700aa1bbc27084e309ce195c50185e306e629540b9956b06bd0dce145843b1c6a3884719852b0bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a414cc765053130f661e8c60999f2bc457484cd142d33261198f5c886310c452e465d8e061972661c2331ea532f60ed8bba996b318c15a8c00996707849eb4cb185aa1802061c0c312b502ae01c8f32814b0294055802c994f329ca734cafaa0a4d5463f498b87ea0fcc065945c860f1384183898a995b275c159896c995350ecb8986912d9e0a62653c30b18fd329610c824491430a640dc81bf1141328e0dc81b103193286adf8f8e993f1d9414e45e18ae6178263dc0c718f51f1e3e38312993b2e8c1844a6f82de4172012c6d7004928ee5378a3a97bb2f749434c9babea3f1c21f8fd094df29bc2248c9a94df29bc9534a79a5be4bcc2219292895f2a142618a7881f703ec25746518dc21ba43768650993710fc94d4c67ab724ad232cc70318ce1c0c32c4387870e0fa2441d5d10d2e220a64acbcb0d75092e02a81c90496031c016487990f2034c7904c8d80723aaa44cc70f1131322e9f884fc9913132c6774c8789fa4e042414c75802a43e2637cf5307623d5213dc4490d4e09ea636c1db23252266006889898b331ac9c2441d88f6107262ac3b11e79314e0ee873928192fe68f991f10d4e47b209bc13717f131361d88fdc9893166461243fb81160fea623cf43089e401a13dc27b10c525860068960827f076409f4bf981962fe2481cda312063512621c1b10226063a2b3c6e10acd109e2138e7284f74d8c13d4c3d898e314a617c7250f35309629a8d6f26d52d161c883ec955b14fca0449df8b9229aa4e7cac705522ab2028c0af00a123d629f95ac8de714d437981fc80cb01941f84603887e180a0c4c18911ea277c19d89ce85c30b845a24c1d8aee2d3260cc717284530463ad8fec949f12945274c0787f2032ca3a4c059fda400c1db8fc89807046c2374bf18122168230cc53f0469184e009879a89ff186427f861288db04742364bb98a7e5aa25c8c4eb07e512f660a84c909792d165a28bbf067e300233ec62b0cfa25d2523cb91148e2fac19f8bb897af507435e4bc782e21e2a5d7c6fd1b192e46523834106762f1a5bec34b2c4110161ac96c2841308242068405184929ce2268a7296af2cec58f834114452d161708a588a3b06dc28e43878d6a0e1a457c5d9246521d62ec909688d74864235922a81330f641fc8098895321d4254844d115d2cf6346838694d329a459e484183ae21025a0d45324612cce13b827d06a63662533d4911666299a316c62d07a911ae2ec922c81eb03d42354a698af229a45fe4b3d94d22b12599d4911bb2112c9874b2da4e2414c0b790cc9413282462e4b1ba0b605bc86e4b1992a22ad258ad43b27aa1b0a277c5170a1e13ba195c5a32a6e0cac13348eb91d647a2581d08d089a488257cc3b5241919f637086d70cf92b6659a942916752b2e59a840d166d2aae5558d9895831aa49c14abd82de1e2a555c6012ba929fe0dc829c94df10f497e4a5388f22e3a523ca4714de0cf45294a7789d60fe2538cc4b053d29aeaa28c5094d315dc2b98ac694cf4ac422692a894cb06bc46249e18fd2278252fc2e704f9293e42e93392bb914760d7818c88bb13a422e42f18a321472033c2f100cd16fe38985be8513073414440d9880203622fac1d10be9221e37c8d6c877710241dd47e78fce221a521c535197527f63828bf0818730bc06149f7ab3a31ba3efc50f0fbd27ae0068c4c8d23003460e43318d220cc24eac26d15f11a4e0e993b089cf1a4c273425d818a0972490c405289d04ce09989209397144421b49c5801a14922fac4db0be9268622a95c693270abc5bf498d963e0abc54a493f927e2ca24c5c0cf0391260e95092a7089a42da4acc959130513be28f84ee930b1024601498395820aa4553498194c24a4207cc0f90dfa3002329c6530b1922be22088af253d0e8637c83a092f300749ee497586b221da4b7c34b1b3125b64b6968f06820cec55e496d94325a845084965858e0cba198c2c906612586b308c3686570cac17a495d973e12224a9c20518d219c49fd494b92963e5243ad30110ea503c25446518ca20a324a7c9b1135a26dcb0a898e927324e4592455f8b92157a4a5cf6f045a3d724a3ca5f1f2525168928da924a5250e8818da923c924ce498912d1265250619f8b14927f28ac1a08b50927b0cec58d493b96fe2d2249cd1991695045e0888117005924de1da8fdc8583082c1118207058124d61bf8a6492672d2c4d88b352c72289a498cb25165226b45958edb163d24be2618b408e8306ec3a04639872218e2495d2e914e24a341da92a2914b112c4524929a106475c22691d2897b12f453f492797460c4a492c50d0a3218e248fc3b51ebd24767f98fdb076a403a48dd01308863ff2487d3dd074e0044248879a9207168c14648f583122682475d1ef076a479a473d113220e0ecc88248e580724182471c5352b31238609395db2acd048601e93d30241237e0df85ad053d20f6a9c9344824320f409048d988a6360246bc44f1939194ea0486528cc31c0433048d58a6e14ec7b99168919f14f435a83e087f702441fd445d88ba133425f8a7a88db04540164329a26a0ec48a0431f85ce11b2130c5a30651061618f961b2c524512090c03d030a048203cc079011e0d3413043298652098a1d7c3af27c1231e1e787828cb7006c32d48c585a20c2245fc04d266122ee2e4827f020a) (ReplayFast.packedGroup 6 0x19ec39388ef0e6f0c4403b8f928b731c9c50d810d144a04a40ea80bb0b7228ac24a884111de037cb7f87368b731c9c50d85b90e9b0aa450f45b9821a28946b48a1e897b02ec2dc82ad09791c9e0868a250e4e287c09483eb2dea1d1c3a587f90f7e245451486912d5a3174515934314411c9e50f81d7021a28940948a0b140a5bd43a3874d0e961fe499687bf02320de451086c72df63172086c10d1456124c3934545836213e2086c545021a28a415a8a1e821b1c5c2a283eb0bd615a450f8a05021a0c2c50e47359fea113c79f45458e6a1f9451685451446123c420c40b2e4a28a23f2c7e50e220fac2f44545943e1c140eb83790f7e21541f5860f05fa15142b4957714511cd650f85b383aa1c14b80958487d7021c1f58a2b108216cc51485c7144202f46168a1e8b670fac51585731082021c2d98735131d0fae1f58841880228842e387e5881628a239ac841143d174e05e93bf18461cd21f5c98f07d628a404385b30622282c50f857710810fae2e98a27010e16cc2e385c91442286c05e898f03aa4efc39a87e517820fac512839709265bc40d796ae8ba713a44c78a2709d2021c2e98a290b8e226c5108baf1459174e38380872de620749968d591436174c6c68a209ab310340ec94b69137289c043889b0b8e170c2e28a211ab228ac30d8d3c9ab31c0c6c64d558e061bf45a84ced8a7233b22a9c26b14c2020a0b4c55302d1126e29e849a97432e847148f9297f7107c5fd84f90dc2587a6a8c60f0f2a588a6a7c29300cd2cf62928b3d1a8932c61728cb095e710042058b2e930327d44c049ab960a2c04579955b13552bce579898516112f5e5eb82f49a9b4dcca9895a48a9b1534b3992c29a970aa45c583411465352624a8312964706e45914a9395263e2a502ca05141504fe381813e9a872eb47cb4b1b97b62c4a58cca1116322b2256cc6a709fe355c99f48d58e062352499cb370ae62ce2498c9312aca2c6a498d0ad208205c493e48d58e0e2d32368c6d12a5122be2ef88ae8d9b24cc49888d515b10ade36682b69a3340241da8fd6926f24dc8084d119a2234624fcc9f908dd24ee49d8b2884bb09740164d418e664b6a669cf611fce3bfc7c0430186022c9a664c5df2d2d20be355882f2475325691986a9246930764a08b2a82d30a0402c81688a9b15342a9919e8a1314c429492388a03142428085ae842f153c10b4bb38b324642566c7d90b421ae24c4ccd31ed5258e29a94632cf51a664b196be8ac31a345384097874e59f42b080968b4714d4566432d92ba3e2204bc0971312168c196415b82b61a6246acbb30996132451641f191aa4eba035c1f100d600b25d9cb4b099e289a23ac65109190cc623a8331256214c495743318a5214ac95940f381e60cc25d6cee922fe30725d1c5372c1128fe5d98a3f098e2eb256dccc920112b3655891650a62459a558c52f0a5614a48b448e391c644542949112844f166411343c395522b6c55883c315990cc6198852493b307544ec4b23837e03fc63d425b84b609d2183c00d17460c1c18449d983b607744ec45678d76159c64a42a3a9160a8a57fcb2305522bfa661c037184908b67c48f53045a3d9a4aeccc31f99108e011842312b9086610c951e9a67021c8e6836f0519346e0f989b299032c244d68b29110e2caa3d3c7a7135d31be7da816f1e49033e04580ce932b076c4ca4c0f9112072c307915895170a945bb4a7b94f629b42618a88922f1be448b4a839fde34cc7ca42318d5208c253ecc6f1ead1b0e3618d1a94e31c4435e490f801a29c23efc00d0fbd0a5e2cf8296841b0c2c03b412f825e08321fec6f907f91d4e29e8752919f1564487473d8d6e233a25dc4c70975067e21f819e846314c411844bd88161cf2194c329229d12be64084bd095d12fe6078a83151612fc53e4d3b96560ad45a74d398162597a69ac6db2b19274e8ae89d298b72a142068a888ef700cc3bd4c3d9eba3d8c2248f52981f30f426684c118b52cb66078b2c9a67034c7954d2d935a2dfc4d84b0d968e0ad459247a7966a2c343d38b389a571c44a0a4297852e5912694c443257d194636c86509a4f183c4be4c9b99363fe2691c40b13ad34862b992ee8c0f113497b457187e615c41fa44eb8c0e03f42754d119a22113421f90c8842b0ad410a4d1d856a4a3a65cd091245e11349144b039606486a4c5c3f729ce262a275cc7b09d61e0a5d3cc2913d232e45d34d1b87e60fd4031965699a3334401880372049334683280332031303e6688c0e93cb09c44f28aee9a33344496f84472199344e9119093088e48d2688d0d325ca11049794d0fa1ba4c1c22392fa9a173e6c7ca843f1f21342610d8c50995f5c4c1fb8cae9a0f31441144d058dae525243ec4f310fa13d21cec0150739340e9468e0f2315340663d83f887b700ac1ed4cff8c7e049c67f4cfb94c2442a67cc257053126064c0914e918f00b463d88c699ef0c4403b4cf38be633b6aeb81fa98c311245304235847608d2233c46718c210e2672c71528e133867fa8cdf9fa20edc8084ca7994e2bf2654d43b19511a46b6f80c9019a0ea2166c691059a0a62654cca92e261434ab14cdb891e549266cc33b1789335e11f858e90f321e47c34cd3845a3d5a450c429114133460b981752031318688f846e8ecb401c2218ff689cb13947b144298d22)) (q (ReplayFast.packedGroup 6 0xba42b6800f202e0bac6929015203e40642ee860311b2406a2b6ce030ad918469ea82650c0222b22b6c2e90ad73cd40698f3e8a0708fca7145018d5214c42cc8cbb10624d043cb8636801f003c17582e91a4a35dc35482e30d821404136856b0a06165c84585e70ada4312281c5010ad609b417182eb0d820ba46928d770d520b4c28185f3210a179c850856d8bba2d3a281c2eb05d234942988d770d5216bc41a882b0a0215ac17186c104da23dc479861726ea1844281856d14cd15ae11f93a68a07015c2f38b4f0ad643c484a450185d6003c1748d251aee0b4c280843b1b02140a31bc5f310a5140e35485310a06217431b831721361124851485da16211248634503a102112483d450185c60bac360800f05d234946bb86a905a635d4280850310e213f483c909f214220c49a087d3192221746c1907104fe0f9ca73909c90e31aa42f9806f0b4e165c83e450385d60ba46928d770d52080c11f85e7169d14066ba85dd20fe01bc850400f81220bac1748d2505a60f5c00790a3213611246c48d86801f0bac1eb82e91a4a003c2808a670a0611247148f448a0738a479d4501801e0bac1748d250be60b8c36083d71aee1aa416985690a0242e485985d909fa20c49a087970a0641ec2cc88528a0709b42d288711a8a2d3c3008c1905fd140617582e9001e34942248e031e89003e17182eb0d820f5c007809105d234946bb86a9167601bc6be826d20f60edc83f400f81220bac1748d251aee1aa429882d308760f5c6c38d890be601bc30b8845108e20cc27e85010b5e1764281907f219a003c8594d89a1360edc8504d8785d20b4c6be90a51c523cda6bec2eb05d234946bb86a90a6217cc0378617108a211c41984fd0a0216bc2818d7d21c2420c85d800f801e09b40018d2e9afb08fc9d390770bba41fa6bacd752109169e29885a70c2d35de70182e905c63ce22e7c5cf1ead35be1158d6e9aeb01bc83b4d73931630826b8c713271237226b7c0771e69349eafd850d2bc52f2e5e586be99e7259c69389e4844f14d41134bfb8d5213fa049c1c501251886299936c8847005421145238a461882467c53f119d292e38b934692cb123c5fd415982b22592059c045016612b60c38083095904be0979578813306e404c441d883a0eba1c3c6b7070d13ae29c8cf283eb07d427546218a321882032c55900c920ee314883a92a336944a88819048e1d5c5258276926f24dc7fa491f9eae247c7aa4651887e3d02324c6510c92127a6b6cf47076e3cea2e7c0371e7d0e961d280c71f250f6e2048a54874b173c1f983a51cb60f6a063c3f7018e47342e783f30ab2179a063c5cf07e615641fb8d6b0b9e1e0c06383f3074a15642b283f70a2e2bf4101802b1a1935ae2f389769acf3ee480286ad0d524c1a6b1d51f0aca3172692d0d31ac6349485e4d639ac638a47a54d65999630826b1d0d321d20ed486188691e95357611580769ab738a42f34d59906220e43e9877710be07fa692c3b71e9638a48744985965626145834ceb8dbe1bc42f5485190a24582327c195113518863278620992b2cb40864c6b837206c40c74c61832a0432611c11b08c2542c04883d897f30b948ef4a81973e11d222ec45d150124be3b3950a905f2fe44178c948d7b47b48f083172365154e10a8a5681070bbc041420988862982041c09d041209ac1768c6b05d2020c2a98dfb18c237ba2a9c2e505da1af478282e9013a0824635826b0aa610ec221814f1da2128424c84790cf624ba35ec36f184608241358c6b013a0ba404186df05da1b9c35e8b8d039613245304c6b85d224661158077123108261778c2306de31ac4bb82ed07ae37ec37386f1038a1b7c35c8df51bbe1e0c6f786a7041131ae1778311029e118425042ef8dbe0bba611c6f10dbe17a2497ce7d07663bea17fc2ff125e2d2a3a0c2e508c201dcaa68461072a144403b839d007e047c038805d298e07843a093ef06221274611848c985b02c4b4d474182ae3c2419183d70e81308e36c94708f1f05cc22580390f1d2f0e22f96ea97830e7401584a12cbe017402d81e109592ebeb40853d0bfe30da14bd091089648a2049c093052d29363488c5c945b14dc30b486ba90621aa3a8c09d04f91d3609481cd098a1d3408387509457150c22f880a945308ec30c4a278ab2289629e95f8864305bc08642c386420b0a511c20d19d5288601f9432943f150411f85591b391dbeb3d847f0ede140caf94a1d8b32165c8e349158e1e0ac206dc2b501b6245250dc78111d11e563ca944294171b64526435d86ba282c05896c705e60652505c0b11a4928160ed80d68863584c21841518372054463843558d1a0d524c7d4a92399262601995e5258124c60198f1e852f54dc14b828c91df5724a6d8cba91370ee40864897832a24c408646398a7a0a34635863887631b04a9b883a845b08b442083b114fa2f0c95a484193123e3a3f2c2b5081616ca3a6c14b287d1bf6105951e821b04344c741e58dfa0794393c1a72925135e27884d7103504360868a270e4e282c2048993143d1c9e0868a2708120c44515810d144e0c2caad8a1c8b7317cc073889689af1d2c1f5c1292de904363938a1b0e9a043451285b914460fac51584d7143d0fae0868a250e4e286c09481d5017623bc1f58a292dea102ca4b43eb8fca1c541f585ea8fcb) (q (ReplayFast.packedGroup 6 0xafe3b08084849f1bc436f836f0bd247320f7c36f047e2a320e3c2e519ea09ac0028d3f19d237ba037c53b006a07f43ba87cf06f61dc441987310eda4d0403788fc832f020c002808481e70e7408f406f839e4da475493cf11fa32ec26786fb179255bcac8405788f25812023cc7b07e9003e0b8900a800f473c96a882525e2293c9714005808e380c17182eb00ae00148088ff51f82404c2ec86c1000e3cc42f3900d0d5a2a240588b4e800f0bac7018d30800b380c07981970a5600140e382e31f5e3f142ec82d3001e011c02b8f9f0be6039c35483e307b23f2c048844d264e16e40378845108e001c7bb883304da3bdc69741c7800a380c17181c70d4e1aa47dd41c79b0210ec00281970a56380c17182d3038e3e747da85f30bb210820e3cd81087600140cb81ef11b2071a0f7c52b1c060b4c1758c1b0c2e211c41980471c0613f4b4685d91f1d071e2958e0305a63e947f685f30bb2185c423883326cd001670182e3000a335c7df400581e6380c7e781970a56015c0238e03001e0b8c16982eb1b0210ec36081c71f563efc7c085f30b72185c9998004838f360421d852b1c06003c16985e71f563fcc7cc85b90bbe00c45a7826d1e5d065e0238e03201e03cc0238e0305c60b4c2988fcd1f523fc47de8d810be61aa421d8617108e20cc7cb85dd26cd03ce169800f032e015c9ad87d10e8a20847018fab01e6003c0cb935b0f9620cc3e6882b089e071a079c047071603ca0cbc2eb008e0e2c7018ce080af011c70182eb00ae33841dc82e905d60b4c171800f1c06011c02b8197057e0274198844f26b61f343e5882b106607bc91f81c7249907be9ad87cd10561f443a287c90f2e113c07385f3288e53dc0f795a911ae28b494486f9039a1a9c8b1824f0da50ee617582d305c6003c7018057032e0edc7da8ff51f423fcc354844f26b617cc5d142bfa8020edc63741ef889e0afa02bc047001e0b8c6c0843b03de015c023800f05c60b4c17583d707720f6c0b9928b247e4a2434c83f124d50f6e918924b261e4b6498680970bba17cc2cb85a6877349cc0b992ee83df360400782e305d207bc1dc83db24ea05cc97843db8876011c00782e305a60bac1ed926524e248f493b869907e3165c1f843db8a5205cc97992452436176c29143b987ae2cb20f7c2e31c060ba40f783d727fd07be1dc83db1c060b8c7d985d90a520f6c6c0843b001e0b4c0b9924303de148e35485f30843185c4af884687b70b8c6c0843b1c06003c16981ef077217642cb842102e61aa41ed8fa688433eec7ce83f18d4e0f6e2f985a687730b8c701800f201605cc7df41ef85d60b8c701800f1f8205cc8064197832e003c0b98e031f95065e02380f39c060b8c8ef4097a5064c3c354930c80db1a9c2dc405780ae05cc0b8904280af29bc941404f8f1620da023c04705c60f6c11f8541009e15642c689530cce1c4c50f8e03001e0b4c17582e903de0fc402b8c032e4a31541b586c90d2a16fc0798197117636fc4b0809680af15042ac858d12a607bc21093dd077200441ee93ab274a02c40798a4712da01b402b89f508020abc52844218a8234542c64047808e0fc66c0823f0a82013c2ac858d07b61c4c50f82eb05d207bc3218559029e11a430284211b7e0e9a1dcc55927ba0fc400d801d0d0a148c316404787c60ba417182eb009e287ca7f823f0a8215642c6830d264a0f6c38982d303de011c9d293a3015247ac1dc9347271603cc3f393dd07e225640a7801d29765c940b181e30495157e2f9942a87b7013c2ac8541047e162a1dcc0b1054d015e21d8d812721013e11f8541009e4e8c054804705a607bc02b867b0b1a50242ab815b993a0c4a02bc04f047e15049d282d305c60bac701805680db06240838a4680af3ee47d29007200a14047bd404f87c6150411f82e305a60bac6c086c111a6015c0db8b3b05c6380c0ad81b9036e013c2a0823f03de0c34617867b0cce3ee462a85b10b7e157c036415b837606e40db804f0a8208fc0f786190b1e162cb1a806d052216c40ad405785c60f8c6c088d305d61b040278541047e0b4c174805707b618640cc858f2c6a5abc0d8829f12ee20bc1dc8a1914b62a244918a3887b730bcb92871709ee35240d7865280af0b8c1f18e03001e0bac02b85d707b63eec6c0843b0f6e05c43c588371f822e547df47b7a082411c82288d90c0640fa1edc0570bae0b8c1f18d8111a60bac360823f1c06003c16987b713260f6c82c8c5b20ad264e17182d32d6e0cca3dbcd81087605bc55e87b719222a1420489929923324462d8cd78d56402a648d00d0d5a404a4c9ca851432264c1a44c5b9b0210ec354853109fa20dc41a8abd1056185c6d985f32072236481d4a558d5213f46ab84fe80af0b8c1f18d8111a60bac3608057047e066452a4ad98a622b6252ace0305c63ee462d8a5513ae101c7f64c5b85c60b4c17582e9065e09544bb882f0772316c90c4c5587b63fb2291c3d10a46149234ac69506652de635492a68a8b15144874b3b8ca60c4a533cd0f089a110497e48f7855e3472479cb79054a2b22456c1d129ad22a64c188a908964c1a0e3c6a90a62071a15fc53701ce17cc15f487182de373a42ec6ab21c5003e1748e03001e3d22429cd6d1e7d18de33d8cd68adb315479f400f8ada0e2c00783e28adb15b4174800f203a) (ReplayFast.packedGroup 6 0x8c14f841304720c44195c10d1f2a3cd4a298605126503162a186c106b214fc2f387110d721a3469e87d90a8e0e4c1c7850f0a4e53b434d91cd2da60cac58a82e5018a54dc011935d08260dbe9e185bf1e89031604191cd05620c2c115827f021a0a7414d8c9f018a082c63a839d07aa4c5c188897b19a6185c41c877703fa21441b785db020e23845884617997613f42b989288c2b196c03846059a26110422692268beb003463a93f5118e0eaa2e0c2e50d810cae38885430d721a343608547071e143c28694ed19520cac3b3835904cd0cae654868d06b20cac9ea801b07ee0eaa2dfc6511a4916c62d083de8b4f1e1427e406f80de2f022b0c06f0c71048603781208a8301bc59e430780de0c1a20ec06f08390e1e03783868a5701bc5a2424b80de092a1d7c06f075d148e037873c8a3701bc45844eb80de229a270c06f09c110ce0378432882701bc209441180de10421f0c06f07c10236037808c872301bc1c8437d80de0df21afc06f06bd0cde0378336864701bc19144af80de302a146c06f0519072603781c884230ad410844678cde115424d441faa82107cb3544078bce1c4c9a38467080e11ce33d84f288cf179c2c380770bce19ec7f64447800a2102210c401157d101e2048bde80ab01bc0c18117030e01521fad27124d24a1489386ef23d90fc661a8c4117ce15ec53643db8c3e0fb21dcc17b23da4794421910286ff12bc7ec8c1518721334619437b8572182c080822e83a3112c0e8436f936a15cc4d9436d88be52aa1b5cd4522f90d4e0ea80de86a310242058ae686635c3c487432faaf21e943a79472862f075ca704303821a24f460e429180de0a4217ac63f05e64d2433042f3839a4a5a177c72f0ae6101c36842cd80260b3216fd5a513fa0ae4305822e85bb0ae4ad242d98f7e1eec3d187a916420c0a13cc8190eae205c3d482790da50b4e31186330a490b360118cf8857f34244fb41eb83d61aca140c1d517b109e6a3c94ae84e756d4173889684db1a6c35b8f9905da3cd41398f8926f209b47ca8f35089600e41c687cb10661f443bb8f8702e60434126933f19763d3c7c68f7505be4c749ea426d9f323e547c4844b26f200e41c687cb10661f443bb824d19763d3c7ba826d07c509ce1398f950d6e3e1c1768f3502e618d4086854310160652139c5430c6a202c6c0892c84d720ec314868b0d0e119a131c22b00ee00147a64253862e14d43568599068e1ec43da93410ee6094c000936a849f00dc3d9422f800a0bd2107c5c718ba301a0bdc20f02f642ba107d0ab1e72083c85383b510d242a2107c17b215e0edc85541d1889234920bdce291e7104b612a82cc81033c2c3de882d0f861ee43ae87bb0dfe07441b184db1e021a040bd946b138e25cc9b8803106fe02049b685f101d220c43e987ed19e2106405e85f508e604b441387190b822422103c35112b10106200804083df171c0328a0e838f114c90c41c580ee482a0e0c3530ac106ee12a832f037221aa0d9c21b0531065e3af87f6829f5b247c740858a36365a041c1cf03aa2652037c2ef01060dbc37881970dbe17a44c3836d004e049c042800500de081c10586e7038a2e340a7845f0366091443486b907f2072c610949883671bc436f85e9029e01bc0e086ed0a7e19ec2c485591cc1065e1b780830de21b7c2f48976810b020c1b7808512ee1b7c0d9814f09ee5532042cceb029e02140cb867b0941065e37886ae810b01bc29f800501060dbc3cd880b002647340a7867b085a3432041c005029e020c6fd806f2b6e3212041cd3f010633d401b82070a7202146f9822f03fe1dcc41581971bca574c6e585f3037618542268dee8377195c0a7806f032e379410380851be6082c1b68313048a349c6494197840e34fc0428df3045e020c67a803703fe1dd43a1876d0fda17c422381a918e64d642638dee810b053c7348c84810734fc48c80850106053c037820704160db418987410489021616a8dcb00de195cada8dfb09d637d43538dee810701bca16814e80df020c135806f076e377a041c0850105063631f865c810700141b7836b031a366404191cd04fa0b9415f418d800a1b9c36f86ed010609dc699408380de15a4675406f838e01bc127818d03260274041866c8327001413e418d849e02140028272810b02740cb406f80de071c135836b036606ec1b78dcf1b5a36646ed80851b46098c6fa8cc10b2614cc0c9818d05a604320c9c36b05d2246469f898912c60d044a04085810a020c174827c810b00143a8808480df00140c9806f048e071c103836b036606ec1b78085013a0634139810d05a60a0457a8af7067638ba0c9c06f048e071c041800504e637d4041820706d606cc0dd836f05022bd457b8e2f0676064c086406f848e071c37386df0662020c13c806f05e60b7435d81ef1b9e37ec2808dca83df071c103836b06de0a0457b8af5160e0cf40f7406f838e091c198808304f20404135820706d60dbc48c837b05022bd403782d9198e0c5c662406f86d60dbc103828115ea2bdc299803500de083c6a3833d11dd0dee1358d3f00de3302198c247038e09ac0d981bb000a09d4042809d031a043410782d390e233d2107c20706d60dbc140820f15ee2bd49a0833b0eda16d46a341ef83de38aa0e3c2e5038e00141278085013a0dac1b782771b32)))) (q (q (ReplayFast.packedGroup 6 0x2d444db8d552695015e22a8056806b0cc41a988f101c600d41258805111e19cc22a8479093900d61958861006a038c03088b92caa0bb411c890b120e230c14e87f30b690d4e071880506a656dc47c4353900a00d40718a2b191d0cc617580e284970cac430406980d200740228183030e092a195c805006a0cac024836d01c50cae47c83b311e238a4468429d888a105a14dc9650db20a7201ac03512160bb4071403591560cac01a84db09b22254465844b0536218a195c8ab01c623e4ada890b065656ac478432b81c6136c26c843b08b2232cb52888e853b1b5c20f418f82ae07840c7427381261282110c05d00b612b2071c881112a232c13980e311f235ec40787cd06864d6c45c82e91215038e11088ab119609cc44a888107ae038c4494273912a22043538531044222ac224844d11f22014485942d11a20f5c4498ccd0bb6241a110c881112a0a7444788cb0d4e09cc47c82211172236440242218442242c22681710fb6213a110c29d111e1a9c402822111e10a766c288ca8443136c26c8a2102ca1354110943085371f340b883c084e7136c26c86cb08925972110c777102502860508ac3054a2dca0b7c59707ce16ac41888390fa61ddc42f81fc8277080c13a4081839e12ea010c08112b20c4401040df83aa206c40e874b265a050c06dc1a706a502065b789bd03aa008406d83710f7e1f0c3a5873b0f720a6c1f58b81092602049df8b7b0042124cac4864d1ac228cc4898b8b1706103c4e34081881610045bd864d0101036e57d82210f861cec3df874b137a07541398b870aba2e14195840b01be036c0d3809d027604040b78a3303c25542139c273053715745c2427380420cac139829b171509ce3158bf484430ce44de81d500420de49c786ff170a2e2c195868d10ed081e44685e880432e244de8021170e1f945b7402180422e241398b7b080226f45b782070b6500865c489bd04e62dec2008b850042556c1108aa684e72e241398b85053a1c0cabd88230f8a22249c78b6e80432e245c283bb072e00845aa857903ba1c0c4de84a1269e3a7c5c0429d84e62e142048b6f053a46944de429d97121c0cabd88230f8a2dbc2b78aa70b8e206c3d1833916de1024b5c85e917aa2e2c6a5833d16c60c2c98e8b5505ba26f2139c273170e171c14e833117aa2e2a198c29b16dd0cae5b78b6327f20cf4a768b8a853b09cc5c385c717aa02060408b8a85370d04a548a3281032dbc5c394a91ac2081c5198b830af6131c040427396de2e243f289bc84cf15a4131426183ae04a4a3987470e961fe43df84770d8e0de2110c30b16a9053e175892d04e502565e184f28127193404a845f0ce628ac1b6849d0026188c1738093001a1c4427b81ad0362053c1718711101216c435f414f88f22f2c2f68433049216c204ac14f2d76025421d80930e2213dc0d886b904c2364cad6873f044109861308d3d0e2213dc0d880950876024c1fc86131599098604a843b012656b438884f70362053cb5d809508760f7c36086b9121a5bacb6282010443344c302908f087e3492100c087053a47320a7c0950876024c38887d91a7a0804209409b843a0cc204ac095072616e4b5d80930e221a6c04d872510163604ad696d30f3600545eb831111c6098204dc0050e2213dc0d884f3012a0e4c2dc96bb01260034a76869b0d821f6435c8d3d0fe20d3c344809b053647341338c7527ea396c1958565044208ac1728439029e42548899239109a489221cc45308250cae122831284cf02541c996bb0e22024c00687f109ee06c436086b9069e1a2404d829b239a1a1c3ec85b929da0f7c086832b0b4229dc4348c7f04cd0cae00d8e5b04ce15941108f9504560b942e094531e6a05c41da902c84cf09146a1409b84ce243404d83de812b0cac38884730126003438885890f321564171809487c306bcac342e3890a29da04ac0930b1215642ad854b0e220f843458799085a5aec00694ed012a31d42a086c110160f5cb34808b0e5a13cc39f942d05c610e40f48af30ba342349108791243d025604985890ab61c441f0868b0b1e08acb5d83df0b4213cc04a942d0e7e001457985c18fc642322dfc531257d16e62df830d012616e4b5d830b056201dc6a145bf812616e41858a008b73003438883930d824ff43f884f70ab629921c9cd3d11d1003e7a4800f1e5d0cae3888d3d0bd10a6e2e8829c844b2ca44d68b2717b62c22090c1cf021903165338d0f1a4a10fc86a40938a86170406285430d820d6429f85e70e221ae43468d3d27fa1f642a38393071e143c293850d29da1a6c049826118ea4fd4b348d450bea339c0908413193e13dc11281af04c61234549426184c20a6c6b7826318f23e6c2268f9485372a6c2058b0284c32a546b7826318f24c5c78f8f9b1f2a0b440b885b91f09024e185850d0a7e150c1c785470bce031404986c106b234f41c994ed04c20434195829b14460c447ca8f3528a605c4499844d206d0caea76850d0a7e150c1c985471a7a1b041ac838f0bce0314049826127fa1c4435c87d906560e74209941d062201c4434952f093a3aca195c50d0a7e150c1c785470bce031404994ed072634f4360835904c21c443ec824504520c4400e84130655098663a93f5193e08a4015824481271b041ac87110d7234f49fe87d929da243413095370126) (ReplayFast.packedGroup 6 0x826087823f04863d72087c26504562984104800f04ca161c087909884130824115826507361dc441982430b0e175c1aa8b95021e3e6a1aac2650b0e0d5491a810f8456298421d810e86ab003c11f85d7045609941cd87711066082431081f10b0a161c2bf800d14c24da427e85ab08761aa42c984a1093a0b942928a4b23762f74934842b2ba9082613285850b0e15fc1158355083a48cc8719311111a104c10492fe883b08ac132839b0eea1f3c01d83530839104e006845701ee104c250441d86aa09942c285870afe08ac006923b1a4a2234530843b087a1284981871708e50d561158265001e22945304265801e09941218fce84cb003c11f82430b0e08ac242841b06aa09942508457083a3f442eb8fcb0d4e321a20ec5d7226e44f4301913284cb12b4007823f06aa07c42c384850836090c2c2857f0456175c2b483d907c64fdc2f784bb09621dcc3b8882b1066107419c826f04ca136420f82190eb513668599299264e4a4a20ec4fd083a4ab49b392548977003c11f82431ea512b6007823f06aa07c4121822b0bae12b441c877709623d4a256d36909fa46fc35391bc86ab0b9c2c38485111a003c11f82430b0a15fc115800d0bae22641aa84631ea614d42588771106616ac2c984ac896344fc79d44ad8c4a1492242c00f04863e22209c717082511ee1aa82e7113111de3b985070e450d562c3835488e703dc209441d8d4e1ab492d43898712127a027d27124ee49b40d29122801f013c0078243083a08fc1eb822b1eba3fbc7ca84418dde3f8a20ec243001e2a0a14bc5850b0e00342b0870f2b8d043e20d84a0809f003c121900a805f1fb4285400fa85a090c2c285870456175c007802f10160f5c229804f047e043c6928f631fd214d40e1c1c3227d043e2eb810f1fbe3d047ac85971985069601b81a4821f175c301404fad6e12cc1158f991e92404c7f98fe71ffa081c2f884a50e2e325c73387f50fde0f941fb87770fba360c57f872b1f0202c44ea8f60805f090c01786a51f3100be007942d0486175c017810f052e360446c843b1ffe3d045ca8171009d0a5e2eb8243001e00bca16822b052e2e5420e883919aa3cca20ec5d70486003c0178171089a013c5ca410fa85a15aca1681a901d200c40b8810f0e86212c14b86a70b7d0a5e7cd80d31fe900bea16822b1e363cc42988b9510721ddc89f8f1d11b2180c793400fa85a090c11585d71456580c14b823f005e003c20e8f1b1e4e3c7422080e90a6a07f46438c2509f61db428384c70f0d10762b58171083a3e440698fea883b11040748d791e9e034c7ab400f801e3ff47a48f2f1ec211043c58788882710741d784130c5e11ec25842978b0a114c3cd80150b0e15fc006869f175e571c23d870f052e2f2a0d4c43f088234920d2c72b0eea1d0c3b687ed035206942639358883f107c2398c6d0802102458e8a4b164911ce20084091662292c5a4441f880210245858a4b161d106e38b820687db308c49743eb8b0e1614b83435d87ae1752181c58707da17ec006801b0ac21c5c181401f8b0e14f4ae383ed0bf6003400d85610e2e0d7400f91f92b4e3e421aec5870942424200fc22b006e007c7464303848655347c9401f806e08ac0fc858707da17ec006801b0ac21c5c2eb801f094248b200fc5350ee220cc3f680e907da17bc11584fd060613ec20d84c7003d0c0e220801faa9a48a200dc58707da17f42f7853d2b8e354c11f822b0db622342e385c906ba090c17382ed093a11c418183eb1f0e4ad4275801b1e9e007c90091db23f214d411386a323560c54720401f87361db47c88f350fda007a181c3ed0bfa4c5429e8d53178609f40ca9489060621e21aec587111a090c7c9435b8a7a5c1a1aac52b0e2e12821a9c5372c0d0ace159840d0e061c9caaa4281939e0abc545426d879a2e42127c00d186d041613f810518950606b8d82ed06b621b452294dd0302093c03b841f2e3618cc315835d001a0b5c189830904da1afc1408bcb06a6156cb628d4284db5c6c127807706ba2454136428186aa240a01ac0350501112e01a851487fb00d41fe4439806a54fa219c0350ec506ae01a81aa882f00d439443b9806a209a14bc6b70d6a0a32127d71b0c6a093a129c5b31649093e20b824f11d20d6c44c424f861653b4b8d835d0866107c1ad822b02ca10e416b800505da21b412785cd239a570c1298297163e2cd45658b7e84a7094c9004297abfa0a5a1b5d097089648ca127d71b05da18ac1ae94ed041608e41b58473049e3d24afe844b2609093e20f835d2e3618ac21c81650d3608ac1ad843305ae0bb4436823b04720daca76820b08e6093c6a28593000a189c2d788390eee07ecafe88a2849f0014313820107723cd422591110d7a093a239cacb0f4d0dae11c823b087210cc115836a84a708048d583b923b6441412991fc86d75c6c31594ed06d61284952436b86b65c6c176886d0c66188c1ae800d08e614941b58565040247fa239c0050c4e1a6c2c985af10721ddc0fd8f5288735c6c16b96668867107cb8d86331015107e1ad971b05da065220bc35b03010fae1f588e522090fae01d803721110f06204840b168d0eee44c8a1a87270174a9643918c12243a1a9c2b1287a2a32198d4ed09410cae4c188a903a2437214ed0550bb6415a125c53d07221492071cb131696)) (q (ReplayFast.packedGroup 6 0x20c0248569020250b408a84f3057e1bdc4c3913116e1071e71480050146002cb75843b1fe63d5c091c2311f69044e002800b2dd610ec1eb811306fe152c2ad838d038e07a490d9211243e048c90b438d8b021564b75827180061b04610882f04e10dfe001853f062216221b5d2750d4e49c2089c0032dd608ec10291cd1cee0a7cb34811310d904ce0998c7a86bb14fcb3f946f0b1109c6396827107fe281c5ff8c631ad2313a138c9ed17ca30ac6b48c1681470014051421794aa1aa4138921b15b24842051c0a31c522104115853f0ab650246b88618821728a4b838c572d6e0a42051c22b1c52002c29f83d701465aec08594090b1e50e42c680350aaa155c002800d015208ac02486af12960c6c35386ab1f7e0b440ad410b800a5bac32b822b1c520f5c33b867b042e15f49c48dc9128d028eb75822b014619ec32b83d7042e5bac3928677021617a210bc53f0b160e94087410b845614fc2ce875a814708ac29f858d0aaa0f5ca1c80350b1e17a438b875a80fb5c94392858e806b16741f9400b800a00d4714901307ae3fa42cb8d2500163d8c01b8c250bba3e6a01ace29285a401a005ce291fe900261f181f72c5e416401992f703fe4be42ed8771106613f43ba87310eda1de476292f300161ab493b8ff500860b94692817101460344004807d00e200d402f82172339002e82c92f303ee00cc97b962f03fe1dd43a1873106ba34940b880a30016042a1aecff507c61d049764303829206ac3d6832485630014b4d42658372310a0cfc3411169066e2ac809e8247079c0cf409f944a000c1f44067882e371200dc2b10c8a1c5c00d8a8d0eb60334a1d951f18ba179c04f81230b1a14fc29e808707c6019c0cd89f91319066e21d84a904ca0caa091cd630eb5027e15897031519006e1588a8d2e060ac4546938905621b5c48a871703360ac438b801b122a1bdc18982f700ee00142b48841060a0abc4ec8b291656236c59289ad1aa252643ca81a71eae3fcc7d093cb0be61a9c0f680370abe027c091419b95322a7c548819b021a268c18991a50fd22a3a00dca8d05621ff404396ab18325b1403b8313000a56fc4f0801a85ff31347e84265ab7611e400e83af0cea125a11fd2f10d524bca0f7c12903aa07ba104d4fb0865081e634841083df10042e9410f8dca309a071c401019f2f9415a8c2880c7018c067401b951e5892007c5e7000708fc00d810f0006003c2c3856904862e84172830b05da106c1dd8d6701c5006e00d800f03bf0b9413e410f8036077c13b827d0b0e003c47a810f111a01341f58115069627dc96541df8b0e003c00188f52e4a043c446800d08ca316421d804d08b6006c1f585690bae08ac08a811b13ee04345828b01130a1334349930520b6456c770930725f6206c40b847f2cf61a7430688551002165c2ca876d07fa215c3f6863d0829006e714801a80d300042d3401b8036003c00185850afe08ac034843b03be116c23296b70f3a4014174800d0bae0b5430485250b2635fc7ad41df85d2175c0ef8f5b05da0b94530894516f2321a034c003001e0ba411588f505da0994007804501624d7c47a80031475006e007857f0006161c11580b30036223420d81ef11ea0f64022800d01220d74a8580691d16061c25783ac83df0ba421d8265008a0f5c3ce81ef182102ce9ae83932a5a016c059400f847e003c001822b040e007c2eb83d71c52401429a820926da20e43bb913f1e8507be006878303de108c63d4207800638a47ad400f847e003c2c2857f000608ac21d800d0bae077c23786250a4a164c6bf8206852f09f444b4207a26a323483441dfa2be2984952400f8b0a0c0c405809d03be003c2c382070e1e08fc20d800304560a5c17f89af166a472459c42ff81620f641e5837f254229848ad42978b0a0c0c40581df001e161c103870f08360bfc1ec83cb06fe0a5a17fc30303be003c2c382070e1e5adc20d80b129360bfc14bc5850606202c007879d0b0e223400190dd25420cac222829725f50c0e2c280031c0a0e541f141df800615fc0ef83a7003e000c71496ec83bf003c2c3879d047e106c44685850afe000c006822b2cb60a5c00f880b03be14944c0875b015202bcb2596e707a20f620efc1df085e0c0c3ad8980860702a431683d8803f38a4702400f847e000c848922d0bae08ac8878037001e175c001922d04560c0c1b5910f206259ec3b8883309fa1a6c3ba838b2122007c21d8bc724510dae916910f0a6a42442eb83d70386484a1aac5350e561a9cae7430380064244916823f23f6443c29d80030bae08ac89f8a610ee210ec9c888331a3e0c0a132cf5b14c23f22104ce291fc1043e121801b80063e4a007d22f0de648a2001c10f000609942c3822b001e006c530843b06d6223423d401b801e000c132822b0bae2984643843b0d36006c23d400f84ca08242998243047e043c05580030b0a161c2bf800d0bae1e7400790671d56164c2928355111a189423d435580060b5c0878265047e4404888906101ce1e3c1739102841308fc87a410f85da000a007c0030b0e00345d78455052d000e1aa85870bae090c007823f04ca043c1048f4f111a07c42c2857f07363d8c61e8b95106220dc3f687cf071a4d6c0018f330826127c7ac84711a6d0e6e121823f021e3d821aac243047e043c7a785870835) (q (ReplayFast.packedGroup 6 0x2740388e290d32179c0b4802508b256dc0218205165e26cc434935d01b2121c59f404f800a222c0b4802508b256dc0388e290086081405885e70d325c24434848724de013c087887d01060e7c10691eb004e07cc4c3402583520dfc071802510d233f40b4845b08c200140388e290086081444584870162179c34c926f23d6013c10684f310fa020c4c3839f0dee2eac92c437f82d2009422d80711c52179c087869924da49c493b860324e906a601280b301c700940b48461000a38a41bf8076804b00940388e2902d2010c10280e30bce1a649378e6d035201dc087823909e64d74434808310fa1b64b25839f130e1a845b841a9804a47aa071c02500e238a4937804f8bce3082012c17b000a01c471481690876114c6ae8ce31cb621a402d80250bce06a2012c45302f610ec027848f0d82114c98d85e711d6043c39f827d016202741eb8083004a038c1cf8cbd0f861d741d2840113d10e96aac86a1034229d4aba8c44873f2fb44ed961917c106a6610804e80e306a402183d700e106a600281a8872706c4b8b41a982d20e3c0d4804307be05a41c98453079a0f3c1028869150106a60d4839319ee127a0d4c20502d20e4c021849508c206a41ce88691a02317400c839b84fa193a0d4c169072611840d44393872601da1cac5350edd0e4e1c995b5052d0e4e714837f84561a6493f904124fa4a0437a912480e320a4038434d80360162147c195192905a602195a72b5633dc434816902f61e6c2888d810d32179c475828f07ae065413e912902190a3e360807704560e74102804707be0a3c058822f06160fd4167945f0b9629ec44484cf03950a3e5a78b4d15e61e3459b4169808603cc0b480b1016505a603b80432b4e01c41478393008601c402d816903920784aa68cf7041a1b148f5904101a6021c32d89aa82d3010c990807100be4d74434874102aa08ac3628ea3230a46e492f904123d601fc2cc8168851f01849319289076a49d2139c6a709461342120c53d00c9016602c921883ff08ac03b8ca0829f5bac0a7412d8cf62ab208fc66f013e09cc49240599f1e357402c834d00b247dc08f908d0876113c9108673093a047c8468e2900b247dc2228a53242d016608f95b71606357408f908d00ee08f488595b724421cac3b888330eda1de438d8e29243a14bc01b970922e6153c09684531a4e481490f80591c1e08c48f481ff0cae1274238839f0ae631249b6828e825b357408f8077047a56dc096921a823f00fc038874100ee01841bf8241221600fc00e811f0302486c11591f714c22e3c21e84490006485c2339220848309046c08b8e86ff018403b843b08c247dc1bf8241171d0dfe03b822b19f50d368fb800519f507fe0ff8773105656a416891dc85ff156403242f9a88a0c5a178c2631ae63282163c8291cb50a4617893f681bb076c05e80dd275902ae01d80aa807300e401b8f5284e3145c2878064842f0bfc7fa41e98e160be20e3c1d90e06135a0d4c27d0036193a0a7c49b012612840a741939b221caa012c4b5004a12ca0b5c6d709ed056e45792308267201c09690f120ea176c97c81a525c504b690b922122160694846412384de006a089c1a92606113486c40a3803a4f8204dc0372bfd01962c680030b1100d60038193000e00d42eb80031c524f1400d8f9b1f323d3c7c38f1f158250c201ac0070a7e59fc2c78589006a01942ad8e29009a0a7c65193ff02190196003800302d600d48e6804d0c9d00d60038e29006a50b47024035800659fc29f85890ab6001c2168799006a27dc032879a806b1e6c08a822f0b7600d408a806591a6473444d4035813627dc08a82c7045d001e1eb80070016000c188835c80175bac1eb80490a7e167401a878300ca50e40068132800f0014051800b07ae044c09682e5038e001c2c785d70246006c90d92112216487c846859706a9048e096853f000e16342ab800d2e0e044c16880490152056a003ce29000a044c17281c70b9e04b429f970705a2048c00596eb07ae01240018589085a1e642a582712d7609bc450821722b2072c0f4800708a64012138c27101360d3443d4271a39a01e410bc5d12215071e09180a32dd615a410b96bb038e000c185810f081610045d342178246028cb7581c700062bca0f4c6a70c1a4b4449a9150825b5bac39280a306221644b75853f0226048c0248291121a0b9433d8469062204b42ad857d085225dc90c412d85220c44b5b858a8247044c19c80a32dd614fc2aa812326f616340068c370b921c942c88551061a101c8c083c2824714fc0964113800a028c005853f0226048c096c00306221872091c5551c525bac21d853f26f616342eb86570e4a16440918a551fe5044e08986c11c520014051800b2dd610ec1eb81c7024604b42c786570246085c7f9412d800a028c2eb85e90dee1c4c38b812d105e487c643910a825b14fca0486c1014601241c58569003602c44b6812d13f65a14278881b0fae0ef20e3c1c70bd21c5c2c841c78dca163a091d2750246448a089c6c1000a028c00596eb087614fc1eb85690006044c05881c70dd6043c61085890f321564396830b04e207a411782b906fe0e344df8d2307ea038c1ca86a72256069493d439582f61aa442e438d8396261c01386f90cc90dfeae880fd0bc507a6b7580030a7e16242ac872d0162) (ReplayFast.packedGroup 6 0x2cbc5a68d610e4a2d0c59b814b020e1314014808482bb26cc06f8b3f028a33945a68d69164d037e06f89b2825f5474aaa40df81be2d1c0a2855d164d037e06f812f091e39b2097cb2703ae037ca768b4f028a2cdc0ae8b4d0c1e197c64c863f16220c2c5d640df821a037c5a78b27025e58e459b412f825e2d1c17981cc825f133409742f3828a0ef20e6c29b1685037e08680df039a2c9a146c1a70e7107360ae8b47039a2cdc1af8b43098204ba0e6c145191105762498cf7028a3e4a06fc0df168e057459b848f0c9905765a6810d028a041c0ae8b1105e61d2c3df88ad164d057606f8b470e222d34180810d039a05140ae8b2704f22d4c1bb87bf0e960cba0aec68d2c1a582c488828d02ba4742197c10d020e050206fc8d5028a037a180c10d028a19543258b11169a2c9c4568289a57a1efa0a2c1450616006a0a2c01b06220f3c5a3814529da04341978b270e222c445a6870506021a344d983a5166e0a2430586ba874b18d45384301879e2d1c0a294ed164e2d4c180432f964e0ce4180cb1100360c4468d8b4c828b0c04593801b1366075c588812706222d345a786ff079e2d1c6a6832f2ab233fc15c8b3f06720e94307931d028a2cda180cb11003626cc1888b4d164e0c040f9432fa39a1dfc19786fd165d0f3e27480e2825f13a40718cee8257546c09580ef025d0e965a98b1703020cf45a7436b80b209dc00d435f89220e9219bd56d28d5062e2f885310bf24db42de883107721fb43208418830f0ae459141839f3208cc7b0406386d649da02ac11b00aa018c05381111cda062c1028183030e0d7c7f68d39078101560078054822f4e24a3a405585da060c0c38337008a0b54031818b040a029c08b805509c208141e7892706260c263ce8308879f1ffc059c0070ba9018e0598063093a018c33c80b3030e13dc24c40b38162308a031c0b11846062c022820507a204441f483eb016202cc0c583cf05d208140c18187008a07240468c7b00aa018c4c782452dd64ad21f5c18b09260b541028183030e0c4c3e3813909c2023408b43e9831601140c183cf040a061c250867b014e2e7c0e485e701820474065811687a3029c5cf43cf808a062c1028183030e029c5cf8c6503910f0eaae940509d903e638580f8877700b410d89f6863f0b9418f415586960552027c09d009d069621f81a4841f000c10741b38a6a4da20a8c0110365008e0db81508027004c011411f88be047a1c6c03b20510cfe04983e28537123c14d42bb840a159a140c43b0861079666d846e82a710240f2415182a605420f6c0bd1811065e1c6915882f3102c22e40dd877605e457480dd2952285a06ecac7032e2bc41a0816502f22ba4a75828101b9065e54e8165158e05e45748f0f29d62aec140833b01bb03740bcca9d03da2bc40bc8abb032e285c19f8ac707760f3c15d4179832e13a40f68ccf15e2285c1e18ac7050205e21e1c1ed15e2065c2748ccf142e0954563834128762b4420183c328a10aee0cb8a1715ae132c19d912c83db065c50b89a9158e07b456b82658e16500a0f6c4051539065e54e840900b225f40588ac703022bc40f682c509d22b5c264819683db02c45638181119a0a040f683cf04ca3f4c4f341ed85022b1c0c08af115ae07b42648fd32ad22aea158c0b10561037657482bb01b90f3e15d8ae90812460215dd725091e26a415d94eb05010aee56f8129132d065e6778ae882f30d0415d40dd942e2b5c0bc84cf098a52b45788ae5035a2b1c40480932d0e35841f18339077e2b4404e840101b905e656b8a17135205e40a4814b15762b9456381972c722bc20cbc34f101105e656b8a171352041c38b81cf02f22b94a5681ad158e0eb4578880901261f642f683e30672182c207809d02fa065c228417995ae285c4d48107039e0f3c578809307c60f6404e83bf02f21d54400947b15763c3c54e43cf942e0ef456341eda9522b1c0c08af10dfe03345688401016a2b5c57484c9079e02740f643cf8562006a1e1c01b12fa17244ad83bb050253ac5788ac7142e0d045748ccf22590ef678587c30f7251ac2bd83bf013a0f7a1ddcaed12fa0ebe2058058875b3c2c1a094f10ae90b161ab88d282ab0554162886e874b192c476439f8d4e48a2011c023011e138a1bfc5390a6a4be20d4c40917ed04860ed81d513b504766108058802f005c025c04b008a077a00bc11d002d038e07191cc802f006c00b8013002204041858117062204340908569000625ec14b816904f2458c9a482f28243006c1888011002e004c08b82e5010e012c01f80450202091410581a90bd6048438787170d9906a600d831106160dfc4bd41218242043400d83110616021c2f5870f0e2e24fc5ab893903523204b0a8b1286ff05a400b80130022040408b8297024223820adc9b7169e2c6c5a84047801a011a09fccc902b5037e20480df2af5038e00d80e3161a006c1858005052e05a409f833903e6589c593413f90e604fc105951f13a50a5e8c189b284f31c143808b2683530c4444680030bd61c5c0d494c1136106a6188888d000617ac3878717035221cc4a741a98622223400185eb0e1e1c5c4ec88d310e6466a0b4cb09056a2c42071c31112f5036622e84bf14062f6c8e48a3e80e309e4349404f820205c4630402582d20094232804f2b6e001414b404f809e))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac157816503b6003405d8a05004202d40d380bd181231741fb839704c230c40d183cd04920b4c3608339132d09ae157825083db2f9c1578c4104a2027419f41a397ce0fc45028d6103d902ee05d80d6833b2f9c0ce81a30176008405e8c092a062f14a8f820b2876091c1358a6d06760b645dd8311187d09ae0c08c4117ce1bfc19e82d906e9052e0a4814b178a30d41a587d50c020b745d44257881230ea128c55d1875092ea7392b4847b087c4e384a51e0108268a992f725c20694977408588a611e404241bb834a413a0becadb1f2905de29f82fe82ab092c334824082570f0402c411b8ab20a42075c3d707e5020601489a701022acc093812b158a03ac4d386ff24b1020609580eb01022b5408d8ae7099244b4562411b8256046c50a817702fa2ae40aa80eb158a269c0ea808115aa21943de882d09ba0c3406e415581d6020456a84c30d622b8a095c11b142a03ac0408ad5158a0cf455c812b02aa1f544bb8ae3098632cc6778ae682fb046c6598a148257269c559812701d62b1419e8ab90dfe046c50a817701025bd4b7e874712ee0aa43d087f903763f4c12a83350256220c0df8ca90dc2123456e411b81d6046c1a08ac4823705dc4d3808115aa041c0bd816501d62b1408d8ab902fa0eb40a58cb115c505f64bb801716be06ea08dc0eb134e020456a811b158905de07589a701022b54014835706962b1450a8ab902371bfc08384cf04a103ae57780eb06b22a6a075cac515de060450a89a701022b54075826515cd03ae5778181142a020456a817d158a269c083830d1566049c0bb801b12ee046c0758439157105de577817d0c56060450a808115aa34ac57184c50e1a32dc56289a701022b545778181142a041c0ea8ab92c8605dca09417d95de269c0408ad5158a060450a80dd0e0a041c29689a701022b545628aef0302285406e826515ce25dc075877d10121314571411b818625da040c11b047a2bbc04089ef15cd046e08d818b1429046e1a6835101030204388811b15ba123c279411b8102269ca768a15012611c408d80dd092a09aa08dcac51ad205f4350408181022bbc3928ac501ba269c12b8add04122b3c6b08ae3098e285408d89e3003635a212bcaef01020a6c2478ae31cda131c50a4209934e1c943bf80dc82fb25dc075c1650036030c47b408181d6082450a808102f90826075801b031702c4162408180361014040417d92ee03ae03b8f9481032b1457783410dfe10ec1b181cf11920a14571814b0d02095c04086cf02fa1d54400946b138e0efc1fb8acf017a062c075820884af027412b42858536358456e8acf0d220e6403b8fd684af01dc541423d880a2a6a10fc3371e1506269cb8f9681db03b42a94185881600a2076c215139901be15a82a916cd019e5c78dab19ee0f8c07680871b565c24033839d007a0a6413786e30db61afc10f80ed010e24ac6d58d5d00ee08f40c280672e120e7401e829904aa09bc25380b104ae01bc69189d703120b8452390bf06160ad45ed81071479095e006843b0c6229844bf89d681db36ac9ae839d00ce00340768076843f019c0068dab00ee22341ce935d01db0eec01e83e280cf179c6d58077003208f40c297091aba4d7431391cd061607ec0139159130e1db43bc8797043e182c2a4825700ce09dc2778d0c80cf00ac02981d5024e18fc1b381430e8e1e8474495670be6412c6d78285050e019c1dc80ed0585095e37b86f903960d6415d421f9b56357403b823d0c4e06140fd87730f6a261c1858027024e0d9c33182e7094e075467f81430e0a1be43808747068a2dd46a680bb0632105a037c06f07c5028e23c80a32b75076662e8bd0839b09d40ae41c78006539c10740fb88764d7c51d40c9836a5c0c2e4815d00065adc0648a4d2a3e50ec5048d6306c2095c28180fb2b360034236837c81f70324a8f815d2e06358c281827d00064e24a5c8a4d131603343ce85c911be122405880fb0a35032600180c91c52071c00289470b223fb20e3c0c91c525c34b8197070a7e1752064d70d02ba4e24a5c879d036a172446f970300060324b839487110a08bc02589df1c910326b86815d0f3a5c0c2e488df268a0324002827d015e221462841b585ae14f42e488df2e06000c59d415d836a000c00d8e291f3219ec138813902ba175c0e3942d07da0f8a0e3cf87000a3d3c79a8321006e3c7c6248c831ee904e6001801b036a0164a54875b1c5219ec0ae800509420c4c24f811b02720d847a78f3528ea1d4c01a8f9b28ee3e220dace290006006c7c9415d8006006c0e3815d287606d20e3d7030006006c02c83e328722ab462e93450eb606c4a56415d8006006c0ae951f036b01643ce96b707de1d6a0aecd4f2e06000c0ae81b5045e5c0c1ad415d843e0c4a0a2d15700120162094c8691cc1044e2ed814481d303a4701916881d338a40748129005503a698992f901d20ed496640e9825254b406f93112616057469393031a4a03a482f80770456044c282415d9c524c4c95983b725f104a603092cd1c524c4c1da92f881bf14d4a934085874e0ea428c80a2805302144d98029168e076406f8b3f0252071c1da880c825300a45a380850e06037c59f89b303b24d3a042cb4d164e037c59f89b300522d1c094955f06222a6a014c0df167e26cc094814502ba043459381ef1ad2) (ReplayFast.packedGroup 6 0xc1442789711f4103be11580ef22a638a4420812d1fd903be2b482672e12328206cc58b2e06019206bc3e301ae39947e240d79f8a032e71480668183075c09387e105bd02be279839309e902964e5879a80e3074c038406f80de2d84156806f1779027e15b828a812b0824867407b871a4daa011c27d02b9002e1738e29001601ec04a8023021a0bb40099001030a49bc0b990ca812b004cb928c1080f701ec17682d7000a19c429e80650aaa1464714970705ce004c13e80af012a243c46f89f70a8a06e407f87110792571c21d8f5b1b523f2204ac67104e20b9c29e80650ab2004c002888b04fa09d403d82d71c5209a42ea80951a0a13d203dc07b001638a40098c211fd901ee3388003062614f4b838753036e008c0f1800b05ae0014032855705ce06d413e888b015e0c1a005c2e7000a027c44586710a7a5c1c03d800304fa002c1768e29040a1d4c0288926813f01ec173815c80f7027c338853d2e0e547c03285550ab238a403d409f80460c7404f899b061619c429e97072a3e0b5c00280650aaa1564714827105ce0814009860b04fa222c13a809d04d2180405783f908fa06e475f8f9301b22e345b8915901f20f0a04fc6710a7a004c2128cca80f7008c00991cd00f60fecb3485d480f70bb400282e70735008e338853d05ce0bb410297070046000c1898753026a04c428e80a50271008e338853d00ca15542ac85191c525c1c17382ed10da0654b7483f9121e008c060807b0239026600180e300b1004e077811f0232000c513866f0a7a027c13887990c3a156c092809918ba0f8c1ec801307aa02b44f580f1054102b60dc81b102d612da04cc66f0232000c29e809922b2047c51380ad1996032c1f140ad8cde0464001809922b2309c02c40998232000c04c8143018203b48e680af015a2dc433780ef001a14f42b482030616035c24d814108c6065c0c38cca81af046400191cd01ae049433782710a463c3cae641418396261c37c948f2ca605020a1c1190006473406b866f04e2080c68640d78152051a056c66f0232000c513853d001a049404f848f124a09c407783e108e9026609281190006003429e866f0c3a09c404f80ef023e289c1f183d90122050c06b81e128e202b436b8e7301320f540c88ccb05b62c8a0a1c119000601640a1860b0ad2020c32f84010281050e08c8003023e0f8c3378a270a7a332c065c0cb00564ad20a0cb6d17c212f44e841258cde04640018143024a05048ac4125813e03bc08c8003144e19bc2ad800d0a7a18741388124828305040a180ef0232000c513866f094209c4006853d0c1615a40a58b711b1e11d40ee8027037e18fc6b286588297050438185690cde046400184a108c6050c305959310b2207c8e6863513c6072c34980ec8283027c2ad81190006003429e866f0c3a09c40778a2702820496092829e828315a433781190006289c250814b093e27fc0a08d8f26962ec20a5c1190006050c2b4866f144e128438082ad093e27046c7934b16b1051e08f83e28287016404f855701de04640018a270cde14f430e83891841050608c80032d1504960df8475093d03be08c800301de14f433789a1028217fc22a83590232000c513800d07b20f8c054813b0b4a049425040398072418a0a0c4550cde14f44d08119000605040a189990a4620248104143830231d20a0c4550a7a19bc4d0814113320054b0183e282830464001866f07be0f8c1e595b50126148c610828e823314f4337811f013e0464138858f001a187c0a082e705ae2684176819b07b20f8c30880af036a2aac5918a76828315542ab838107c653a499b412590121c4417183d482330464337858f07b60bac1c381cc82331154231845f1c5219bc29e819b28120b5c17380050876163c2eb889d045a29f41c68a6103f21dc441981190c763f3a08ccf7d20164904113929c81df19bc22f814e81af118c1988924819b4e049b540bf801a1c3c2f485c30b8a34f430d82408177113c2b640b597ce02ec04080b513e102ee0148be7062230fc05d87bf0f461f0c4f88363017e29b40e7814b06162ea4093819d035502ee38280bf14da073c456958306ea222405d8c40817f27c40c08c4117ce1bfc06680b5010202fc61d940d10361d2c18b80d6817f2f9c05a808106222f9c0668c3f0b665b4444480b5010253b462086ff03aa0d5c2e5813b178a091c19e868306ea1efc3dd874b0f520c94a3e81a1186a365c08080be819b095c67280cd111203ba066c181188201046b08c350d022f9c4f88ce5187e39b424e94710db602d404081e103b6033462e824909020dcc0e48bc5028e0cf45dd95590f76049c3d48ba9064a091caa340ef97ce076c61f94d70f7e1d2c4f880b501024dcc06bc30b1751030e0ee8409281a0a345e940bb8186336205ac2af04a2035c53680b5017607b499687c12b05035e15781db29da310437f83790f7e1f0c3a5873b0286069c06b80bb0232302401482af03b629b4a768c410dfe0de43dd87a90f861ee43df874b14da53b4620809d12d632cc6b08bc5179a0f7c61a833d077e0534255947d2b02265c0a080ef024a00c40f540bb855e076c0f686ff0682560c3e187bd0f7220b408c8c091ac230d410f84c70d021b5411e40b5855e076c13580b5265a1f047858371115a310419d8c3f166e2f1431581c0816b)) (q (ReplayFast.packedGroup 6 0x1fc6884119a64a045c5dc811704c604620c3c18701ad045e08b82af080d045e203871305520456019840127124d1c55240f581ea259a001c2e900060b9401140038cf6000c02a8045022a12845af8717022e1f1a08ac115039e000c33d831305aa1fec0e481af06110456001805507da011433d85c90626045453541cf8ab6000c174942d0446071c18283d905ca2aac0e6411780060aac08b41c9a95a127a0e0c87500b102ae14989ea807302ac1c68038837f35048ea41bb9482295c4ce8a97150d06e644894b0836f4dac3b888332bd632ec8d64159806e0332006c00d02b105560068154836b00341dd41b3801a09b20d5c00d040d069e0068bca8347003432441a1801a11d20bdc00d08d905d60068926805b003401640cd819a290a07ccd450b3e240a027c5db172900ee01d80051ea100ee7da80f9009e3ebc01d8fbf00163f047dd83530f9620cc36e8f86809f05d40fb81a102f6013c7dd41a181f250b47dc417581f205d40058fc082eb182c00340f9807a05d47c382331f6a477c0fb80f91f7e17647dc887f1456307c7dd8fc10c063eda0bad6c10bce00f47df81131f0d013e0278f20817f02fc2f3412f80aa24ba053c9d9127634b40978252811b029c0f1808c82db09c40ba83d482af07840ab835702d904bea21881d265a04ba0cec3d917e20f8a0cdd23724721a9c91841978c6a56aa0cac1930a0e0d520c8d113076e4412027c27d009d00f67de802507c63ef401e8025298e019a0c3c9f30886113c86440339ab600cc7f7411b87de0322019c03301ae046c2f381738016001a096ca611ead00ce019800f0bae064401d812d00c601dc7f98ff50892322a096c00b0bcd046e0b9800504fa00ce0028d5b1eae179c08d800b1ab604c4019837f01b24b043ba812d032a05c47fa844d0f1504b608d8131006603642f3800b06fe4b043b888330bae4bc49b692d10236061c0028173001e25bc1b5411b801e046c03b8ff2823704b40c8817304de356c7f78f790076179c2eb859904f6046a0c8c005001e01dc7ab412d832204b42f3419181b2035c0b9826f000a179c00996eb07ae114c0ca819109a645520c8c5d706fe44fc3b687710fda20cc0c892d525f24bc428592e2832b00142f38e2905ca173c06c85d7219a419486886f31a49018e092806283234db40d991c4805f00bc41840338bce06440198d5b28ee3cfa0c8c00b1ab63fd2019cd5b0066179c08dc00b1fe900ce00785e70716001408d861f0a760e2c09880331ab6175c6d4936b08861dc441982e503224d9c7f94191a4de2274788926c81e314bc0784187800a5c0c0c3417382e6179a0c3c187032203620c3d4eb0bce000c06e85690b92016400d802306d62f5419c824704aa06545618aeb156e076c43287bf0f7621543d482fd295e51f45698a13030e2b820cac3390006006c8c083571631046e33d85830e2638a4001934706d60f7408d85d4826304c40c8c38b07c504c68289057032a0644009813120a9065682484df0323064400290248323416403f9019209206440ca90552b4e3c920cad057032a036403f90190e561dcc41590530d4e064c27f85070ae60d520cac07f0d1e40620c8c0d92092114c0dd905282630b9c0984187ab2e552c006954907be0f8c1e9838f0a4a061c36b84271ce6116c71d8c6b0bce38a46384187ab2e093c2f44183aa3e04720bac20f0b1d05ce001834c81bf14e406f415984aa0d2c0ac815104b905ae6ae814f988e3f2205dc0bb042d053606b843d089207449728f11042d052e1958966828f00144a341458d5a025a0a1c6a702f90506a8f8d0c826b060c807411f8e1209e459440ef8ae615dc06e407f85ca035c06c95b5026a049406b80d905ca04d408f84612b6a36040a083df028603bc97c92f122aa21240ba87730ef61ed403f8347239e0c5413e93d481df047c2308d81028204d4a1680ef22a604c602c85e704fa044a077d5b508c236040a1942d028a59ec3b987b510561dd44088c8728ca141c45f8511285a56d4676814701de04c20a3c461285a4fbc2518d2102ea0d2426a82b516fd050ea16902520ae321c14e8058828304d408f84612b6a360445f85110a4e0f5c0a092f922aa4bc496a8143239e07ec3b687730fa620acaee8cab09464fbc9714143823e11849788d8122aa56d497c83d7026a22fc288850f0a4e07ec3b9882b1956051c9714141823e0f5c23095b5026a360445f85110a1e149ca16814122ae0f5c8a49151267e20d4415814321f6052c8a6843f257d052e1eb8461028f03dc9f7945f1a7235120a1c50105aa44620a0c483190e1dc441985af0b2e03bc9694135823e11846c0942d224604d493a8699190d04d6ada8062823f56d408f843b08b649bc096800525da049409a8ab1229e4b7409cc72103f504d68a9813106fe31da098d2f725de32ac970411f823e56d447a8d8125da453c97586a9190e4c2402c412d9c523fb2092c769047d047e0128fb880fb01f4ae24119a6120202085c53f2e0d019629f806481ff013422d8c2d26bd03e62f382452d1a0202078c52922a903be2ed805881b3036417280d901ae03c4077820505aa002c29f8073021503c60778e29088d03be00281fe81b30014077822b01ae357465088410a7e156c06c40ef8456035c00280ef00ee08ac65088411e7e002c9ed8ff505ee) (q (ReplayFast.packedGroup 6 0xb9428696bb061600ec691804b045104e67e38fcf19be180c7e5413785da033c09b900f19be04e43548bf882730ba40678123026e403c2ee84fd10721ddc643824d12b904de09180cf07ae28ac06f8137201e177427e883110721f4c3bb936b0802217c7f24137819e28ac80780cf05ca051401e412385d2048a067c005019e048e0468f4e819f001409181df05ca033a096c00313d22f84b1c8a62819f033c07dc00301f5033e09180b10006004c36080cf03960014091888b002e50b4a1980ed010604e41ec825b2b160f54b538003130e15a4080867b05aa456437c913116e21fec09b802702f60bd444380b4819f000c11580130d8200140918275002e50b412a812f2a3e19ec02a8799286604e4067840101ae0534096413980061b040318d23007504be00196a6824703fc611812e81ff50b41f140c998fa019a046c0ff0192000c0468181024607dc03b82ed05ca20bc188827d041a056a046c0ff011a00fa091c0ff011a015401f40ff85da07dc07f8c7d1c52483c91c811b0766480a08dc00300ee0bb423082e5073a00fc41786c1062207ac106969b02b503fe1768f9a817f02fc7cd95b50026482a05fc059006614c4498936b0ee220cc05f85d9172a3e5205fc0bf285a3e5a064c00300b202fca16808d03ee182c0c480b5005203fc68540bf9f1236a42248f94811b10ec230808d1b523e22046c45708c210ec019853100ee08ac53091fd23f21a9c09c40339f3200cc714923680673e64011922d18fa48343a083b32401008e7cc800fa45a38a403b822b212e48dc0029115006e369c91b8059001e21a457c400fa402425c9ad923b002648dc1db80588007003c0198313017e08340028033011a000c00785e70f3a008c1688f7f107a127c10740bf8066179c085800307c502ce7c48f4f1f26357c6d440338e2602cc2f28d15001e023405f8591006502fe05986e30b92082413140b39a2a0814007808d006616442e486e31c5219ec1048146811b02342f38717000617a42e2806507c50236b92867b0bcd01f62ac827102a9000e0078077000500461378c828007179c00580070bce004433d82712d6e01f43ce811b000a073499b8003001605745be800f062501f600785e7002219ec18985e7002201f42d680b3011a19ec250800f07b20c7c8108c1f02d902ce007879d2d6e0fbc050824a80fb1e742f380110cf6231410381af295900461098011016601f42ea40b38bce5c0c085407d802202cc109800f2e2650ec0918f92802302fc109800f0bce51d400894e700fa175205fc213001e179c0e380a10066002c05f831b200a0e7c7cd40b38426179c005800f0192539c05940c9a9d603242f34213ae4a00cc0078213028e1642109c00f2a3e083e0508f928413003c389830d0581081e0079650840b1c4c2f441ff8d5a1aac074406d82e201b20e2c3e50b2e08cc6ac95ca83571a9c0d541c188c254b401f822107bd06ae22681c0829b053453c412b825606ac39b412b825607e41ac8093038a06ac1f180930926060441f93f518cd07160d58093062207120d5c31101e904ae18881f906b203d409581ff035623a20ffc62b1a7907e631586c083db14dc694411f8bae047a0f5c0552cbd06ce28781b282a300740a841e1919e05da0ebc0f512f9074e07490128033006405041338ad204ca0e8c22b05e1073e1b2830281e703d4679403f807e03ca0d9c51f036501e61378078838314d4a18847728c9063651586c082fb09141a84175a5ea1a9c97b404b809600320b9c0d719c2110c7f5414b8816100461440bb9c5202ec06b4117899a4b9a08ad0f103824252050cd6b014203ee07a858e8143006c05080f5000a045416a888b00ee005c07d879d000605d42ea94e7240d045608a801b001603d4050800504ea09f499b8b7d0625045607a827081f7006c050800504fa05cc6b540e5a886206c42a87a30e06049cad2818d06f62f4a050c14b014225dc0728aa90e2e0452072c14b003602841ac81170c8e22dc459817d01ca03ea050c0fb02fa0284154801b06b223ca0bec14b00360d5c0be40fb8296006c1a580fa814303d40a580dd055a020415488c1117a269415180a114961084019414b8036255c323835706960d6415282af146223cc5b081cf0142292c0a58b6c839f241448080e483931a0c1b487a907720a0ca57417d941a0aa4508414b880200ca08bcac905522aba07dcab505522a8207ac11712ee006c158801b01ea03ec08cc00514bd03ee08b811902fa03ec237814a81eb03d40e48cf702fa3ee20e4ccf702fa046400d826f1952175207ac005003626fc18680fb02fa046408b8339195a1c34315867d12ea282c3c094150d0e08bc0e4828101ea507207dc17d0232045c00b82ed039e03ec4b341cf800a046400d811705ca26fc0be843b149232b44a241c9a64a1564a8f889e82fb05f408b808100ee19ecb46417d8cf60464131830d264a019a08cc30d02fa14fc08c811711b9046608b817d0a7e08d40be8677022e09fc1c58005023206640058e2918ba0a7c0d884f918423d6c06c807f0b9e0dfc0fe876d2576084c8ca417d82fa046403b8fd482fb04640be414389ca050c09a417d800a01dc3398937123a045c00d96bd13ca1a9c7f7817d0bba020208cc11717724c94131951f0716046433980850d22124c2488d1712ce) (ReplayFast.packedGroup 6 0xf5c024826b06da063411183f7058e02840a2809e8033000c5158018807b113408a4019812e01cc058801901260f5c40580e90a1a031c020803d007e012a01ec097011200f41da810f010a41cc1b7410f812e01cc044814b004a35740ff8139258d031e04b83d70ae20fdc43481368033024c04b808907ae117c24a848f050a03a4087857107ee031c00c96ca821f043c01e85df08020824103820f291e06ba04bc013000d0226515800707ae00140018a2b00e6022404b81d10446095c1fb8245194e076418786c2812f0b1c1114089945601cc00180b104de00141eb8093012e07046ae81430112168c09c80e90d4e349450e85ab106220e49a087d30eee44fc8a595ed21fe09fcaee84c701d903a609f83f70395022604b8005011245941da8869228d0226515809701d201cc1eb81c10126000c058826f02f20ed40bf8183011221a48e1418390d24ae20bfc86921810226044859b109e1ccc8e0876d04fe1f4c0e580ed078e0f1426383e5258e5c4c8d04179a5b6475487391c12e12468a0a1c89120ea177c2ee811507fe4b6c8ea81bd109d025e0a18093145601cc0e5809700060516653814a8287001404b824507ae28ac04983f72e26052c09f413987ae051409c409787ae0014001826f145601cc049804b014209a413f80970286020204bc89120ea177c2ee81bf022900f604b803d0d561ab4989414b923a24dc3538d18825f17cc0c940f9a9ba536407c406d8a6201b202bc01300ae47fa075c00700e5033605a8beb0cd6303205fc0b517d638b4606409f8812102c0a5400d862200340418237037602fc267817f0eb21d5c3ae88550f7a219c432809f03e902fe0b680cd11c20472059c60f01c258e40fa40a380b2028c9058f93050a06240028f4f017e00a408c803305163e6a051cf9300b2028c11180cf050204bc33d80b30506060c29f822d02ee09b413080eb16660f2c63581791f29028e019800b00b23e4c06782810cf6057412e822b051e4ad47b98f4f007207f43ba881103ca028c5cc840b0169079612e843b091e56e400e8a61240610ec274803323fa09cc0f2428f9f360a3cae284531e6a3d3c7ca81a51f210a3e7cd804905150a3639295c485173cd47ca8f4f03563c7a059d20b01663e4a143cf9b1e6a4d6c7c440b38cf602ca142ca2b00e50a0e135805881df03bc0404185a61211aa001c003030906ee00181ba8503000c31b41838006060a037c00300dd02d600180b48103000c04041138006044a0bcc00302f109ee0018c0e8053000c014427980060a5a0b4c00302d1048600181208353000c0d4415b8006056a13ac0031a75074600181d084db000c1ae410f8006043a112c0030449080600182008083000c020426b80060f02079c00301e503b600180ec84d3000c4f242678006126a130c00319950976001879884b7000c53441cb8006072a12bc00306a1094e0018cb483af000c0eb425180064732127c003133d0936001897a804f000c013424b80062222120c00316e108fe0018986847b000c5c642378006275a11ac0032d0108b6001967e8453000c8ac422780061872111c003184108860018c26843f000c5ba42138006270a107c00317c1082600189e8840f000c60942058006295a0fac00317f907ae0018bf2839b000c5cd41c780062d9a0e2c003172d06de0018a34835f000c531419b80062d6a0ccc00317690656001894c82fb000c4ed417b80062fb20b7c003150d05b60018a0682b3000c5ff414b8006317a08ec003176d03de0018b9c819b000c631407980062e4a03ac0052456444c0399035247200cc05f9095035648c2039c0731f2e01d400083d700b2001401985d91f363d3c7ca808d1e6a06541158263131600b203ac16f006501ce1eb8059006621a4163802d008f05b41da819a8003000c1eb8059002200b403a8001078100b6001811d012604fa000c0a9000a00041eb804900f203dc039845b008e00b428883a3086901e600183d700ea5aec002800100aa016403c896902f248a203cc00318fa32bc0e8817c80eb13d469a84f280030004008c67f00650006019910f07ae01d41f28509002216640668a4302b20004418823721150046008804907ae1e6c234807503ea0fdc1178079236101d602c81472122443c04984f5006e01d4417813f8006052a03ac05907ae012403a8033176614240db8c2502e6066a008c003197201641eb8049006614242878547071e424405a8173027e444c90a819b006e026c066803d236a01d400884f507ee04720b9c5d9006505be7cd86a71f2905b690786a72411038e00180e282bb000c0cc41558006163a0a6c00504e9051e001811c828b14d42ee83d9028a051c71492d926da20c441c87d30eee07f442f83e710d24b120a3c3d90a6a17740a3816f1fc5051e001814520123f5c5dc83d7045611020a2c145076a051c1eb80d32099051e0a283b504661bbc95b41458006177411980810ad207dc0a283d710d209147f181c52e2505164348a8282733d748a88e2922c20ed443491428247000c4c3915911c2009a025c2e9019e048c025891f05f611841eb88bf0162143415583ab07ee04de65380a08097012c176807f0716048c17480cf2b7e011402a943302e62982025c0030246011417480cf026e0edc11985df010209141768055286604e423088bf0556)))) (q (q (ReplayFast.packedGroup 6 0x5bf45ae40218fca007e014801f01ee015c0e283590069007e04a81b70152007c04a81b703b600a401080b7039a183c65980650d060cf41d084c302ae01e205bc01f012a33940db401f838a007c04fc31100250256109808b03360a24ac1408b8616004a032c9b9038e2d8403287e516d101960958b6b00de26e40e3806516ca022c5178f2916c1022e03281c716ca23fc47d8b6102ca1c1c20680c303d2314c108809d006202dc05c833911a61c7c081802080cb015c38a8b6b00ca51c4517406580de2d840e38f0b0f7e1f0c3a5873b08161c944dc809f004100d60fc8035043e2bdc1ac8094806b00d4114855c806b102401a8109042500d6290810904a206040db8265080a008200fc01f16ee04240e6401f80ca007c0a98212803f00d457b803500ca007c34d818b2c7e178201ac03500cb019411f8409043e004c40191a510360ce43a587a310aa0304185819a80cb0ad400f825106ae025200fc01f146e06dc2068a31042a14844c84035881a2dfa00fc01f006a087c204819e806b007c0ee8f2905de2dda00fc1dd0812004c1288203045213344a8806f06960c2c01380e5047d004e05080be800f002c003801f003238a4541867b00ca155c29f822704e205dc0ae8281006a004c04587af1a1a237c730801502623d5c7fa8f3f03563fca01ac0131c52057433d830b006a0ce4051824d04f205a40f98224813309ac04c408bab6a022c17280348117022cada82e9000e077a045c38b011609ac03f408b809a0a32043d1eb24521ab4019404b8116012c043801b002e094406780ff184624bc73b81110369033e045804b04a2021c00d8005002e0c2c064820b0c2a0912064c01b017b0c4406a404b800a0b9413e8019009638a406440ad974a0ad40cc404b800a0b94025827c811b0abc15a808081170014051808d011631f408d88e6811738a406740158146102c02b80d9027e005424a8ce500821004096401580ae036409f808b002a1a44056810b093a117c0a540ad8d22015c06c813f0006022c00c87df059a1274229838f08be0f7c0a5822707aa02b414f401580ae036409f82210df2000c0458019091e01046c0860f04ee09f412c833901b609142b488f503c214fcae2822d04ba237c0d0801505fa10dc42d818f0f8a020c1ba80bc81b75c4c08582e7126d0366045801918ba2934a8f82190926123c23c820b1b02035413e811905ca102c1b780b481ab00a40b4824d1bae09e2045c00300ae036c09f840b01aa100406c80670ad2004c10b808b016a125424782090442370c103408b80ae04fc307808b19ca04b206cc0570d225c4c249848f08f2010406c8afc81b7015c62e8a4d2a06123c23c840b016a326c362823705ce00ea06cc267019e4e72063c02904aa08da054c18b0051025e05480f5012e031c02c409f820e027a054c0970152031e20581a8817f01dc05140978176055403b825b012e5a347cb40bb80ee02ce07a80a2812f025c0f58d61041e05f405980b5053602ec05f817a816702cc03b805702b2400426782052b12055412d90028167025c0f58d61041e015c06c80b3018e124c12d40d9892a02ea063c077012e07ac6b0820f017a015c059849302aa3fc2059c17d02f602cc05fc0f503dd02f62008d61041d025e04b80b50e4a02ee0be812100ee015c0ac81f502aa096c37c934f2006123c0bd409780ae05642618077012e055412d9008812f05f402b81590d021c5404b817b0e9a51c4102409781ea01dc04b40b382b207d409080b50c1e05f40ac891702f502a612d815500ee3fc204fc1d501b604f204bc4931f2502562068b7713760acc07295ef1545024e11180d70176298453e4091a01a05c479840858cae0212045cc5d044102162bc80ee80af53b4049958707b20f8c0d8809100ae18acb5e883f076208040514057810a561c0d8864d0126015c38896bb06b2101431986bf034e0674124849c810b024c1ec83e3010a1c449ea834f01f10216ac381b10402024c1f194ed07b20244aa180a280af1c44a7687490c9a13dc0d681b10bda0cfc04883d727320d3c1ac93d518ea550c1008057139101a66b08be3017a07d40428ba500d20a6c2458bee80d335845f180bd13ba01a45df8085174a2ca40ea8be90116055c52c408b8292041c2254085810a35845f189dd03aa07d460086fb0b6e02f45e7830b01b902165948359101101a60b0869709720efc594838303ea091c12a8b7727821e4c3f589211ac22f8a031c0290bbe05ca017c06700260ca200cc01900b20e2c00c80d907ae001404b80630876117c2308453012a03c40998085005e4544978871d25a100be1c580d907ae00bc862906521a2432435386f3094a01a2017c38b01b20f5c0459155229245340178b94811700dc0d286f325c5021696b915725f2070c6924063812e0e2c00c80d900c6006c0408a2b29625aec07940638092018c3cd403d902a00f4a5840638716006403f8543012e001406c83d706220c2caa68093010a02c404580b5011e018c137809f04f6183c059816e813f455c97c8a1d1afd023e0e5815904a605b408e85cb046e07ca045d075102a045404481cb04a60fdc2b98607017d022640a806305a205d42ed857325f229cc9234085805209e413a824d044a05a42b9812529bd00fe04780a90116080200cc005012e0a1400c80970112) (ReplayFast.packedGroup 6 0x8ac001800103ee001c122820b0022040402582e505da013406f81fb0ee620ac00d801d04fa1b1404e86c1010600cc185831124924c2c0c28123001a49fcaf49304803b00cc105830b0179006e115800700220bb406f81fb0ee220cc172804b020207dc000824504160c2c188801b00aa03ac1eb803f0d8259a409d8083030a048c9b680c724cd006e003801105da0b940fb8001048a082c1858311263200d406a80408023004400d80190039006e11580070002004480785130eea1d0c7a4803700063eac0738f2f00460b9c0e9801b20150046008801f0002001c7968f9701a63fc2008c011003f00640008f43003e00ec1eb8020803f0064115800105ce007c8034011802207dc0038001048a4c6401a40118456120c0fb800700020914105830b06220ce4173802d0226176cb4e8949054e020c0dd808f048e176c3b888330a6a08ac0018001008602443538f2b1f4e0e540b380d101ce183c008935080873d140278d248047008c0fb800700020914105830b0622000c11793190c1600a408f8279049a33740b44041800e01d201ac06302260162010c0011e86400404d8fe0803f000c0008fa5025e400200ec0012009006e22695c080231dcc415876d0f2e17cc4aa8cbf024e112c0e781070bed000e16b800300360044003807301ea0084189401b802200042dd801b014500460018007000207dc122820b060a0c4416b801100e60354001800703ee000416b801105aa0c441688245060a1b0400e800700e6006400f85cb0d8a002200fd5d1018a061405a401d83ee000c0038001048a0b44008888b05ae006402482d508d203f40358fd48023000c00381f700020b4413e8245060a082c06480a280070074168800305ae07dc16a801102d600040f8807b0ee620ac11580fb00b9007600880030456000413193a9263d0046001822b02ba010400181f70456008400895d1137e0142008c1f70002000c19682d1007604d416b84e50d520b540f8807b0ee620ac0f6822b008e08cc7fd4003803e00442b482d105720b5418882d70616000c00e8029023e010c0b482790cca093200ec00305ae07dc0f88041002208ec185831105aa26fcae88a5d03f61dd43e780412a3e09fc12e82cf003a4f741a1807880070104008823b2a3e000416b82d100a6000c2ac9665006a028a001c001000602640518217113a3fcc02b86a904e9014e185804103ee26fcae8801104760b5c18882d504ba0b3ca8f801d27ba00040298015030e298406b4053aa3e00040fb80928023004400f40518036011a008c04105a200040fb824505ae08742a4801105922714082825f14fe5312008c04103ee0004122820b05ae0b5465282d12ba201440648b99002101460fb800105aa0b5c0208ca50a92091410d821d05a2222c0a6829501560b2c0288d0680830104050805300b50176019800123d6055432b8bfb1f35016e0008f9280a70104050804680430c140104047800205748ff93a90041010e9c8801080830c4418582b90002028c013c23f04523534013403d810a075a016c001014500ae0008f4928ee074a000c001005609ac67b80e3014d00ae000802a802329840fb8033240608c44a1400180ae0004a96806100be012c6ae801f1cda0aac21d872514c221f405784f509e601fc0d686d7027e0c2c17682e505aa0044199802480573574000952d003e1b14155843b14c2018402f81f700fe088c04f80ca801f56c40144001800238a467b820d26ba00b4015954300c206040ad80670032003c73680e2805b357400f80011c5208e467b820d07c621a472d805b005a06040ad8035001f010c02c800f04d639b41b68046805b396c02d810d005a00d639f80e2805b01640318b40804b020c009823f004e08a407681cb00de049c31f86f903923712004c23f004e08a407681cb1b6a092a000cd5d003e1b14041809510d208e467b8e2903ee027c01280570002002400c887d0ac608fc11480ed039609040c29619291e083a004c001004a015c6ae801f047202549ae86c510d233dc1068e290232037c0fd876d001221f40fb827d06960ce40f3823f004e08a407681cb1a1a01bc0f985930f560af40c2854d032a1daa004cd5d003e38a408c81f704fa0ce42dd8001004a015c11c8095013e396c02d80430f3e0e74362808310d233dc1069699057e1ba43718035093a1234052802d00120104047803d01990106020860f016a022408a404181c201a405682f910c900b6110813f080200b40204035871e114c1c8402d8c1e06e4096400183ee357400f8239012a027c4348e2900b2003c0168035003200041738086806b016408c8046804b07dc6ae801f0472025404f8e5b0d8a38a40a38223006a006403880650b9605441378025030a08da01ac1f71aba007c11c8095013e088c0a38e5b0d8a078c191805326ba0e744348cf71c5224b46688119064e037c0b1805d006a09fc2a6815f2329027e9ae8869058e06cc1eb8140812b38a4045c0670103018401583e280f35a542d48d0280e30d640cb86c080cb08f40e5811701d9017611e81cb01da01bc2668070806b396c02e84a10252127c1c784e703450086131801f80ee02cc06e801f012e1f94040401f80ee093c0514013803e26ec04f8b77003e087c0098bdb2bdd007e010801f047e0eba010c01f056a027c38480210116)) (q (ReplayFast.packedGroup 4 0x2524017803f0052023c00580d3076a0042017c0a3005e21a401a403f862202ea01dc077003500be01f8058802b00ec0698014804f09fc013402584fe0092000c001005d00fe0008190807700047ab40139952004a01cc5cb002500dea8f8012806b0004b4f403380020bea016c0011eb500ae0008ed68053000483a4023800229f2010c0012225007e0009164803b0004813401b80023d3a00bc0011ebd00560008f1c80230004811400d800241b2005c00122ae4544353915480130004813906d22ce446c8b0844d00d9000e04680968003000404b808d00590006115800900060c2c188800114c210ec019800f0d8a0034005891b0056005c9af400d80060004004900f076e3fca004c00d00023f3c001c22b0002000c17680110012011402a804b14c210ec9af87648023000c006800100963f22004c00d03ee000c172827d0052012c1858311044a0ad45d04003800208ac0fb800d00723e0c3ba87cf0022000c005831114c210ec4298067180a111424e84791fd60edc7fd4003801a0c2c188822b000600041178a610876053c2508057050e003c1ab8009002a1cd2008c22b03ee000400680391f061dc441980d70022002c1738fcd0076176431d8fca8023000c00680011f3e3cec11581f700723e0c3b9882b1fa217cc9938fca801b) (q (ReplayFast.packedGroup 3 0x4002805900c60084121801a800300140048001007e055400380168013000401e8005000200ea003c0770003080c000804b005a38a40038001009600b2003c001009631f40154001840600fc0048007001608d403e8000801700fc004825d000e002c121823b0616028c011800d045e0ae40138039006e25e4167400d807e02c4137834b06b20094009400b8012001c1f14009801200b4004802f0066006400a40098012002c1738119073a04ec1c2802a80170024adb82e702320e7409d838500cd0026004800b10d200aa005c009010224aa004c08b003216ec434800b003e007400680310011002e18580192d3a) (ReplayFast.packedGroup 0 0x8003014601dc000c001000a0c2c188800e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34287 : (runProg 6 (evenMask 217) (s34287,get4 s34287 0) p34287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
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
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h8 h22 h36 h44 h72 h76 h88 h90 h92 h96 h100 h102 h104 h110 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R (R (R Z6874 u4 4) u44 44) u110 110),(R u1 Z4 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5052 u76 76),(R (R Z7529 u88 88) u118 118),(R (R Z889 u22 22) u26 26)⟩,⟨(R u36 (R u8 Z2037 8) 36),(R Z5752 u96 96),(R u36 (R u8 Z2037 8) 36),(R u36 (R u8 Z2037 8) 36)⟩,⟨(R u113 Z2947 113),Z6410,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4062 u76 76),(R Z7078 u110 110),(R u1 Z201 1)⟩,⟨Z1130,Z5187,(R Z7726 u44 44),Z1130⟩,⟨Z2224,(R Z5968 u4 4),Z2224,Z2224⟩,⟨(R u63 Z3127 63),Z6591,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,(R Z4325 u96 96),(R Z7202 u88 88),Z459⟩,⟨(R Z1364 u28 28),(R Z5323 u22 22),(R Z7839 u110 110),(R Z1364 u28 28)⟩,⟨(R u49 Z2512 49),Z6128,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3269 63),(R (R Z6694 u110 110) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z697,Z4706,Z7345,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5488,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2682,(R Z6238 u88 88),Z2682,Z2682⟩,⟨Z3505,(R (R Z6791 u4 4) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,Z6906,(R u65 Z27 65)⟩,⟨Z964,(R Z5080 u22 22),(R (R Z7551 u88 88) u104 104),Z964⟩,⟨Z2112,Z5832,Z2112,Z2112⟩,⟨Z2997,(R Z6508 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u8 Z258 8),Z4142,(R Z7100 u104 104),(R u8 Z258 8)⟩,⟨Z1181,Z5210,(R (R Z7759 u44 44) u110 110),Z1181⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z6004 u4 4) u104 104),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3186,Z6619,Z3186,Z3186⟩⟩,⟨⟨Z512,Z4444,Z7240,Z512⟩,⟨Z1466,(R (R Z5367 u22 22) u96 96),Z1466,Z1466⟩,⟨(R u113 Z2536 113),(R Z6155 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,(R Z6720 u4 4),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z731 15),(R Z4920 u76 76),(R (R Z7393 u110 110) u118 118),(R u15 Z731 15)⟩,⟨Z1808,(R Z5601 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6278 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R (R Z6811 u4 4) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R Z6987 u44 44),(R u65 Z64 65)⟩,⟨Z1012,Z5124,(R Z7593 u110 110),Z1012⟩,⟨Z2143,Z5851,Z2143,Z2143⟩,⟨(R u63 Z3035 63),Z6540,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4211 u96 96),(R Z7143 u118 118),(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),(R Z5261 u96 96),(R Z7781 u104 104),(R Z1259 u26 26)⟩,⟨Z2352,(R Z6046 u88 88),Z2352,Z2352⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z6647 u104 104) u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),(R Z4526 u96 96),(R Z7260 u44 44),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,⟨Z1516,(R Z5408 u22 22),Z1516,Z1516⟩,⟨(R u113 Z2571 113),(R Z6180 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3417,(R Z6742 u4 4),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z752 79),(R Z4962 u76 76),(R Z7456 u44 44),(R u79 Z752 79)⟩,⟨(R Z1892 u38 38),(R Z5662 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6336 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,(R Z6838 u4 4),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R Z7039 u88 88),(R u65 Z118 65)⟩,⟨Z1070,Z5168,Z7702,Z1070⟩,⟨Z2177,Z5871,Z2177,Z2177⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6564 u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),(R Z4290 u22 22),(R Z7167 u110 110),(R u8 (R Z379 u4 4) 8)⟩,⟨(R u90 Z1324 90),Z5303,(R Z7820 u104 104),(R u90 Z1324 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6091,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6673 u44 44) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4638,(R Z7287 u110 110),(R u79 Z660 79)⟩,⟨Z1553,(R Z5443 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2634 113),Z6212,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R (R Z6762 u4 4) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z788 79),(R Z5029 u76 76),(R (R Z7497 u88 88) u110 110),(R u79 Z788 79)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5729 u96 96),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2884,(R (R Z6375 u88 88) u104 104),Z2884,Z2884⟩,⟨Z3668,(R (R Z6858 u4 4) u44 44),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R (R Z6878 u4 4) u110 110),(R u1 Z8 1)⟩,⟨Z913,(R Z5056 u76 76),(R (R Z7535 u88 88) u110 110),Z913⟩,⟨(R u36 (R u8 Z2048 8) 36),Z5820,(R u36 (R u8 Z2048 8) 36),(R u36 (R u8 Z2048 8) 36)⟩,⟨Z2961,(R Z6430 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4080 u76 76) u96 96),(R Z7085 u88 88),(R u1 Z213 1)⟩,⟨Z1141,Z5191,(R Z7730 u118 118),Z1141⟩,⟨Z2238,(R Z5979 u4 4),Z2238,Z2238⟩,⟨(R u127 Z3152 127),(R Z6596 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z474,Z4341,(R Z7207 u88 88),Z474⟩,⟨Z1393,(R (R Z5341 u22 22) u96 96),(R (R Z7846 u44 44) u118 118),Z1393⟩,⟨(R u49 Z2519 49),Z6136,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3273 63),(R Z6700 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z711,Z4722,(R Z7355 u104 104),Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5492,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2694 u100 100),Z6252,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3521,(R (R Z6796 u4 4) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3771,(R Z6925 u104 104),(R u65 Z31 65)⟩,⟨Z969,(R Z5085 u22 22),(R (R (R Z7557 u44 44) u88 88) u110 110),Z969⟩,⟨Z2119,Z5836,Z2119,Z2119⟩,⟨Z3003,(R Z6518 u110 110),Z3003,Z3003⟩⟩,⟨⟨(R u102 Z283 102),Z4174,Z7119,(R u102 Z283 102)⟩,⟨(R u8 Z1190 8),Z5218,(R Z7763 u110 110),(R u8 Z1190 8)⟩,⟨Z2319,(R (R Z6012 u4 4) u44 44),Z2319,Z2319⟩,⟨Z3195,Z6628,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),Z4458,Z7245,(R u15 Z519 15)⟩,⟨Z1482,(R (R Z5371 u22 22) u96 96),Z1482,Z1482⟩,⟨(R u49 Z2542 49),Z6160,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R (R Z6726 u4 4) u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z737 15),(R Z4935 u76 76),(R Z7400 u88 88),(R u15 Z737 15)⟩,⟨(R Z1813 u100 100),Z5635,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2775 u22 22),Z6290,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,(R Z6815 u4 4),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R Z6994 u104 104),(R u65 Z68 65)⟩,⟨Z1037,Z5134,(R (R Z7625 u44 44) u118 118),Z1037⟩,⟨Z2153,Z5857,Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z6546,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4241,(R Z7152 u104 104),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),(R Z5267 u96 96),(R Z7794 u118 118),(R u90 Z1268 90)⟩,⟨Z2360,Z6062,Z2360,Z2360⟩,⟨(R u63 Z3234 63),(R Z6652 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4540 u96 96),(R Z7265 u104 104),(R u15 Z621 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5413 u22 22),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2593 u118 118),Z6194,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3433,(R (R Z6746 u4 4) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z757 79),(R Z4986 u76 76),(R (R Z7469 u44 44) u104 104),(R u79 Z757 79)⟩,⟨Z1897,Z5694,Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z6348,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3632,(R (R Z6843 u4 4) u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R Z7048 u44 44),(R u65 Z129 65)⟩,⟨Z1075,Z5173,(R Z7708 u110 110),Z1075⟩,⟨(R Z2185 u110 110),Z5895,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3108,Z6570,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z415 1),(R Z4301 u22 22),Z7171,(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5308,(R (R Z7824 u44 44) u104 104),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2454,Z6102,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z6678 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z678,Z4660,(R Z7292 u118 118),Z678⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5452,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R Z6218 u110 110),Z2647,Z2647⟩,⟨Z3465,(R Z6770 u4 4),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5033 u76 76),(R (R Z7515 u88 88) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,(R Z5736 u96 96),Z2001,Z2001⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z6382 u44 44) u88 88),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,⟨Z3684,(R Z6862 u4 4),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R Z6882 u4 4),(R u65 Z19 65)⟩,⟨Z937,(R Z5062 u96 96),(R (R Z7539 u88 88) u104 104),Z937⟩,⟨Z2084,Z5824,Z2084,Z2084⟩,⟨(R Z2987 u26 26),Z6439,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4108 u76 76),(R (R Z7090 u44 44) u88 88),(R u65 Z227 65)⟩,⟨Z1154,(R (R Z5197 u22 22) u96 96),(R (R Z7749 u44 44) u104 104),Z1154⟩,⟨Z2271,(R Z5992 u4 4),Z2271,Z2271⟩,⟨(R u127 Z3163 127),(R Z6603 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4354,(R (R Z7211 u88 88) u110 110),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5349 u22 22),(R (R Z7851 u110 110) u118 118),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2527 113),(R Z6144 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z6706,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4906 u76 76),(R Z7363 u104 104),(R Z720 u110 110)⟩,⟨(R u102 Z1756 102),Z5499,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2699 u100 100),Z6262,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3536,(R (R Z6800 u4 4) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R (R Z6954 u44 44) u88 88),(R u1 Z40 1)⟩,⟨Z977,(R Z5091 u96 96),(R (R Z7561 u88 88) u110 110),Z977⟩,⟨Z2130,Z5840,Z2130,Z2130⟩,⟨Z3008,(R Z6527 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u102 Z293 102),(R Z4190 u22 22),Z7129,(R u102 Z293 102)⟩,⟨Z1200,Z5243,Z7767,Z1200⟩,⟨Z2340,(R Z6020 u4 4),Z2340,Z2340⟩,⟨Z3200,(R (R Z6635 u44 44) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),Z4482,(R Z7250 u104 104),(R u79 Z550 79)⟩,⟨Z1495,(R Z5395 u22 22),Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z6166,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,(R Z6730 u4 4),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4948 u22 22) u76 76),(R (R Z7406 u44 44) u88 88),(R u79 Z744 79)⟩,⟨(R u36 Z1819 36),Z5647,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6310,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3598,(R Z6830 u4 4),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z87,Z3858,(R (R Z7017 u44 44) u104 104),Z87⟩,⟨(R Z1046 u22 22),(R Z5140 u96 96),(R Z7690 u104 104),(R Z1046 u22 22)⟩,⟨(R Z2159 u44 44),Z5863,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6552 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4254 u22 22),(R (R Z7156 u104 104) u118 118),(R u8 Z356 8)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5290,(R (R Z7799 u104 104) u110 110),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2369 u38 38),(R Z6075 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3241 63),(R Z6658 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4548 u96 96),(R (R Z7274 u104 104) u110 110),(R u79 Z645 79)⟩,⟨Z1534,(R Z5417 u22 22),Z1534,Z1534⟩,⟨(R u49 Z2609 49),Z6199,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3439,(R Z6753 u4 4),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5004 u76 76) u96 96),(R Z7473 u104 104),(R u15 Z761 15)⟩,⟨(R u102 Z1905 102),Z5701,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),(R Z6359 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,(R Z6847 u4 4),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3886,Z7055,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1119,Z5178,(R (R Z7714 u104 104) u110 110),Z1119⟩,⟨Z2189,(R Z5935 u44 44),Z2189,Z2189⟩,⟨(R u92 Z3112 92),(R Z6575 u104 104),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4306 u22 22),Z7178,(R u65 Z434 65)⟩,⟨(R u90 Z1333 90),Z5312,(R (R (R Z7828 u104 104) u110 110) u118 118),(R u90 Z1333 90)⟩,⟨(R Z2479 u44 44),Z6110,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3261 127),(R (R Z6683 u44 44) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,Z4690,(R Z7309 u88 88),Z689⟩,⟨(R Z1627 u28 28),(R Z5458 u96 96),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u36 Z2661 36),Z6223,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3491,(R Z6776 u4 4),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5039 u76 76),(R (R Z7520 u88 88) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2022,(R Z5743 u96 96),Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R (R Z6387 u88 88) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3703,(R (R Z6866 u4 4) u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R Z6894 u104 104),(R u65 Z23 65)⟩,⟨Z948,Z5072,(R (R (R Z7547 u44 44) u88 88) u104 104),Z948⟩,⟨Z2107,Z5828,Z2107,Z2107⟩,⟨(R Z2991 u26 26),Z6494,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),Z4122,(R Z7094 u88 88),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),(R Z5204 u22 22),(R Z7753 u104 104),(R Z1176 u88 88)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5998 u4 4),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3175,(R Z6611 u44 44),Z3175,Z3175⟩⟩,⟨⟨Z503,Z4366,(R Z7220 u104 104),Z503⟩,⟨Z1453,(R Z5361 u22 22),Z1453,Z1453⟩,⟨(R u113 Z2531 113),(R Z6150 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z6712 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R Z4916 u76 76),(R Z7380 u104 104),(R u15 Z726 15)⟩,⟨(R u36 Z1770 36),Z5504,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2707 49),Z6270,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3555,(R (R (R Z6804 u4 4) u88 88) u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,Z6965,(R u1 Z44 1)⟩,⟨(R u92 Z1004 92),Z5101,(R Z7565 u88 88),(R u92 Z1004 92)⟩,⟨Z2135,Z5846,Z2135,Z2135⟩,⟨Z3012,Z6535,Z3012,Z3012⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z4202,(R Z7133 u110 110),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1235,Z5255,(R Z7774 u118 118),Z1235⟩,⟨(R Z2345 u110 110),Z6032,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6642 u104 104),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4498,Z7254,(R u79 Z557 79)⟩,⟨Z1500,(R Z5401 u22 22),Z1500,Z1500⟩,⟨(R u49 Z2550 49),Z6172,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R Z6737 u4 4),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),(R Z4954 u76 76),(R Z7439 u44 44),(R u79 Z748 79)⟩,⟨(R (R u36 (R Z1842 u4 4) 36) u44 44),(R Z5656 u96 96),(R (R u36 (R Z1842 u4 4) 36) u44 44),(R (R u36 (R Z1842 u4 4) 36) u44 44)⟩,⟨(R u63 Z2815 63),(R Z6330 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,(R (R Z6834 u4 4) u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R Z7021 u104 104),(R u1 Z104 1)⟩,⟨Z1053,(R Z5146 u96 96),(R Z7695 u118 118),Z1053⟩,⟨Z2170,Z5867,Z2170,Z2170⟩,⟨(R Z3092 u44 44),Z6559,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u8 (R Z375 u4 4) 8),(R (R Z4270 u22 22) u96 96),(R Z7161 u118 118),(R u8 (R Z375 u4 4) 8)⟩,⟨(R u90 Z1320 90),Z5298,(R Z7812 u110 110),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6083 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6667 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4628,(R Z7279 u110 110),(R u79 Z656 79)⟩,⟨(R u90 Z1544 90),Z5439,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2623 113),(R Z6207 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3454,(R Z6758 u4 4),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5008 u76 76) u96 96),(R Z7490 u88 88),(R u15 Z765 15)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z5725 u96 96),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨Z2871,(R Z6368 u88 88),Z2871,Z2871⟩,⟨Z3656,(R Z6853 u4 4),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z3931 u96 96),Z7069,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5183,(R Z7719 u110 110),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2217,(R Z5960 u4 4),Z2217,Z2217⟩,⟨(R u92 Z3116 92),(R Z6583 u44 44),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u65 Z447 65),Z4318,Z7191,(R u65 Z447 65)⟩,⟨Z1355,(R Z5319 u22 22),(R (R Z7832 u104 104) u118 118),Z1355⟩,⟨(R Z2505 u104 104),(R Z6116 u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3265 63),(R Z6688 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,Z4698,(R Z7319 u88 88),Z693⟩,⟨(R Z1631 u28 28),(R Z5463 u96 96),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u36 Z2667 36),Z6230,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3498,(R (R Z6786 u4 4) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5048 u76 76),(R Z7525 u88 88),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2028 u104 104),(R Z5748 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6396 u88 88) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3716,(R (R Z6870 u4 4) u110 110),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R (R Z6875 u4 4) u44 44),(R u1 Z5 1)⟩,⟨(R u90 Z901 90),(R Z5053 u76 76),(R Z7530 u88 88),(R u90 Z901 90)⟩,⟨(R u8 Z2039 8),Z5817,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2952 113),Z6412,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4064 u76 76),Z7079,(R u1 Z206 1)⟩,⟨Z1133,Z5188,(R Z7727 u110 110),Z1133⟩,⟨Z2229,(R Z5970 u4 4),Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z6592,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z463,(R Z4326 u96 96),(R Z7204 u88 88),Z463⟩,⟨(R Z1366 u28 28),(R Z5324 u22 22),(R Z7842 u118 118),(R Z1366 u28 28)⟩,⟨(R u49 Z2514 49),Z6130,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R (R Z6695 u110 110) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z702,Z4710,(R Z7346 u104 104),Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5489,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,Z6242,Z2684,Z2684⟩,⟨Z3506,(R Z6792 u4 4),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,Z6908,(R u65 Z28 65)⟩,⟨Z965,(R Z5081 u22 22),(R (R Z7553 u88 88) u110 110),Z965⟩,⟨Z2113,Z5833,Z2113,Z2113⟩,⟨(R u90 Z2998 90),Z6512,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4146 u96 96),(R Z7103 u110 110),(R (R Z272 u22 22) u38 38)⟩,⟨Z1187,(R Z5211 u96 96),(R Z7760 u44 44),Z1187⟩,⟨Z2295,(R Z6007 u4 4),Z2295,Z2295⟩,⟨Z3188,Z6620,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z513 15),Z4446,(R Z7241 u104 104),(R u15 Z513 15)⟩,⟨Z1470,(R (R Z5368 u22 22) u96 96),Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R Z6156 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R Z6721 u4 4),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4921 u22 22) u76 76),(R Z7395 u118 118),(R u15 Z732 15)⟩,⟨Z1809,(R Z5605 u96 96),Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6282,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,(R Z6812 u4 4),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,Z6989,(R u65 Z65 65)⟩,⟨(R u92 Z1016 92),Z5126,(R Z7608 u110 110),(R u92 Z1016 92)⟩,⟨Z2144,Z5853,Z2144,Z2144⟩,⟨(R u63 Z3036 63),(R Z6542 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4230,Z7144,(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R Z5264 u96 96),(R Z7788 u44 44),(R Z1260 u26 26)⟩,⟨Z2354,(R Z6048 u88 88),Z2354,Z2354⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z6648 u104 104) u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R (R (R Z590 u4 4) u28 28) u44 44),(R Z4530 u96 96),(R Z7261 u110 110),(R (R (R Z590 u4 4) u28 28) u44 44)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5409 u22 22),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2575 113),Z6182,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R (R Z6743 u4 4) u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z753 79),(R Z4963 u76 76),(R Z7459 u118 118),(R u79 Z753 79)⟩,⟨(R Z1893 u38 38),Z5683,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),Z6338,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3618,(R Z6839 u4 4),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,Z7043,(R u65 Z126 65)⟩,⟨Z1071,Z5169,(R Z7703 u118 118),Z1071⟩,⟨Z2178,Z5872,Z2178,Z2178⟩,⟨(R (R Z3097 u28 28) u44 44),Z6566,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z406,(R Z4294 u22 22),(R (R Z7168 u110 110) u118 118),Z406⟩,⟨(R u92 (R u90 Z1325 90) 92),Z5304,(R (R Z7821 u104 104) u118 118),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6092,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6674 u44 44) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,Z4642,(R Z7289 u110 110),Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5447,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6214 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,(R Z6763 u4 4),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z5030 u76 76),(R Z7498 u88 88),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5730 u96 96),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6376 u88 88) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3670,(R (R Z6859 u4 4) u110 110),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3742,(R (R (R Z6879 u4 4) u110 110) u118 118),(R u1 Z12 1)⟩,⟨Z917,(R Z5057 u22 22),(R Z7536 u88 88),Z917⟩,⟨(R u36 (R u8 Z2049 8) 36),Z5821,(R u36 (R u8 Z2049 8) 36),(R u36 (R u8 Z2049 8) 36)⟩,⟨Z2965,(R Z6431 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),(R Z4090 u76 76),(R Z7087 u88 88),(R u65 Z221 65)⟩,⟨Z1142,Z5192,Z7731,Z1142⟩,⟨Z2240,(R Z5986 u4 4),Z2240,Z2240⟩,⟨(R u127 Z3153 127),Z6599,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4342,(R (R Z7208 u88 88) u104 104),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5344 u22 22),(R (R Z7848 u44 44) u118 118),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2524 49),Z6140,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),(R Z6702 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z714,Z4726,(R Z7357 u44 44),Z714⟩,⟨Z1712,Z5493,Z1712,Z1712⟩,⟨(R Z2696 u100 100),Z6254,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3522,(R (R Z6797 u4 4) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R Z6948 u88 88),(R u65 Z32 65)⟩,⟨Z970,(R Z5086 u22 22),(R (R Z7558 u44 44) u88 88),Z970⟩,⟨Z2121,Z5837,Z2121,Z2121⟩,⟨(R u90 Z3004 90),Z6522,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z290,Z4176,(R Z7121 u104 104),Z290⟩,⟨Z1191,Z5219,(R (R Z7764 u110 110) u118 118),Z1191⟩,⟨Z2321,(R (R Z6015 u4 4) u110 110),Z2321,Z2321⟩,⟨Z3196,(R Z6630 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z529 15),Z4466,(R Z7246 u118 118),(R u15 Z529 15)⟩,⟨Z1491,(R (R Z5372 u22 22) u96 96),Z1491,Z1491⟩,⟨(R u49 Z2543 49),(R Z6162 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,(R (R Z6727 u4 4) u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4937 u22 22) u76 76),(R Z7401 u88 88),(R u15 Z741 15)⟩,⟨(R Z1814 u100 100),Z5640,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6292,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3593,(R (R Z6816 u4 4) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R Z7002 u104 104),(R u65 Z69 65)⟩,⟨Z1038,Z5135,(R Z7627 u110 110),Z1038⟩,⟨Z2154,Z5858,Z2154,Z2154⟩,⟨(R u127 Z3050 127),Z6547,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4242,(R (R Z7153 u44 44) u104 104),(R u79 Z344 79)⟩,⟨(R u90 Z1271 90),Z5287,Z7795,(R u90 Z1271 90)⟩,⟨Z2361,Z6063,Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R Z6654 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4542 u96 96),Z7271,(R u15 Z622 15)⟩,⟨(R u90 Z1531 90),(R Z5414 u22 22),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2594,Z6195,Z2594,Z2594⟩,⟨Z3434,(R Z6747 u4 4),Z3434,Z3434⟩⟩,⟨⟨Z758,(R (R Z4991 u76 76) u96 96),(R (R Z7470 u104 104) u110 110),Z758⟩,⟨(R u102 Z1899 102),Z5698,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),(R Z6350 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3635,(R (R Z6844 u4 4) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R Z7049 u110 110),(R u65 Z130 65)⟩,⟨Z1107,Z5174,Z7709,Z1107⟩,⟨Z2186,Z5903,Z2186,Z2186⟩,⟨Z3109,Z6571,Z3109,Z3109⟩⟩,⟨⟨(R u1 Z421 1),(R Z4302 u22 22),(R Z7174 u88 88),(R u1 Z421 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5309,(R (R (R Z7825 u44 44) u104 104) u118 118),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R Z2476 u44 44),Z6104,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3258 127),(R Z6679 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z681,Z4663,(R Z7293 u88 88),Z681⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5453,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,(R Z6219 u110 110),Z2652,Z2652⟩,⟨Z3467,(R (R Z6772 u4 4) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5034 u76 76),(R (R Z7517 u44 44) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,(R Z5737 u96 96),Z2002,Z2002⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6383 u44 44) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3686,(R (R Z6863 u4 4) u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,(R (R Z6883 u4 4) u118 118),(R u65 Z20 65)⟩,⟨Z939,Z5069,(R (R Z7541 u44 44) u88 88),Z939⟩,⟨Z2095,Z5825,Z2095,Z2095⟩,⟨(R Z2988 u26 26),Z6440,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4110 u76 76),(R (R Z7091 u88 88) u110 110),(R u65 Z232 65)⟩,⟨Z1167,(R Z5200 u22 22),(R (R Z7750 u104 104) u110 110),Z1167⟩,⟨Z2274,(R Z5994 u4 4),Z2274,Z2274⟩,⟨(R u127 Z3164 127),Z6607,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z492,Z4358,(R Z7212 u88 88),Z492⟩,⟨(R (R u92 (R Z1445 u76 76) 92) u96 96),(R Z5351 u22 22),(R Z7852 u118 118),(R (R u92 (R Z1445 u76 76) 92) u96 96)⟩,⟨(R u113 Z2528 113),Z6146,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),Z6707,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4909 u76 76),(R Z7365 u44 44),(R Z721 u110 110)⟩,⟨(R u102 Z1757 102),Z5500,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2700,Z6264,Z2700,Z2700⟩,⟨Z3542,(R (R (R Z6801 u4 4) u44 44) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R (R Z6955 u88 88) u110 110),(R u1 Z41 1)⟩,⟨Z983,Z5095,(R (R (R Z7562 u88 88) u110 110) u118 118),Z983⟩,⟨Z2131,Z5843,Z2131,Z2131⟩,⟨(R u90 Z3009 90),(R Z6528 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z294 u72 72),Z4193,(R Z7130 u104 104),(R Z294 u72 72)⟩,⟨(R u8 Z1201 8),Z5244,(R Z7768 u118 118),(R u8 Z1201 8)⟩,⟨(R Z2342 u110 110),(R (R Z6023 u4 4) u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3201,(R (R Z6636 u44 44) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),Z4486,Z7251,(R u79 Z551 79)⟩,⟨Z1496,(R Z5398 u22 22),Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z6167,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,(R Z6731 u4 4),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4949 u22 22) u76 76),(R (R Z7407 u88 88) u110 110),(R u79 Z745 79)⟩,⟨(R u36 Z1821 36),Z5649,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2806,Z6314,Z2806,Z2806⟩,⟨Z3601,(R Z6831 u4 4),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R (R Z7018 u104 104) u110 110),Z88⟩,⟨(R Z1048 u22 22),(R Z5141 u96 96),(R Z7692 u44 44),(R Z1048 u22 22)⟩,⟨Z2164,Z5864,Z2164,Z2164⟩,⟨(R u127 Z3062 127),(R Z6554 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4256 u22 22),(R Z7157 u104 104),(R u8 Z369 8)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5294,(R Z7800 u104 104),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R Z2370 u38 38),(R Z6076 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3242 63),(R Z6659 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4550 u96 96),(R Z7275 u104 104),(R u79 Z646 79)⟩,⟨Z1535,(R Z5432 u96 96),Z1535,Z1535⟩,⟨(R u49 Z2610 49),Z6200,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3446,(R Z6754 u4 4),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5005 u76 76) u96 96),(R Z7483 u110 110),(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),Z5704,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),(R Z6362 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,(R (R Z6849 u4 4) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z3911 u22 22),Z7057,(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1123 u88 88),Z5179,(R Z7715 u104 104),(R Z1123 u88 88)⟩,⟨Z2205,(R Z5939 u110 110),Z2205,Z2205⟩,⟨(R u92 Z3113 92),(R Z6576 u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4309 u22 22),(R Z7181 u104 104),(R u65 Z437 65)⟩,⟨(R u90 Z1334 90),(R Z5314 u22 22),(R (R Z7829 u104 104) u110 110),(R u90 Z1334 90)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6112,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u127 Z3262 127),(R (R Z6684 u44 44) u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z690,Z4694,(R (R Z7313 u88 88) u104 104),Z690⟩,⟨(R Z1628 u28 28),(R Z5460 u96 96),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u36 Z2664 36),Z6224,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3493,(R Z6778 u4 4),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5041 u76 76),(R Z7521 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),(R Z5744 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6390 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3704,(R (R (R Z6867 u4 4) u104 104) u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,Z6895,(R u65 Z24 65)⟩,⟨Z949,(R Z5073 u22 22),(R (R (R Z7548 u88 88) u104 104) u110 110),Z949⟩,⟨Z2108,Z5829,Z2108,Z2108⟩,⟨Z2992,Z6495,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z239 65),(R Z4126 u22 22),Z7097,(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R Z5205 u22 22),(R Z7754 u44 44),(R Z1177 u88 88)⟩,⟨(R Z2291 u76 76),(R Z5999 u4 4),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3177,(R Z6612 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z504 90),Z4422,Z7224,(R u90 Z504 90)⟩,⟨Z1457,(R Z5362 u22 22),Z1457,Z1457⟩,⟨(R u113 Z2532 113),(R Z6151 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R Z6713 u4 4),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R Z4917 u76 76),(R (R Z7381 u104 104) u118 118),(R u15 Z727 15)⟩,⟨(R u36 Z1771 36),Z5506,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2719 49),Z6272,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3557,(R (R Z6805 u4 4) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R Z6966 u44 44),(R u1 Z45 1)⟩,⟨(R u92 Z1005 92),Z5115,(R (R Z7566 u88 88) u118 118),(R u92 Z1005 92)⟩,⟨Z2136,Z5847,Z2136,Z2136⟩,⟨Z3018,Z6536,Z3018,Z3018⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4206,Z7134,(R u15 (R u8 Z308 8) 15)⟩,⟨Z1247,Z5256,(R (R Z7777 u44 44) u104 104),Z1247⟩,⟨Z2347,Z6034,Z2347,Z2347⟩,⟨(R Z3225 u118 118),(R Z6643 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R Z586 u4 4) u28 28),Z4502,(R Z7255 u118 118),(R (R Z586 u4 4) u28 28)⟩,⟨Z1503,(R Z5402 u22 22),Z1503,Z1503⟩,⟨(R u49 Z2551 49),Z6174,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R Z6738 u4 4),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4955 u76 76) u96 96),(R Z7440 u110 110),(R u79 Z749 79)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),(R Z5659 u96 96),(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R u63 Z2821 63),(R Z6331 u44 44),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3614,(R (R Z6835 u4 4) u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R (R Z7027 u44 44) u110 110),(R u65 Z115 65)⟩,⟨Z1058,(R Z5147 u96 96),Z7696,Z1058⟩,⟨Z2171,Z5868,Z2171,Z2171⟩,⟨(R Z3093 u28 28),Z6560,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),(R (R Z4271 u22 22) u96 96),Z7162,(R u8 (R Z376 u4 4) 8)⟩,⟨(R u90 Z1321 90),Z5299,(R Z7815 u118 118),(R u90 Z1321 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6084 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z6670,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4630,(R (R Z7283 u44 44) u110 110),(R u79 Z657 79)⟩,⟨(R u90 Z1545 90),Z5440,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2624 113),(R Z6208 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3455,(R (R Z6759 u4 4) u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),(R (R Z5009 u76 76) u96 96),(R Z7491 u88 88),(R u15 (R u8 Z766 8) 15)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5726 u96 96),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2872,(R Z6370 u88 88),Z2872,Z2872⟩,⟨Z3661,(R (R Z6854 u4 4) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,(R Z4054 u76 76),Z7072,Z194⟩,⟨(R Z1127 u118 118),Z5184,(R Z7721 u118 118),(R Z1127 u118 118)⟩,⟨Z2218,(R Z5962 u4 4),Z2218,Z2218⟩,⟨(R u92 Z3117 92),(R Z6584 u44 44),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u65 Z450 65),Z4321,(R Z7195 u104 104),(R u65 Z450 65)⟩,⟨Z1356,(R Z5320 u22 22),(R (R Z7833 u44 44) u110 110),Z1356⟩,⟨(R u49 Z2509 49),Z6118,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z6690 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,Z4699,Z7321,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5481,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,Z6231,Z2669,Z2669⟩,⟨Z3500,(R (R Z6788 u4 4) u44 44),Z3500,Z3500⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5049 u76 76),(R (R Z7526 u44 44) u88 88),(R (R Z886 u22 22) u26 26)⟩,⟨Z2029,(R Z5749 u96 96),Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z6398 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3718,(R Z6871 u4 4),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R (R (R Z6876 u4 4) u44 44) u118 118),(R u1 Z6 1)⟩,⟨(R u90 Z905 90),(R Z5054 u76 76),(R (R Z7532 u88 88) u104 104),(R u90 Z905 90)⟩,⟨(R u8 Z2040 8),Z5818,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u113 Z2955 113),Z6416,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4074 u76 76),(R Z7082 u88 88),(R u1 Z211 1)⟩,⟨Z1135,Z5189,(R (R Z7728 u110 110) u118 118),Z1135⟩,⟨Z2236,(R (R Z5974 u4 4) u88 88),Z2236,Z2236⟩,⟨(R u63 Z3140 63),(R Z6594 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z470,(R Z4327 u96 96),(R Z7205 u88 88),Z470⟩,⟨(R u92 Z1369 92),(R Z5325 u22 22),(R (R (R Z7844 u44 44) u110 110) u118 118),(R u92 Z1369 92)⟩,⟨(R u49 Z2515 49),Z6131,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R Z6698 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z705,Z4718,(R Z7348 u44 44),Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5490,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2686,Z6244,Z2686,Z2686⟩,⟨Z3517,(R (R Z6793 u4 4) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R Z6910 u104 104),(R u65 Z29 65)⟩,⟨Z966,(R Z5082 u22 22),(R Z7554 u88 88),Z966⟩,⟨Z2115,Z5834,Z2115,Z2115⟩,⟨(R u90 Z3001 90),(R Z6514 u44 44),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z281,Z4158,Z7104,Z281⟩,⟨(R u8 Z1188 8),Z5214,(R (R Z7761 u44 44) u118 118),(R u8 Z1188 8)⟩,⟨Z2300,(R Z6008 u4 4),Z2300,Z2300⟩,⟨Z3192,(R Z6623 u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z517 15),Z4450,(R Z7243 u44 44),(R u15 Z517 15)⟩,⟨Z1471,(R (R Z5369 u22 22) u96 96),Z1471,Z1471⟩,⟨(R u113 Z2540 113),Z6158,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R (R Z6724 u4 4) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4926 u76 76) u96 96),(R Z7397 u118 118),(R u15 Z734 15)⟩,⟨Z1810,(R Z5606 u96 96),Z1810,Z1810⟩,⟨(R u113 Z2745 113),Z6284,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,(R (R Z6813 u4 4) u44 44),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,(R Z6990 u118 118),(R u65 Z66 65)⟩,⟨(R Z1019 u88 88),(R Z5127 u96 96),(R (R Z7614 u104 104) u110 110),(R Z1019 u88 88)⟩,⟨Z2145,Z5854,Z2145,Z2145⟩,⟨(R u63 Z3037 63),(R Z6543 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4234,(R Z7145 u104 104),(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),(R Z5265 u96 96),(R Z7791 u110 110),(R u90 Z1262 90)⟩,⟨Z2355,Z6050,Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R Z6649 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u28 28) u44 44),(R Z4534 u96 96),Z7262,(R (R (R Z591 u4 4) u28 28) u44 44)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5411 u22 22),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2576 113),Z6184,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3420,(R (R Z6744 u4 4) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),(R Z4964 u76 76),(R Z7461 u104 104),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),Z5690,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),Z6340,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3619,(R (R Z6841 u4 4) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R Z7046 u104 104),(R u65 Z127 65)⟩,⟨Z1072,Z5170,(R Z7705 u104 104),Z1072⟩,⟨Z2182,Z5883,Z2182,Z2182⟩,⟨Z3105,Z6567,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z408 1),(R Z4298 u22 22),(R Z7169 u110 110),(R u1 Z408 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5305,(R Z7822 u104 104),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6095 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z6675 u44 44) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,Z4646,(R Z7290 u118 118),Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5450,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6215 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,(R (R Z6765 u4 4) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z811,(R Z5031 u76 76),(R Z7512 u88 88),Z811⟩,⟨Z1977,(R Z5731 u96 96),Z1977,Z1977⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6378 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3680,(R Z6860 u4 4),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3745,(R (R Z6880 u4 4) u110 110),(R u1 Z15 1)⟩,⟨Z922,Z5058,(R (R Z7537 u88 88) u118 118),Z922⟩,⟨(R u8 Z2050 8),Z5822,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2966,(R Z6432 u44 44),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z225 65),(R Z4102 u76 76),(R (R Z7088 u88 88) u104 104),(R u65 Z225 65)⟩,⟨Z1150,(R Z5193 u22 22),(R Z7736 u44 44),Z1150⟩,⟨Z2241,(R Z5990 u4 4),Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z6600,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4346,(R Z7209 u88 88),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5345 u22 22),(R (R Z7849 u110 110) u118 118),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2525 113),(R Z6142 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z6703 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z718,Z4730,(R Z7360 u118 118),Z718⟩,⟨(R Z1737 u38 38),Z5496,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2697 u100 100),Z6256,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3524,(R (R Z6798 u4 4) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R Z6950 u88 88),(R u65 Z34 65)⟩,⟨Z971,(R Z5087 u22 22),(R (R (R Z7559 u44 44) u88 88) u118 118),Z971⟩,⟨Z2122,Z5838,Z2122,Z2122⟩,⟨(R u90 Z3006 90),Z6524,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 Z291 102),Z4178,(R Z7123 u44 44),(R u102 Z291 102)⟩,⟨(R u8 Z1192 8),Z5220,(R Z7765 u110 110),(R u8 Z1192 8)⟩,⟨Z2338,(R Z6018 u4 4),Z2338,Z2338⟩,⟨Z3197,(R Z6631 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z530 15),Z4468,Z7247,(R u15 Z530 15)⟩,⟨Z1493,(R Z5393 u22 22),Z1493,Z1493⟩,⟨(R u49 Z2544 49),(R Z6163 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,(R Z6728 u4 4),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4941 u22 22) u76 76) u96 96),(R Z7403 u88 88),(R u79 Z742 79)⟩,⟨(R Z1815 u100 100),Z5643,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6294 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3595,(R Z6817 u4 4),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3849,(R Z7005 u110 110),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),Z5136,(R Z7630 u118 118),(R Z1044 u22 22)⟩,⟨Z2155,Z5859,Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z6548,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4246,(R (R Z7154 u104 104) u110 110),(R u79 Z346 79)⟩,⟨Z1280,Z5288,(R Z7796 u118 118),Z1280⟩,⟨Z2364,Z6067,Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z6655 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4543 u96 96),(R Z7272 u104 104),(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),(R Z5415 u22 22),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2597 49),Z6196,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3436,(R Z6748 u4 4),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z759 15),(R Z5000 u76 76),(R Z7471 u104 104),(R u15 Z759 15)⟩,⟨(R u102 Z1900 102),Z5699,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),(R Z6352 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,(R Z6845 u4 4),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z3881,Z7050,Z139⟩,⟨Z1108,Z5175,(R Z7712 u104 104),Z1108⟩,⟨(R Z2187 u110 110),Z5915,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u92 Z3110 92),Z6572,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4303 u22 22),Z7175,(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5310,(R (R Z7826 u44 44) u104 104),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2477 u44 44),Z6106,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3259 127),(R Z6680 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z683,Z4678,Z7296,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5456 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2655 36),(R Z6220 u110 110),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3488,(R (R Z6774 u4 4) u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5035 u76 76),(R (R Z7518 u88 88) u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,(R Z5740 u96 96),Z2015,Z2015⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z6384 u44 44) u88 88),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,⟨Z3697,(R (R (R Z6864 u4 4) u44 44) u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z6887 u88 88),(R u65 Z21 65)⟩,⟨Z940,Z5070,(R Z7543 u88 88),Z940⟩,⟨Z2104,Z5826,Z2104,Z2104⟩,⟨(R Z2989 u26 26),(R Z6444 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4114 u76 76),(R Z7092 u88 88),(R u65 Z233 65)⟩,⟨Z1168,(R Z5201 u22 22),(R Z7751 u104 104),Z1168⟩,⟨Z2280,(R Z5995 u4 4),Z2280,Z2280⟩,⟨(R u127 Z3165 127),Z6608,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4362,(R (R Z7213 u88 88) u118 118),(R u90 Z495 90)⟩,⟨Z1447,(R (R Z5352 u22 22) u96 96),Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z6147,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),Z6708,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4910 u76 76) u96 96),(R (R Z7378 u44 44) u104 104),(R Z722 u110 110)⟩,⟨(R Z1762 u100 100),Z5501,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2701 49),(R Z6267 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3547,(R (R (R Z6802 u4 4) u88 88) u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3814,(R Z6956 u88 88),(R u1 Z42 1)⟩,⟨(R u92 Z998 92),Z5099,(R (R Z7563 u88 88) u110 110),(R u92 Z998 92)⟩,⟨Z2133,Z5844,Z2133,Z2133⟩,⟨(R u90 Z3010 90),Z6532,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z300,Z4194,Z7131,Z300⟩,⟨(R u8 Z1202 8),(R Z5247 u96 96),(R Z7771 u44 44),(R u8 Z1202 8)⟩,⟨(R Z2343 u110 110),(R Z6027 u4 4),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3210,(R (R Z6639 u104 104) u110 110),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),Z4490,(R Z7252 u44 44),(R u79 Z555 79)⟩,⟨Z1497,(R Z5399 u22 22),Z1497,Z1497⟩,⟨(R u49 Z2548 49),Z6168,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R (R Z6734 u4 4) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4950 u22 22) u76 76),(R Z7408 u88 88),(R u79 Z746 79)⟩,⟨(R u36 Z1824 36),Z5650,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2811 63),Z6316,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3602,(R (R Z6832 u4 4) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R Z7019 u104 104),(R u1 Z100 1)⟩,⟨Z1051,(R Z5144 u96 96),(R Z7693 u110 110),Z1051⟩,⟨Z2165,Z5865,Z2165,Z2165⟩,⟨(R u127 Z3063 127),(R Z6555 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u8 Z373 8),(R Z4262 u22 22),(R Z7158 u44 44),(R u8 Z373 8)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5295,(R (R Z7801 u104 104) u118 118),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2372 u38 38),Z6079,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3247 63),Z6663,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4622,(R (R Z7276 u104 104) u118 118),(R u79 Z647 79)⟩,⟨Z1536,Z5436,Z1536,Z1536⟩,⟨(R u113 Z2621 113),Z6204,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R Z6755 u4 4),Z3451,Z3451⟩⟩,⟨⟨(R u15 (R u8 Z763 8) 15),(R (R Z5006 u76 76) u96 96),(R Z7486 u118 118),(R u15 (R u8 Z763 8) 15)⟩,⟨Z1923,Z5706,Z1923,Z1923⟩,⟨Z2855,(R Z6363 u88 88),Z2855,Z2855⟩,⟨Z3652,(R (R Z6851 u4 4) u44 44),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3915,(R Z7066 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5180,(R (R Z7716 u104 104) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2212 u44 44),Z5942,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3114,Z6579,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z440 65),(R Z4310 u22 22),(R Z7186 u118 118),(R u65 Z440 65)⟩,⟨(R u90 Z1339 90),(R Z5315 u22 22),(R (R Z7830 u104 104) u118 118),(R u90 Z1339 90)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6114 u88 88),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u127 Z3263 127),(R Z6686 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,Z4696,(R (R Z7316 u88 88) u110 110),Z691⟩,⟨(R Z1629 u28 28),(R Z5461 u96 96),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2665,(R Z6226 u118 118),Z2665,Z2665⟩,⟨Z3495,(R (R Z6779 u4 4) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5042 u76 76),(R Z7522 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),(R Z5745 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2927 49),(R (R Z6394 u88 88) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3706,(R (R Z6868 u4 4) u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z6896 u44 44),(R u65 Z25 65)⟩,⟨Z950,(R Z5075 u22 22),(R (R Z7549 u88 88) u104 104),Z950⟩,⟨Z2109,Z5830,Z2109,Z2109⟩,⟨Z2994,Z6500,Z2994,Z2994⟩⟩,⟨⟨Z247,Z4130,Z7098,Z247⟩,⟨(R Z1179 u88 88),(R Z5206 u22 22),(R Z7755 u110 110),(R Z1179 u88 88)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6002 u4 4) u104 104),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3182,(R Z6615 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z505 90),(R Z4426 u96 96),(R Z7225 u118 118),(R u90 Z505 90)⟩,⟨Z1464,(R (R Z5365 u22 22) u96 96),Z1464,Z1464⟩,⟨(R u113 Z2533 113),(R Z6152 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z6714 u4 4),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),(R Z4918 u76 76),(R Z7382 u104 104),(R u15 Z728 15)⟩,⟨(R u36 Z1772 36),Z5507,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2738 113),(R Z6274 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,(R Z6807 u4 4),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z6985 u104 104),(R u65 Z62 65)⟩,⟨(R u92 Z1010 92),(R Z5116 u96 96),(R Z7581 u104 104),(R u92 Z1010 92)⟩,⟨Z2141,Z5849,Z2141,Z2141⟩,⟨(R u63 Z3024 63),Z6538,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R Z4209 u96 96),Z7136,(R u15 (R u8 Z309 8) 15)⟩,⟨Z1248,Z5257,(R Z7779 u104 104),Z1248⟩,⟨Z2349,Z6038,Z2349,Z2349⟩,⟨(R Z3226 u110 110),(R Z6644 u104 104),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4510,Z7256,(R (R Z587 u4 4) u44 44)⟩,⟨Z1504,(R Z5404 u22 22),Z1504,Z1504⟩,⟨(R u113 Z2569 113),Z6176,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R Z6739 u4 4),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z750 79),(R Z4959 u76 76),(R Z7449 u110 110),(R u79 Z750 79)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),(R Z5660 u96 96),(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨(R u63 Z2823 63),(R Z6332 u44 44),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3615,(R Z6836 u4 4),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R Z7031 u110 110),(R u65 Z116 65)⟩,⟨Z1063,Z5166,(R Z7698 u104 104),Z1063⟩,⟨Z2172,Z5869,Z2172,Z2172⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6562 u118 118),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u8 Z377 8),(R (R Z4272 u22 22) u96 96),(R (R Z7163 u44 44) u110 110),(R u8 Z377 8)⟩,⟨(R u90 Z1322 90),Z5300,(R (R Z7818 u44 44) u104 104),(R u90 Z1322 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6086 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z6671,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4634,(R Z7284 u44 44),(R u79 Z658 79)⟩,⟨Z1546,Z5441,Z1546,Z1546⟩,⟨(R u113 Z2632 113),Z6210,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,(R (R Z6760 u4 4) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),(R (R Z5010 u76 76) u96 96),(R (R Z7494 u88 88) u104 104),(R u15 (R u8 Z767 8) 15)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5727 u96 96),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2875,(R Z6371 u88 88),Z2875,Z2875⟩,⟨Z3665,(R Z6855 u4 4),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4058 u22 22) u76 76),Z7074,(R u1 Z199 1)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5185,(R (R Z7723 u44 44) u110 110),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2219,(R Z5963 u4 4),Z2219,Z2219⟩,⟨Z3118,(R Z6586 u110 110),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z452 65),Z4322,(R Z7200 u118 118),(R u65 Z452 65)⟩,⟨Z1357,(R Z5321 u22 22),(R Z7836 u44 44),Z1357⟩,⟨(R u49 Z2510 49),Z6120,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z6691 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z695,Z4701,(R Z7330 u118 118),Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5484,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z6232,Z2678,Z2678⟩,⟨Z3501,(R (R Z6789 u4 4) u110 110),Z3501,Z3501⟩⟩,⟨⟨(R Z887 u22 22),(R Z5050 u76 76),(R (R Z7527 u88 88) u110 110),(R Z887 u22 22)⟩,⟨(R u36 Z2035 36),(R Z5750 u96 96),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2943 113),(R Z6399 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3719,(R (R Z6872 u4 4) u118 118),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R (R Z6877 u4 4) u44 44),(R u1 Z7 1)⟩,⟨(R u90 Z908 90),(R Z5055 u76 76),(R (R Z7534 u44 44) u88 88),(R u90 Z908 90)⟩,⟨(R u36 Z2047 36),Z5819,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2958 113),Z6420,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4078 u76 76) u96 96),(R Z7084 u88 88),(R u1 Z212 1)⟩,⟨Z1136,Z5190,(R Z7729 u110 110),Z1136⟩,⟨Z2237,(R Z5978 u4 4),Z2237,Z2237⟩,⟨(R u127 Z3151 127),(R Z6595 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z472,Z4338,(R Z7206 u88 88),Z472⟩,⟨(R u92 Z1375 92),(R Z5326 u22 22),(R (R Z7845 u44 44) u110 110),(R u92 Z1375 92)⟩,⟨(R u49 Z2518 49),Z6132,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z6699 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z708,Z4720,Z7352,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5491,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2691,Z6250,Z2691,Z2691⟩,⟨Z3519,(R (R Z6795 u4 4) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,Z6914,(R u65 Z30 65)⟩,⟨Z967,(R Z5084 u22 22),(R Z7556 u88 88),Z967⟩,⟨Z2116,Z5835,Z2116,Z2116⟩,⟨Z3002,(R Z6516 u44 44),Z3002,Z3002⟩⟩,⟨⟨(R u102 Z282 102),Z4170,Z7118,(R u102 Z282 102)⟩,⟨Z1189,Z5215,(R Z7762 u44 44),Z1189⟩,⟨Z2318,(R (R Z6011 u4 4) u44 44),Z2318,Z2318⟩,⟨Z3194,Z6627,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),Z4454,(R Z7244 u110 110),(R u15 Z518 15)⟩,⟨Z1481,(R (R Z5370 u22 22) u96 96),Z1481,Z1481⟩,⟨Z2541,Z6159,Z2541,Z2541⟩,⟨Z3326,(R Z6725 u4 4),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),(R Z4934 u76 76),(R Z7398 u88 88),(R u15 Z735 15)⟩,⟨(R Z1812 u100 100),Z5629,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2774 u38 38),(R Z6286 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3579,(R (R Z6814 u4 4) u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3845,Z6991,(R u65 Z67 65)⟩,⟨Z1023,Z5131,(R (R Z7616 u104 104) u118 118),Z1023⟩,⟨Z2146,Z5855,Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R Z6544 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4238,(R Z7148 u110 110),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R Z5266 u96 96),(R (R Z7792 u110 110) u118 118),(R u90 Z1267 90)⟩,⟨Z2358,Z6058,Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z6651 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,(R Z4538 u96 96),(R Z7263 u118 118),Z618⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5412 u22 22),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2577 113),Z6190,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3432,(R Z6745 u4 4),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4980 u76 76) u96 96),Z7467,(R u79 Z755 79)⟩,⟨(R Z1896 u38 38),Z5692,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6344 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3620,(R Z6842 u4 4),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,Z7047,(R u65 Z128 65)⟩,⟨Z1074,Z5171,(R Z7707 u44 44),Z1074⟩,⟨(R Z2183 u110 110),Z5887,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u92 Z3106 92),Z6568,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4300 u22 22),(R Z7170 u118 118),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5307,(R (R (R Z7823 u44 44) u104 104) u110 110),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6099,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z6676 u44 44) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z676,Z4658,Z7291,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5451,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,(R Z6216 u44 44),Z2645,Z2645⟩,⟨Z3464,(R Z6769 u4 4),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5032 u76 76),(R Z7513 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,(R Z5735 u96 96),Z1978,Z1978⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6380 u88 88),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,⟨Z3683,(R (R Z6861 u4 4) u118 118),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,(R (R Z6881 u4 4) u118 118),(R u1 Z18 1)⟩,⟨Z934,Z5061,(R Z7538 u88 88),Z934⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,⟨Z2977,(R Z6434 u110 110),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z226 65),(R Z4106 u76 76),(R Z7089 u88 88),(R u65 Z226 65)⟩,⟨Z1153,(R Z5196 u22 22),Z7740,Z1153⟩,⟨Z2269,(R Z5991 u4 4),Z2269,Z2269⟩,⟨(R u127 Z3162 127),(R Z6602 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4350,(R (R Z7210 u44 44) u88 88),(R Z484 u26 26)⟩,⟨(R u92 Z1429 92),(R Z5348 u22 22),(R Z7850 u110 110),(R u92 Z1429 92)⟩,⟨(R u113 Z2526 113),(R Z6143 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z6704 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4905 u22 22) u76 76),Z7361,(R Z719 u110 110)⟩,⟨(R u102 Z1755 102),Z5497,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2698 u100 100),Z6260,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3525,(R (R (R Z6799 u4 4) u88 88) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3794,(R (R Z6952 u88 88) u104 104),Z35⟩,⟨Z974,Z5090,(R (R Z7560 u44 44) u88 88),Z974⟩,⟨Z2125,Z5839,Z2125,Z2125⟩,⟨(R u90 Z3007 90),(R Z6526 u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u102 Z292 102),Z4186,Z7125,(R u102 Z292 102)⟩,⟨(R u8 Z1199 8),Z5221,(R Z7766 u118 118),(R u8 Z1199 8)⟩,⟨Z2339,(R Z6019 u4 4),Z2339,Z2339⟩,⟨Z3199,(R Z6632 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),(R Z4470 u96 96),Z7248,(R u15 Z531 15)⟩,⟨Z1494,(R Z5394 u22 22),Z1494,Z1494⟩,⟨(R u49 Z2545 49),(R Z6164 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,(R (R Z6729 u4 4) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4945 u22 22) u76 76),(R (R Z7404 u88 88) u104 104),(R u79 Z743 79)⟩,⟨Z1817,Z5645,Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6296 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3596,(R Z6829 u4 4),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R Z7016 u104 104),(R u65 Z71 65)⟩,⟨(R Z1045 u22 22),Z5137,Z7688,(R Z1045 u22 22)⟩,⟨Z2156,Z5861,Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R Z6551 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4250,(R Z7155 u104 104),(R Z349 u72 72)⟩,⟨Z1287,Z5289,(R (R Z7798 u44 44) u104 104),Z1287⟩,⟨Z2367,Z6068,Z2367,Z2367⟩,⟨(R u63 Z3239 63),(R Z6656 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z643,(R Z4546 u96 96),(R (R Z7273 u44 44) u104 104),Z643⟩,⟨(R u90 Z1533 90),(R Z5416 u22 22),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2598 49),Z6198,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,(R (R Z6750 u4 4) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),(R Z5001 u76 76),(R (R Z7472 u104 104) u118 118),(R u15 (R u8 Z760 8) 15)⟩,⟨(R u102 Z1901 102),Z5700,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R Z6358 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,(R (R Z6846 u4 4) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3885,(R Z7054 u88 88),(R (R Z188 u72 72) u76 76)⟩,⟨Z1110,Z5177,(R (R Z7713 u44 44) u104 104),Z1110⟩,⟨(R Z2188 u110 110),Z5931,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3111,(R Z6574 u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u1 Z426 1),(R Z4304 u22 22),Z7177,(R u1 Z426 1)⟩,⟨(R u90 Z1331 90),Z5311,(R (R Z7827 u104 104) u110 110),(R u90 Z1331 90)⟩,⟨Z2478,Z6108,Z2478,Z2478⟩,⟨(R u127 Z3260 127),(R (R Z6682 u44 44) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,Z4680,(R Z7307 u88 88),Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5457 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2657 36),Z6222,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3489,(R (R Z6775 u4 4) u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5037 u76 76),(R Z7519 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2016,(R Z5741 u96 96),Z2016,Z2016⟩,⟨Z2912,(R (R Z6386 u88 88) u110 110),Z2912,Z2912⟩,⟨Z3701,(R (R (R Z6865 u4 4) u104 104) u110 110),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z6891,(R u65 Z22 65)⟩,⟨Z941,Z5071,(R (R Z7546 u88 88) u104 104),Z941⟩,⟨Z2105,Z5827,Z2105,Z2105⟩,⟨(R Z2990 u26 26),Z6448,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4118 u76 76),(R (R Z7093 u88 88) u118 118),(R u65 Z237 65)⟩,⟨Z1171,(R Z5202 u22 22),(R (R Z7752 u104 104) u118 118),Z1171⟩,⟨(R Z2289 u100 100),(R Z5996 u4 4),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3166 127),(R Z6610 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4364,(R Z7214 u88 88),(R u90 Z502 90)⟩,⟨Z1452,(R Z5360 u22 22),Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z6148,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),(R Z6711 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4913 u76 76),(R (R Z7379 u104 104) u110 110),(R Z723 u110 110)⟩,⟨Z1765,Z5503,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z6268 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,(R (R Z6803 u4 4) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R Z6958 u88 88),(R u1 Z43 1)⟩,⟨Z999,Z5100,(R (R Z7564 u88 88) u118 118),Z999⟩,⟨Z2134,Z5845,Z2134,Z2134⟩,⟨(R u90 Z3011 90),Z6534,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z4195,(R Z7132 u44 44),(R u15 (R u8 Z302 8) 15)⟩,⟨(R Z1204 u22 22),Z5254,(R Z7772 u110 110),(R Z1204 u22 22)⟩,⟨(R Z2344 u110 110),Z6030,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3216,(R (R Z6640 u104 104) u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z556 79),Z4494,(R Z7253 u110 110),(R u79 Z556 79)⟩,⟨Z1499,(R Z5400 u22 22),Z1499,Z1499⟩,⟨(R u49 Z2549 49),Z6170,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,(R Z6735 u4 4),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4951 u22 22) u76 76),Z7412,(R u79 Z747 79)⟩,⟨(R u36 Z1830 36),Z5651,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2814 63),(R Z6322 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3603,(R Z6833 u4 4),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R (R Z7020 u104 104) u118 118),(R u1 Z102 1)⟩,⟨Z1052,(R Z5145 u96 96),Z7694,Z1052⟩,⟨Z2166,Z5866,Z2166,Z2166⟩,⟨Z3071,Z6558,Z3071,Z3071⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),(R Z4266 u22 22),(R Z7159 u110 110),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5296,(R Z7802 u104 104),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2401,(R Z6082 u44 44),Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z6664,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4626,(R Z7277 u104 104),(R u79 Z648 79)⟩,⟨(R u90 Z1543 90),Z5437,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2622 113),(R Z6206 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R (R Z6757 u4 4) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5007 u76 76) u96 96),Z7487,(R u15 Z764 15)⟩,⟨(R u102 Z1957 102),Z5707,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2859,(R Z6366 u88 88),Z2859,Z2859⟩,⟨Z3654,(R (R Z6852 u4 4) u110 110),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3927,(R Z7068 u88 88),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5182,(R Z7717 u104 104),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2214 u44 44),(R Z5959 u4 4),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u92 Z3115 92),Z6580,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4311 u22 22),Z7187,(R u65 Z441 65)⟩,⟨Z1341,(R (R Z5316 u22 22) u96 96),(R Z7831 u104 104),Z1341⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6115 u88 88),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3264,(R Z6687 u44 44),Z3264,Z3264⟩⟩,⟨⟨Z692,Z4697,(R (R Z7318 u88 88) u118 118),Z692⟩,⟨Z1630,(R Z5462 u96 96),Z1630,Z1630⟩,⟨(R u36 Z2666 36),(R Z6227 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3496,(R Z6783 u4 4),Z3496,Z3496⟩⟩,⟨⟨Z864,(R Z5047 u76 76),(R (R Z7524 u88 88) u104 104),Z864⟩,⟨(R Z2027 u104 104),(R Z5747 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2930 49),(R (R Z6395 u88 88) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3715,(R (R Z6869 u4 4) u44 44),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R Z6897 u110 110),(R u65 Z26 65)⟩,⟨Z960,(R (R Z5077 u22 22) u96 96),(R (R (R Z7550 u88 88) u104 104) u118 118),Z960⟩,⟨Z2110,Z5831,Z2110,Z2110⟩,⟨(R u90 Z2995 90),Z6504,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u8 Z249 8),Z4138,Z7099,(R u8 Z249 8)⟩,⟨(R Z1180 u88 88),(R Z5207 u22 22),Z7758,(R Z1180 u88 88)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z6003 u4 4) u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3183,Z6618,Z3183,Z3183⟩⟩,⟨⟨(R Z507 u76 76),Z4438,Z7238,(R Z507 u76 76)⟩,⟨Z1465,(R (R Z5366 u22 22) u96 96),Z1465,Z1465⟩,⟨(R u113 Z2534 113),(R Z6154 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,(R (R Z6717 u4 4) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),(R Z4919 u76 76),(R Z7389 u44 44),(R u15 Z730 15)⟩,⟨Z1791,Z5508,Z1791,Z1791⟩,⟨(R u113 Z2739 113),(R Z6276 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,(R Z6808 u4 4),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z6986,(R u65 Z63 65)⟩,⟨(R u92 Z1011 92),Z5123,Z7585,(R u92 Z1011 92)⟩,⟨Z2142,Z5850,Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z6539,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4210 u96 96),(R Z7138 u104 104),(R u15 Z315 15)⟩,⟨(R Z1256 u26 26),(R Z5260 u96 96),(R (R Z7780 u104 104) u118 118),(R Z1256 u26 26)⟩,⟨Z2351,Z6040,Z2351,Z2351⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z6646 u104 104) u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4522 u96 96),(R Z7258 u104 104),(R (R Z588 u28 28) u44 44)⟩,⟨Z1510,(R Z5405 u22 22),Z1510,Z1510⟩,⟨(R u113 Z2570 113),(R Z6178 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,(R (R Z6741 u4 4) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),(R Z4960 u76 76),Z7452,(R u79 Z751 79)⟩,⟨Z1871,(R Z5661 u96 96),Z1871,Z1871⟩,⟨(R u63 Z2824 63),(R Z6334 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3616,(R (R Z6837 u4 4) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R Z7036 u118 118),(R u65 Z117 65)⟩,⟨Z1064,Z5167,(R Z7700 u44 44),Z1064⟩,⟨Z2176,Z5870,Z2176,Z2176⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6563 u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),(R Z4282 u22 22),(R Z7166 u44 44),(R u8 (R Z378 u4 4) 8)⟩,⟨(R u90 Z1323 90),Z5301,(R (R Z7819 u104 104) u110 110),(R u90 Z1323 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6087 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z6672,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4636,(R (R Z7285 u44 44) u118 118),(R u79 Z659 79)⟩,⟨(R Z1550 u96 96),Z5442,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2633 113),Z6211,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,(R Z6761 u4 4),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5011 u76 76) u96 96),(R (R Z7496 u44 44) u88 88),(R u15 Z768 15)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z5728 u96 96),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨Z2878,(R (R Z6374 u88 88) u104 104),Z2878,Z2878⟩,⟨Z3666,(R Z6857 u4 4),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4060 u22 22) u76 76),(R Z7075 u104 104),(R u1 Z200 1)⟩,⟨Z1129,Z5186,(R (R Z7725 u44 44) u118 118),Z1129⟩,⟨Z2223,(R Z5966 u4 4),Z2223,Z2223⟩,⟨Z3124,(R Z6587 u110 110),Z3124,Z3124⟩⟩,⟨⟨Z455,Z4323,Z7201,Z455⟩,⟨Z1361,(R Z5322 u22 22),(R (R Z7838 u110 110) u118 118),Z1361⟩,⟨(R u49 Z2511 49),Z6126,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R Z6692 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z696,Z4703,Z7343,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5486,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,Z6234,Z2680,Z2680⟩,⟨Z3503,(R Z6790 u4 4),Z3503,Z3503⟩⟩,⟨⟨(R Z888 u26 26),(R Z5051 u76 76),(R Z7528 u88 88),(R Z888 u26 26)⟩,⟨(R u36 Z2036 36),(R Z5751 u96 96),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2946 113),Z6408,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3721,(R Z6873 u4 4),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34287 ok34287)
