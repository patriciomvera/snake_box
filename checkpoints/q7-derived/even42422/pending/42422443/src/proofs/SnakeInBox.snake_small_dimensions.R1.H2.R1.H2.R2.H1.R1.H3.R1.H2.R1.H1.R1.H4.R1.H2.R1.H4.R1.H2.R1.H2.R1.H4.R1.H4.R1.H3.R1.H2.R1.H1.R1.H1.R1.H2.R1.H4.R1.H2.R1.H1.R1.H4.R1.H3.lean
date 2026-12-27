import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s35417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 6789203541226405904404) (lf 57349)) (node (lf 4362346525) (lf 138549404860512) (lf 4362346525) (lf 4362346525)) (node (lf 1597507) (lf 8043744278822639026216) (lf 1597507) (lf 1597507)) (node (lf 1108016365720617126) (lf 860285396503117862) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 92918464454789) (lf 89619861536784) (lf 909828284765110308) (lf 92918464454789)) (node (lf 11342758024) (lf 8855301925681393827856) (lf 11342758024) (lf 11342758024)) (node (lf 44535523139655) (lf 8043645209526441345082) (lf 44535523139655) (lf 44535523139655)) (node (lf 138555110080724) (lf 860290895269298232) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 114908697059465) (lf 878307490923020316) (lf 828760191729549360) (lf 114908697059465)) (node (lf 1089973376418857106) (lf 864791188308672536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995510293) (lf 9298276022413756923988) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007711) (lf 630578717038575624) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 864793393975787578) (lf 8117504242315940200504) (lf 14698127515)) (node (lf 1531963) (lf 7822257242551085383708) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 860290892316508172) (lf 51133398294557) (lf 51133398294557)) (node (lf 3391773) (lf 747674507178983436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3391835) (lf 8117414150532183326740) (lf 1335443)) (node (lf 417827) (lf 963849490866044944) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 7822239238048180518958) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 882810541734133802) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 954870333050617872) (lf 108858631045156) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 8855401004873196158992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125265038) (lf 9150666026733141884986) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781943) (lf 945860937725395004) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 878297596123529256) (lf 103361072824368) (lf 10403094675)) (node (lf 65424633258007) (lf 963875879145439256) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 9298276037806919712880) (lf 118211661586583) (lf 118211661586583)) (node (lf 1958111) (lf 990866690986508296) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 927848738507571264) (lf 7674755369545411149892) (lf 85837127663780156267462668)) (node (lf 7010609527555859234970) (lf 8043744272225569259548) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 1004393986301149204) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211559) (lf 7674674273965792755724) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 801731996492808228) (lf 13221568645)) (node (lf 100617059360903) (lf 6862945479326081286160) (lf 100617059360903) (lf 100617059360903)) (node (lf 13960265864) (lf 9150512897748741242926) (lf 13960265864) (lf 13960265864)) (node (lf 16040943823) (lf 122608700391472) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 107213658325016) (lf 936839987327270950) (lf 702640716170477700)) (node (lf 131403384971431) (lf 864776894657298456) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948497) (lf 9150566950839874437184) (lf 16174948497) (lf 16174948497)) (node (lf 16980599003) (lf 1004423676336767044) (lf 16980599003) (lf 16980599003))) (node (node (lf 117108525670547) (lf 837765199141748782) (lf 7453313365971596410930) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1117009263874179096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956272724) (lf 1004396184519131144) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 17249050865) (lf 7674674271766769500168) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117288054694580748428) (lf 113260637192270) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559227) (lf 7822203205952626606120) (lf 12953559227) (lf 12953559227)) (node (lf 8657838173) (lf 945860935041040404) (lf 8657838173) (lf 8657838173)) (node (lf 3506485) (lf 8117477196528920117260) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 103358119936036) (lf 13355786375)) (node (lf 31338833174537) (lf 7600878292670588829712) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 9298276001523035996206) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541456) (lf 1004406082942500914) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7600842263877932630150) (lf 10939531288) (lf 936839988938145830) (lf 7600842263877932630150)) (node (lf 11215908654132681310224) (lf 981877083783626776) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133605361344659) (lf 1117005965339394126) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599005) (lf 990902975072010314) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429905047) (lf 864791194952532022) (lf 7305757431078695960632) (lf 14429905047)) (node (lf 8120639529) (lf 6420223628153316507676) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855819) (lf 1004418174752014344) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 7305577262904345001996) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 117660831187030) (lf 1319055) (lf 1319055)) (node (lf 1581247) (lf 7822284270745919422504) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 107764957872164) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 6567788569145960087572) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 7748434233061047418900) (lf 1106053)) (node (lf 6509830169) (lf 1135039058432458864) (lf 6509830169) (lf 6509830169)) (node (lf 680003) (lf 9298122875837170237480) (lf 680003) (lf 680003)) (node (lf 13282160193960349040680) (lf 860290894061338662) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 756683911430455428) (lf 756694357259911184) (lf 882808885621522468) (lf 756683911430455428)) (node (lf 32438747488267) (lf 7896134284241535614992) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644900102929432590) (lf 927843784262795322) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16913465556) (lf 891817741928415288) (lf 16913465556) (lf 16913465556))) (node (node (lf 114909770817673) (lf 963877533110681628) (lf 97863514603568) (lf 114909770817673)) (node (lf 3825623061) (lf 1080963973643681816) (lf 3825623061) (lf 3825623061)) (node (lf 117112149942421) (lf 1080981565830070358) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105595) (lf 630578721601978376) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 954865386523361338) (lf 7453367414664683094076) (lf 14698111115)) (node (lf 67623924883483) (lf 864776896805077020) (lf 67623924883483) (lf 67623924883483)) (node (lf 6510321749) (lf 891817738975625228) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 846753699786522636) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3539291) (lf 7748515297854340235284) (lf 872488965)) (node (lf 10773348921001831055364) (lf 1116971880478343184) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503909063) (lf 7822257252446690033710) (lf 15503909063) (lf 15503909063)) (node (lf 1974507) (lf 1004413778987139114) (lf 1974507) (lf 1974507))) (node (node (lf 15944059559947) (lf 981891930814890000) (lf 111057654333476) (lf 15944059559947)) (node (lf 1548429) (lf 8855419019271705673744) (lf 1548429) (lf 1548429)) (node (lf 7583965263) (lf 9150512907644345892928) (lf 7583965263) (lf 7583965263)) (node (lf 8658034793) (lf 1004423675799896124) (lf 8658034793) (lf 8658034793))) (node (node (lf 14161207443) (lf 878307491728326696) (lf 107759119401008) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1116998268757737496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 122607895044152) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105473) (lf 6789149491433807593480) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186381) (lf 981890282822516800) (lf 936856481612562500) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 9150566931048665137180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 860285395295158292) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195179) (lf 7305757406889440149516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 882786900221427845) (lf 3342697) (lf 909818389160312868) (lf 882786900221427845)) (node (lf 8486322024707362447522) (lf 8043537100045640073232) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7181295691) (lf 963865984212058158) (lf 7181295691) (lf 7181295691)) (node (lf 16040714415) (lf 122609103093808) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 107214597963800) (lf 7674647266661679644710) (lf 5301723147)) (node (lf 1071961176664227982) (lf 981870486713761816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 1135012667535917120) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846250203) (lf 1004413780866187334) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558702747794) (lf 963877534318641198) (lf 7674692309255023198258) (lf 116558702747794)) (node (lf 3825655833) (lf 1080981565829988376) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278219) (lf 1004400582565707784) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248952513) (lf 7674692286165279014920) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414157133615890572) (lf 1117005970372755534) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091067) (lf 9150368779262130241576) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 105013293416468) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 8117513225325939146764) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 114354578391076) (lf 13355901063)) (node (lf 26940786647049) (lf 7084387473004291375120) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241738821) (lf 864791190456238134) (lf 6241738821) (lf 6241738821)) (node (lf 2023667) (lf 891817741525762098) (lf 2023667) (lf 2023667))) (node (node (lf 26939175837705) (lf 136350381572120) (lf 936842186350526506) (lf 26939175837705)) (node (lf 1466419) (lf 1134999473395925016) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 9298276019115222040654) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249050845) (lf 1004418179583852624) (lf 17249050845) (lf 17249050845))) (node (node (lf 1677893641) (lf 954863187500105782) (lf 7305793459875714990136) (lf 1677893641)) (node (lf 66524816023577) (lf 8043537106642709839900) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 122604674154504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 747674506507878412) (lf 3178765) (lf 3178765))) (node (node (lf 1269903) (lf 1117010368419266646) (lf 1269903) (lf 1269903)) (node (lf 1581121) (lf 8855301938875533361192) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 122608834625572) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 747678908983590932) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 7674674278363839266836) (lf 1597573)) (node (lf 10805813393) (lf 702640708586242064) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 9298140890235679752232) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1004411579695415334) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 878301992559493136) (lf 103361072824356) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 9298086833846011674640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967751) (lf 963872581281824826) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986667575) (lf 1004418177973239864) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155233932) (lf 107212853477404) (lf 909828284765110320) (lf 936836693155233932)) (node (lf 4094107685) (lf 963872580610506776) (lf 4094107685) (lf 4094107685)) (node (lf 14832803989) (lf 9298276023513268551766) (lf 14832803989) (lf 14832803989)) (node (lf 2105535) (lf 6936642379230459625480) (lf 2105535) (lf 2105535))) (node (node (lf 33537050976269) (lf 107214866743354) (lf 7453376421863937851452) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 7896134290838605381660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 945860934504169484) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 990868890009862156) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 8117477200926966628372) (lf 1409392645)) (node (lf 56628540153895) (lf 7084252365015470014480) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 7600923345159537033262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 1004423674591936554) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 1080971122617221136) (lf 115455700910116) (lf 9887580933094851559428)) (node (lf 26941189349391) (lf 1116971880478933008) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434513) (lf 9150539929242110165056) (lf 62127843434513) (lf 62127843434513)) (node (lf 140754200477880) (lf 909834889686761540) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7748434236364146507923) (lf 981877088682983464) (lf 990902974870536240) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 113256140750872) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839167513) (lf 860264503768612872) (lf 5839167513) (lf 5839167513)) (node (lf 8658067521) (lf 846751500763267080) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638221) (lf 1080969474624847936) (lf 7748569370736682729546) (lf 103914654638221)) (node (lf 68723839311931) (lf 1134992876326617116) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 1004406080929234964) (lf 794719) (lf 794719)) (node (lf 3457327) (lf 7453367388276404027404) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 91266444738596) (lf 2617368583)) (node (lf 1384489) (lf 9297915697060171284496) (lf 1384489) (lf 1384489)) (node (lf 58829979639883) (lf 981880382721572910) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454063665) (lf 122609640030256) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956871) (lf 107215269134360) (lf 7674674288259443916838) (lf 9731956871)) (node (lf 62125695688745) (lf 1134992876326060056) (lf 62125695688745) (lf 62125695688745)) (node (lf 133605092925651) (lf 954876377143345230) (lf 133605092925651) (lf 133605092925651)) (node (lf 2072701) (lf 990900782491205702) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1080959579020197934) (lf 7674728338052042227762) (lf 1237015)) (node (lf 66524816023607) (lf 1117012562409111576) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694859) (lf 882810539452432392) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195139) (lf 8117504215927661133832) (lf 3195139) (lf 3195139))) (node (node (lf 221207) (lf 963886879429279828) (lf 221207) (lf 221207)) (node (lf 139101174472861) (lf 819747497601056808) (lf 139101174472861) (lf 139101174472861)) (node (lf 942115) (lf 105014769303588) (lf 942115) (lf 942115)) (node (lf 3440955) (lf 846758097832935444) (lf 3440955) (lf 3440955)))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 882803388063301668) (lf 22541666230281)) (node (lf 57727112224777) (lf 837748701971038224) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436383245) (lf 963870382258569270) (lf 5436383245) (lf 5436383245)) (node (lf 16577880243) (lf 1004417078058942514) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 756694358065217564) (lf 6936804527508742930474) (lf 44533509398537)) (node (lf 7718002739) (lf 927837185984806936) (lf 7718002739) (lf 7718002739)) (node (lf 5704933445) (lf 9150548947436481200212) (lf 5704933445) (lf 5704933445)) (node (lf 16980353213) (lf 990907379560972370) (lf 16980353213) (lf 16980353213))) (node (node (lf 1269787) (lf 100066497658934) (lf 8117450199120411656248) (lf 1269787)) (node (lf 136901614297257) (lf 9297915703657241051164) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956382669815962) (lf 122604942032908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457297) (lf 846753699786424332) (lf 3457297) (lf 3457297))) (node (node (lf 1564823) (lf 1080983768276009050) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268019740704) (lf 8855364989270316662824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274567) (lf 115461539381284) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 801722100888240148) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3293523) (lf 7305757411287486660628) (lf 1597575)) (node (lf 1335331) (lf 837748699420622864) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 9150666016837537234984) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056427) (lf 990896932522786854) (lf 2056427) (lf 2056427))) (node (node (lf 13624254603) (lf 878307490117713936) (lf 945863679390810148) (lf 13624254603)) (node (lf 12550758539) (lf 8855391997673941401616) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 9150566947541339553850) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130743) (lf 882810542942093372) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 101162049536048) (lf 3422724115)) (node (lf 1499191) (lf 1116994970222805016) (lf 1499191) (lf 1499191)) (node (lf 5839151175) (lf 9298239996915272777818) (lf 5839151175) (lf 5839151175)) (node (lf 2056383) (lf 828737101985251336) (lf 2056383) (lf 2056383))) (node (node (lf 85835946946058649289785356) (lf 1116999922454822970) (lf 8117504244514963456060) (lf 85835946946058649289785356)) (node (lf 138001394393243) (lf 8043735265026314502172) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 122604942589964) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227941) (lf 6936804511016068513804) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 8117513229723985657876) (lf 4630683653)) (node (lf 127005338443943) (lf 702640713149677584) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027366537) (lf 8855301942174068244526) (lf 14027366537) (lf 14027366537)) (node (lf 16175194347) (lf 122607894986800) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 1135014318145765392) (lf 828753594659766310) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 9298275985030361579536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 9150548936441364922432) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255266907) (lf 1004417079266902084) (lf 8255266907) (lf 8255266907))) (node (node (lf 46731190542357) (lf 1080971124227833896) (lf 114356189265968) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 963886874261880856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967253) (lf 105012487553032) (lf 8120967253) (lf 8120967253)) (node (lf 8657969249) (lf 7674647250169005228040) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572181645) (lf 1135012670153392192) (lf 990902975675990090) (lf 121506572181645)) (node (lf 4362575901) (lf 6715398561528040243240) (lf 4362575901) (lf 4362575901)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035)) (node (lf 3244337) (lf 7453376395475658784780) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 936842186350477348) (lf 4765048839)) (node (lf 57727112241189) (lf 7895990169053459496976) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 1116988373153349678) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111225898279995991730552880) (lf 14966128688) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892706443) (lf 117658683621400) (lf 846767996390572070) (lf 13892706443)) (node (lf 35737416572945) (lf 864783491727163416) (lf 35737416572945) (lf 35737416572945)) (node (lf 133604958691475) (lf 8855401038958056620110) (lf 133604958691475) (lf 133604958691475)) (node (lf 14020102025499227422780) (lf 1004417079669555274) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282159251) (lf 1135002774548742190) (lf 8117504239017405317170) (lf 12282159251)) (node (lf 4362543145) (lf 138546787385368) (lf 4362543145) (lf 4362543145)) (node (lf 121510733439179) (lf 909832137216704520) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293443) (lf 666609713886167052) (lf 3293443) (lf 3293443))) (node (node (lf 778263) (lf 1117009268907638868) (lf 778263) (lf 778263)) (node (lf 532543) (lf 837761896110571560) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 122607492284452) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 945837291111481364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098951421956) (lf 3539327) (lf 945853783786012708) (lf 9740061028098951421956)) (node (lf 57728185999369) (lf 7822284257551779889168) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495239061718728716) (lf 1135007169977778230) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16980582643) (lf 990889780932476978) (lf 16980582643) (lf 16980582643))) (node (node (lf 82209907429036952849072136) (lf 878301993364799516) (lf 7674692304856976687146) (lf 82209907429036952849072136)) (node (lf 133603213598867) (lf 95663954444312) (lf 133603213598867) (lf 133603213598867)) (node (lf 46734814781461) (lf 1080980466318442580) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056879) (lf 122609640210514) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 1116992774085738550) (lf 7674755362948341383224) (lf 6107389979)) (node (lf 136352328261814) (lf 9150368772665060474908) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725987057755) (lf 122604942131212) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326229) (lf 936825693676011532) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627507527822) (lf 131952334995552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231151800) (lf 954855486422417448) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 12818645028) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 909808493555744788) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 6936777493816350752788) (lf 286725)) (node (lf 6509830173) (lf 138551552344160) (lf 6509830173) (lf 6509830173)) (node (lf 565315) (lf 963862685677174824) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 1004400584578973734) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731907717) (lf 107212047581200) (lf 936849882931986468) (lf 9731907717)) (node (lf 101166412513416) (lf 9150449830861283524624) (lf 101166412513416) (lf 101166412513416)) (node (lf 61028331806791) (lf 864793389479493690) (lf 61028331806791) (lf 61028331806791)) (node (lf 16913465586) (lf 1004406083345154104) (lf 16913465586) (lf 16913465586))) (node (node (lf 88520417976457) (lf 927831143905607708) (lf 846774590507466800) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 954863182198259736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 981902372954128470) (lf 121510330785989) (lf 121510330785989)) (node (lf 974959) (lf 6789032397843495747592) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 878307492936286266) (lf 936849884542795832) (lf 12550627475)) (node (lf 33539064487979) (lf 837755299040804892) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 1004406080392364044) (lf 8389369947) (lf 8389369947)) (node (lf 3440925) (lf 747674510937079820) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3440987) (lf 846758100785922068) (lf 1597587)) (node (lf 1368227) (lf 981863889643962384) (lf 1368227) (lf 1368227)) (node (lf 14430101703) (lf 819750796135940142) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 1004410480452206634) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 963859940119330832) (lf 936859778536783908) (lf 13624500363)) (node (lf 12684976269) (lf 9150548910053085855760) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092016033906830) (lf 9298276008120105762874) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577650871) (lf 1004418178241675324) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 819747502097350696) (lf 909834881834975280) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 981890277923356696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 105013293342740) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1958079) (lf 74773770305544) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 954870336271843392) (lf 8117477227315245695044) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 963856088607408156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053717661) (lf 860280997248581652) (lf 139103053717661) (lf 139103053717661)) (node (lf 3227943) (lf 7748461250260765179916) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 828753594659684388) (lf 10000375941)) (node (lf 127005875364007) (lf 7084306408210998558736) (lf 127005875364007) (lf 127005875364007)) (node (lf 13960249480) (lf 954858784957300782) (lf 13960249480) (lf 13960249480)) (node (lf 16040943791) (lf 108864469516336) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 95668450738200) (lf 990883183661023270) (lf 1171471)) (node (lf 855780147877691534) (lf 927827290380009496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422773392) (lf 9298140903429819285568) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980598971) (lf 107764958167108) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525670533) (lf 864786796906020910) (lf 7674674294856513683506) (lf 117108525670533)) (node (lf 1515577) (lf 1135023662652096536) (lf 1515577) (lf 1515577)) (node (lf 1549291054145634328) (lf 105012487651336) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17249050817) (lf 8117396129536604045320) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615939732) (lf 113262784675918) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187741) (lf 7895990182247599030312) (lf 106115557187741) (lf 106115557187741)) (node (lf 106390194929471084095471648) (lf 1004418175557320724) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359031) (lf 909804097522712588) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 107756703318052) (lf 11208351879)) (node (lf 57728185999399) (lf 819734303461523472) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436432453) (lf 7822257256844736544822) (lf 5436432453) (lf 5436432453)) (node (lf 1990771) (lf 882810542271004722) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 13087014936) (lf 945847188192903206) (lf 1187857)) (node (lf 11216124835161333678120) (lf 92365419511832) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8929206034056162730178) (lf 1135020364117311566) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980598973) (lf 1004423676739420234) (lf 16980598973) (lf 16980598973))) (node (node (lf 963870385950048390) (lf 878307492667850806) (lf 7674692312553558081592) (lf 963870385950048390)) (node (lf 8120639513) (lf 7084306414808068325404) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 990896930509520904) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 7674512144379207122956) (lf 3260681) (lf 3260681))) (node (node (lf 1564833) (lf 1080981569252753494) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 7896071247040891846696) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 107758515421220) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 6936723450620822208532) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 801722104512135188) (lf 1138821)) (node (lf 4362346513) (lf 1135039060579942512) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 981877084186689576) (lf 1614019) (lf 1614019)) (node (lf 13282196222757368004648) (lf 1004406082137194534) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1138699) (lf 783715955024183312) (lf 909830483788398628) (lf 1138699)) (node (lf 10994520702000933650442) (lf 927820694518611984) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912858300615) (lf 954865382027067450) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 1004411580903374904) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 981874339434151964) (lf 846777889042399280) (lf 720655664502898824)) (node (lf 4094058533) (lf 1116992771199516696) (lf 4094058533) (lf 4094058533)) (node (lf 14295916693) (lf 1117010363385905238) (lf 14295916693) (lf 14295916693)) (node (lf 2105591) (lf 666607514057605128) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 963877535123947578) (lf 7674728343549600366652) (lf 14698373275)) (node (lf 94902964506261946789871642) (lf 8855301932278463594524) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057749) (lf 1004411577950584844) (lf 68725987057749) (lf 68725987057749)) (node (lf 3359007) (lf 882782497342357516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 7453376399873705295892) (lf 1409359877)) (node (lf 1368103) (lf 1134986279256260624) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 837765194645454894) (lf 14430036103) (lf 14430036103)) (node (lf 2072811) (lf 1004417077522071594) (lf 2072811) (lf 2072811))) (node (node (lf 1140957195) (lf 89619862126608) (lf 990906273405468708) (lf 1140957195)) (node (lf 12617859212) (lf 9150566924451595370512) (lf 12617859212) (lf 12617859212)) (node (lf 5436465169) (lf 7896161332227578953792) (lf 5436465169) (lf 5436465169)) (node (lf 8121032761) (lf 122608163815484) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013756563) (lf 927833893154439208) (lf 936857579513495600) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 1135012667535654936) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 105015977697340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067577) (lf 747672311913824264) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 981891934036115520) (lf 945863680867319876) (lf 121506572230797)) (node (lf 1548349) (lf 9298140883638609985564) (lf 1548349) (lf 1548349)) (node (lf 138553297944732) (lf 860288693830090772) (lf 138553297944732) (lf 138553297944732)) (node (lf 3309867) (lf 7674692288364302270476) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3285391) (lf 936839987327189028) (lf 1105927)) (node (lf 8486285992611741450374) (lf 756683908678221840) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214667) (lf 8855401021365870575662) (lf 5302214667) (lf 5302214667)) (node (lf 8855513644349823500462) (lf 114362027737136) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723143) (lf 102265520603160) (lf 801732000116785190) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 85768349646872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 9150666030031676768320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250171) (lf 1004417079401119814) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558232961156) (lf 981880387217866798) (lf 8117414167024857743410) (lf 116558232961156)) (node (lf 8120639543) (lf 1117010363385823256) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278171) (lf 860288693024784392) (lf 51133398278171) (lf 51133398278171)) (node (lf 1157563659344281792) (lf 8117414143935113560072) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 270363) (lf 1135020366734786638) (lf 270363) (lf 270363)) (node (lf 139100906021021) (lf 9297942731852075089960) (lf 139100906021021) (lf 139100906021021)) (node (lf 942183) (lf 122605479460884) (lf 942183) (lf 942183)) (node (lf 3522871) (lf 990868890815528972) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 115454224236580) (lf 13356032135)) (node (lf 57727649128485) (lf 7600896307069098344464) (lf 57727649128485) (lf 57727649128485)) (node (lf 5033730061) (lf 9150449851752004452406) (lf 5033730061) (lf 5033730061)) (node (lf 2056435) (lf 1004411580500721714) (lf 2056435) (lf 2056435))) (node (node (lf 44531361882121) (lf 136352529055768) (lf 6936777505910978658346) (lf 44531361882121)) (node (lf 3959873587) (lf 819750793317302296) (lf 3959873587) (lf 3959873587)) (node (lf 8929206034056095482002) (lf 8043744303011894837332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249050813) (lf 990906280049344592) (lf 17249050813) (lf 17249050813))) (node (node (lf 3825410069) (lf 963877534855512118) (lf 7453367412465659838520) (lf 3825410069)) (node (lf 66524279021593) (lf 756690505747988508) (lf 66524279021593) (lf 66524279021593)) (node (lf 8191345281055680184474) (lf 860268902083624972) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293453) (lf 76969035464716) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 1135024766928781398) (lf 1564827) (lf 1564827)) (node (lf 96716463925156082222497824) (lf 9150449844055423057960) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047258149) (lf 111063492804644) (lf 7047258149) (lf 7047258149)) (node (lf 3195205) (lf 6936741465019331723284) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 7748461254658811691028) (lf 1138823)) (node (lf 12953329821) (lf 756683904919994384) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 1080956277062631464) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 1004413778718703654) (lf 7449960491) (lf 7449960491))) (node (node (lf 9597722763) (lf 837759150552727568) (lf 891820483057057828) (lf 9597722763)) (node (lf 12550791339) (lf 7896161305839299887120) (lf 12550791339) (lf 12550791339)) (node (lf 131405532717255) (lf 9150548933142830039098) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130803) (lf 990896933730746424) (lf 16712130803) (lf 16712130803))) (node (node (lf 936836693155233928) (lf 1080953531236483100) (lf 936849882931986480) (lf 936836693155233928)) (node (lf 3825508373) (lf 981886979388424216) (lf 3825508373) (lf 3825508373)) (node (lf 14295802005) (lf 1080983764853325914) (lf 14295802005) (lf 14295802005)) (node (lf 2056439) (lf 8117233999950018412552) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 1080966176089964602) (lf 8117459208518689669180) (lf 51129237020685)) (node (lf 103916399648939) (lf 927827291588378652) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 1004418175020449804) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522847) (lf 76972793659404) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 909808495569223700) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 7600761199080276983824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382981) (lf 7822284274044454305838) (lf 14027382981) (lf 14027382981)) (node (lf 7584211023) (lf 122606955855914) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 1116982327450206224) (lf 120953259130916) (lf 86321394720907)) (node (lf 26941189316623) (lf 1134986279256850448) (lf 26941189316623) (lf 26941189316623)) (node (lf 7584096337) (lf 9298113881832055013440) (lf 7584096337) (lf 7584096337)) (node (lf 2056315) (lf 909834883244310596) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 92369916264488) (lf 111057654333488) (lf 1220629)) (node (lf 101717107859607) (lf 1080977167783411736) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967255) (lf 1004379691844468744) (lf 8120967255) (lf 8120967255)) (node (lf 8658034801) (lf 936823494652854280) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682637) (lf 1080971125838446656) (lf 8117504252211544850506) (lf 121506840682637)) (node (lf 4094124061) (lf 9150666010240467468316) (lf 4094124061) (lf 4094124061)) (node (lf 778331) (lf 882810540257738772) (lf 778331) (lf 778331)) (node (lf 3506479) (lf 7674728317161321299980) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764852231) (lf 3506545) (lf 93461709930532) (lf 4764852231)) (node (lf 26940786663461) (lf 7084333429808762830864) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314800843) (lf 9150566940944269787182) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323209296) (lf 120959097602096) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745239183) (lf 113262784528408) (lf 828753597881057318) (lf 11745239183)) (node (lf 35737416622097) (lf 783718697226534936) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211795902611) (lf 8855392031758801862734) (lf 118211795902611) (lf 118211795902611)) (node (lf 1711438235534573660) (lf 1004423676470984774) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 3691192343) (lf 1080971124630487086) (lf 7748515314347014651954) (lf 3691192343)) (node (lf 31339772715033) (lf 1135026961187029016) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357961290) (lf 1004410478170505224) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3219847) (lf 945830695518486536) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 963886881576763476) (lf 221199) (lf 221199)) (node (lf 16980091037) (lf 8855256902879259574312) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 12818186276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473723) (lf 882786895388770324) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9739988966106397196292) (lf 3441023) (lf 891810587452260388) (lf 9739988966106397196292)) (node (lf 31339370061833) (lf 9150422809263519252496) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241787917) (lf 981884780768084022) (lf 6241787917) (lf 6241787917)) (node (lf 16846315731) (lf 945860937054306354) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907356971112272592904) (lf 878294296783290396) (lf 7231952432688632627242) (lf 82209907356971112272592904)) (node (lf 102816619585683) (lf 954858784151683096) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704933397) (lf 9298122900026426048596) (lf 5704933397) (lf 5704933397)) (node (lf 16980353213) (lf 990907373118521426) (lf 16980353213) (lf 16980353213))) (node (node (lf 1946378259) (lf 107214598307894) (lf 882806689014251576) (lf 1946378259)) (node (lf 136902151184553) (lf 7084333436405832597532) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810525) (lf 860278797688422412) (lf 1810525) (lf 1810525)) (node (lf 3490065) (lf 882782497342259212) (lf 3490065) (lf 3490065))) (node (node (lf 1826967) (lf 1080983770423492698) (lf 1826967) (lf 1826967)) (node (lf 106115557171361) (lf 9150512894450206359592) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274535) (lf 122609640030244) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 828743699055116308) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 7453331363877431509012) (lf 1204363)) (node (lf 303139) (lf 864770297587499024) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 9298239969427482083368) (lf 1630279) (lf 1630279)) (node (lf 1925323) (lf 1004423674323501094) (lf 1925323) (lf 1925323))) (node (node (lf 11476787339) (lf 927831143100301328) (lf 990899676335603748) (lf 11476787339)) (node (lf 15772115115) (lf 9150539902853831098384) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297862) (lf 1080966172667281466) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880279) (lf 1004410481660166204) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 882808885621522480) (lf 5570207763)) (node (lf 31339772796967) (lf 1135009369000722456) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151127) (lf 1117024657037197408) (lf 5839151127) (lf 5839151127)) (node (lf 2023663) (lf 891787497707962376) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 1135009371618508858) (lf 8117513251714218213436) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 954848889352650780) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369885) (lf 105013292859412) (lf 8389369885) (lf 8389369885)) (node (lf 3309861) (lf 7231952416195958210572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 990873288862040084) (lf 4630814725)) (node (lf 100616656707719) (lf 9150287701274697891856) (lf 100616656707719) (lf 100616656707719)) (node (lf 13960265924) (lf 9150449847353957941294) (lf 13960265924) (lf 13960265924)) (node (lf 16175194343) (lf 103360468844592) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940485) (lf 89620666875928) (lf 846767993437683750) (lf 9731940485)) (node (lf 91277957943850287122137102) (lf 756690501989793816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948559) (lf 9298122889031309770816) (lf 16174948559) (lf 16174948559)) (node (lf 8255135803) (lf 945863686705791044) (lf 8255135803) (lf 8255135803))) (node (node (lf 5704458261) (lf 1116985077504344104) (lf 120953259130928) (lf 5704458261)) (node (lf 9076653869361651925158) (lf 981901273039798296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510256153) (lf 122604673597448) (lf 6510256153) (lf 6510256153)) (node (lf 8657969217) (lf 801715507442368520) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730837) (lf 1135014321366990912) (lf 8117513262709334491216) (lf 121508719730837)) (node (lf 8389140541) (lf 6862972514117985091624) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 909832138022010900) (lf 1827031) (lf 1827031)) (node (lf 3375413) (lf 8117459182130410602508) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 93465468026916) (lf 9597689991)) (node (lf 31339370061863) (lf 783705506442493968) (lf 31339370061863) (lf 31339370061863)) (node (lf 981897982089117834) (lf 1135002771931267118) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161131920359472) (lf 860288695843356722) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 11745222791) (lf 117660831105048) (lf 7674728331454972461094) (lf 11745222791)) (node (lf 62126769446953) (lf 927833887449874456) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605361377491) (lf 9150548944137946316878) (lf 133605361377491) (lf 133605361377491)) (node (lf 1711436586065559612) (lf 945866985240674378) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 14429642899) (lf 1135014320159031342) (lf 936846586007912498) (lf 14429642899)) (node (lf 4362543129) (lf 1117024657037197336) (lf 4362543129) (lf 4362543129)) (node (lf 138003542139083) (lf 1004413776705437704) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326211) (lf 6567707499954620760076) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 1135023667417153620) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 9150422822457658785832) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 105015708942372) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 990873288056274964) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92918464454791) (lf 95668450910254) (lf 97863514603556) (lf 92918464454791)) (node (lf 101716168335497) (lf 7896071233846752313360) (lf 101716168335497) (lf 101716168335497)) (node (lf 1495245659191197708) (lf 9150666024534118629430) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16712098005) (lf 1004423675128807474) (lf 16712098005) (lf 16712098005))) (node (node (lf 82209907429036952849055752) (lf 837759151358033948) (lf 8117414162626811232298) (lf 82209907429036952849055752)) (node (lf 837769598262853778) (lf 1080959575597105176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820741) (lf 1117009263874277460) (lf 6241820741) (lf 6241820741)) (node (lf 1056863) (lf 120959097700444) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 1116999922186387510) (lf 7748542339243313807416) (lf 10537361555)) (node (lf 136351858475176) (lf 9297942725255005323292) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555816989) (lf 860285394758287372) (lf 53332555816989) (lf 53332555816989)) (node (lf 3375385) (lf 945832893064970252) (lf 3375385) (lf 3375385))) (node (node (lf 1318945) (lf 131954482479200) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 8855392010868080934952) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 14966128676) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 936830091722620948) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155655) (lf 3539277) (lf 7231925398996240449556) (lf 155655)) (node (lf 2214797329) (lf 1117024659922944112) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 8855401018067335692328) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 860288695038050342) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11342520453) (lf 734172510832263184) (lf 990893079265738788) (lf 11342520453)) (node (lf 12349415560) (lf 9298023783451228373008) (lf 12349415560) (lf 12349415560)) (node (lf 100949364644900102929465414) (lf 9150449853951027707962) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16644980948) (lf 882810542673657912) (lf 16644980948) (lf 16644980948))) (node (node (lf 114908697043081) (lf 927848736091652124) (lf 882803388063301680) (lf 114908697043081)) (node (lf 4094107699) (lf 963870381587218456) (lf 4094107699) (lf 4094107699)) (node (lf 14832804051) (lf 9150566962934502342742) (lf 14832804051) (lf 14832804051)) (node (lf 974943) (lf 6936606350433440595976) (lf 974943) (lf 974943))) (node (node (lf 14698111123) (lf 927843788759089210) (lf 990893080071340088) (lf 14698111123)) (node (lf 32439015923739) (lf 8855274910680699322396) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 882810539720867852) (lf 6241869853) (lf 6241869853)) (node (lf 3473693) (lf 801717702841729036) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7305793440084505690132) (lf 7158066364012550996100)) (node (lf 1400995) (lf 79171279847440) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 9150404811357684154414) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 891817740988891178) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 963877532305375248) (lf 945866977925742628) (lf 7453250302387237781643)) (node (lf 1548459) (lf 9298122862643030704144) (lf 1548459) (lf 1548459)) (node (lf 1712209) (lf 927847082797678656) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 990896933999181884) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 837761900606865448) (lf 936856480001851440) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 105559559241752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 14965792804) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1827007) (lf 747672308155727880) (lf 1827007) (lf 1827007))) (node (node (lf 86322065875085) (lf 963875884313002048) (lf 909834883848290372) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 9150548916650155622428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944788) (lf 105013292957716) (lf 138553297944788) (lf 138553297944788)) (node (lf 3309863) (lf 8117396131735627300876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 846767993437601828) (lf 13221601413)) (node (lf 127005875298439) (lf 7600815242275805528080) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 8855392014166615818286) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 122608834625584) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 107214061027352) (lf 91266444820518) (lf 3154255887)) (node (lf 1071961176664260774) (lf 954848888546885656) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1080969471202164800) (lf 1728595) (lf 1728595)) (node (lf 16846315739) (lf 122608700686404) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 878307492130979886) (lf 8117396152626348228658) (lf 85771907383428)) (node (lf 4362543159) (lf 981902372551442456) (lf 4362543159) (lf 4362543159)) (node (lf 1549304248285167640) (lf 122604673695752) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 17249018097) (lf 828737105206640648) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939724) (lf 1080977171206242382) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472891) (lf 783718700582027304) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 990873288258060308) (lf 843877) (lf 843877)) (node (lf 3408183) (lf 8117504218126684389388) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 108856349163556) (lf 13355835527)) (node (lf 57727112241161) (lf 9150404794865009737744) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241787979) (lf 837769592691966006) (lf 6241787979) (lf 6241787979)) (node (lf 8255332435) (lf 882803389875388466) (lf 8255332435) (lf 8255332435))) (node (node (lf 26939175854093) (lf 131952334995480) (lf 990883184466690086) (lf 26939175854093)) (node (lf 11216124826914795094032) (lf 1080956277062172696) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8043744303020015894674) (lf 9150666037728258162766) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105597) (lf 111063493050442) (lf 2105597) (lf 2105597))) (node (node (lf 1677910037) (lf 927841589735833654) (lf 8117414170323392626744) (lf 1677910037)) (node (lf 35737953443865) (lf 7822176177757792567324) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855771) (lf 1004423672310235144) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293449) (lf 7748299120674179547148) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 1080981571400237142) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 8043645199630836695080) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 122608700391460) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 7674593213570546450452) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 6936804515414115024916) (lf 1204357)) (node (lf 6509830161) (lf 1135043456478969976) (lf 6509830161) (lf 6509830161)) (node (lf 1630403) (lf 8855419032465845207080) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044840) (lf 882810541465698342) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 2885787659) (lf 878297594512916496) (lf 936852081955274788) (lf 2885787659)) (node (lf 10994736881380318601250) (lf 8855364976076177129488) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405666967755) (lf 9150539925943575281722) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147479) (lf 936853738202202168) (lf 8121147479) (lf 8121147479))) (node (node (lf 7674566190327676371080) (lf 981891931620196380) (lf 882806686598234160) (lf 7674566190327676371080)) (node (lf 4094058517) (lf 864793387331960856) (lf 4094058517) (lf 4094058517)) (node (lf 14832804037) (lf 1135024762163822678) (lf 14832804037) (lf 14832804037)) (node (lf 2105583) (lf 666607514862911496) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 981891933633462330) (lf 7748515319844572790844) (lf 8043618171440365453450)) (node (lf 94905178124558541550665770) (lf 9150449837458353291292) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555767837) (lf 1004413776973873164) (lf 53332555767837) (lf 53332555767837)) (node (lf 3408159) (lf 909804095509233676) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 7674755343157132083220) (lf 2483101701)) (node (lf 30239724216359) (lf 6198808649475800924176) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503777927) (lf 9150422825756193669166) (lf 15503777927) (lf 15503777927)) (node (lf 2072817) (lf 945860936517435434) (lf 2072817) (lf 2072817))) (node (node (lf 15944059559941) (lf 107212048171024) (lf 114356189265956) (lf 15944059559941)) (node (lf 1433647) (lf 9298140877041540218896) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 954868680561950784) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130745) (lf 891820491177246788) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 963862690173468712) (lf 990900775847247920) (lf 14161240211)) (node (lf 101717107957927) (lf 954876376337989656) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510272597) (lf 107764958093380) (lf 6510272597) (lf 6510272597)) (node (lf 8658067569) (lf 801715503818473480) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 105564055797824) (lf 990899677141106756) (lf 88521223348365)) (node (lf 4362575931) (lf 1080949679992864796) (lf 4362575931) (lf 4362575931)) (node (lf 138553297895580) (lf 828743701672427540) (lf 138553297895580) (lf 138553297895580)) (node (lf 3326251) (lf 7748479264659274694668) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 945847186716147748) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 8855193839290336739344) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181393995) (lf 9150548926545760272430) (lf 7181393995) (lf 7181393995)) (node (lf 1974385) (lf 122609505796144) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 107214866432024) (lf 6936804525309719674918) (lf 5301985295)) (node (lf 35737416622121) (lf 1080949679992307736) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020455122562727954) (lf 9298276011418640646208) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846119099) (lf 945864786217418822) (lf 16846119099) (lf 16846119099))) (node (node (lf 954848892909928580) (lf 95668451147822) (lf 846774593460338738) (lf 954848892909928580)) (node (lf 35737953558569) (lf 1135024762163740696) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978123) (lf 860290892048072712) (lf 67626206978123) (lf 67626206978123)) (node (lf 3162371) (lf 8117450172732132589576) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 1135020368882270286) (lf 270351) (lf 270351)) (node (lf 12953559197) (lf 7084369471799921393704) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 105014500835364) (lf 843843) (lf 843843)) (node (lf 3359035) (lf 747678904554389524) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 120952453464100) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 7822257235954015617040) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241738765) (lf 927841585239539766) (lf 6241738765) (lf 6241738765)) (node (lf 1990867) (lf 909832140035276850) (lf 1990867) (lf 1990867))) (node (node (lf 26940249612301) (lf 138549404860440) (lf 7674647268860702900266) (lf 26940249612301)) (node (lf 3691405331) (lf 837765192095219736) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 963886874932985940) (lf 1744981) (lf 1744981)) (node (lf 2072797) (lf 1004423677142073424) (lf 2072797) (lf 2072797))) (node (node (lf 3825410057) (lf 981884785264377910) (lf 7674728341350577111096) (lf 3825410057)) (node (lf 106115288719529) (lf 8855193845887406506012) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675162) (lf 1004384090159480844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375377) (lf 801717702841630732) (lf 3375377) (lf 3375377))) (node (node (lf 1826971) (lf 119857706958938) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 9298023796645367906344) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 122609103093796) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 8117333085738890510356) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 828743702276407316) (lf 1204359)) (node (lf 12953329809) (lf 783705503086870544) (lf 12953329809) (lf 12953329809)) (node (lf 11953940565910645915652) (lf 1116985074618466344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 1004417077253636134) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 878304191582781456) (lf 909834881834975268) (lf 10403029131)) (node (lf 11745452171) (lf 8043735258429244735504) (lf 11745452171) (lf 11745452171)) (node (lf 113813078204559) (lf 9298122885732774887482) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130791) (lf 105015709335608) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155217544) (lf 1080971123422527516) (lf 945857082320945200) (lf 936836693155217544)) (node (lf 4093943829) (lf 102261024309272) (lf 4093943829) (lf 4093943829)) (node (lf 990909030104334484) (lf 1117012562409160794) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056431) (lf 747672307484622856) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 1080971125435793466) (lf 7748542341442337062972) (lf 51131384569877)) (node (lf 103916399648923) (lf 9150512887853136592924) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369941) (lf 990896930777956364) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 6789203536828359393292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 8117504222524730900500) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 7822122127965194256400) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13356277897) (lf 7896071250339426730030) (lf 13356277897) (lf 13356277897)) (node (lf 7584210991) (lf 105015306240048) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940491) (lf 1116999919636250640) (lf 765703199339659302) (lf 9731940491)) (node (lf 25841409253391) (lf 9150666003643397701648) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223377) (lf 963875879816708160) (lf 6510223377) (lf 6510223377)) (node (lf 8389615707) (lf 1004413780731969604) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946329107) (lf 107213658783784) (lf 945870276460675120) (lf 1946329107)) (node (lf 135802102669479) (lf 1117005965339246616) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272537) (lf 860268901815189512) (lf 6510272537) (lf 6510272537)) (node (lf 8658034785) (lf 990866690986606600) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719763613) (lf 1116998271643877440) (lf 936859780147445834) (lf 121508719763613)) (node (lf 8389107771) (lf 9298239962830412316700) (lf 8389107771) (lf 8389107771)) (node (lf 778327) (lf 1004410478975811604) (lf 778327) (lf 778327)) (node (lf 3178801) (lf 8117450174931155845132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617434119) (lf 3539313) (lf 846770192460890148) (lf 2617434119)) (node (lf 31338833174565) (lf 7600842263873569800208) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416439435) (lf 9298140893534214635566) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577312605488242360368) (lf 122610311200816) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13892722831) (lf 116559171977240) (lf 7674692302657953431590) (lf 13892722831)) (node (lf 62126769446959) (lf 819747494782369816) (lf 62126769446959) (lf 62126769446959)) (node (lf 133605361361107) (lf 8043744299713359953998) (lf 133605361361107) (lf 133605361361107)) (node (lf 1711438235534573628) (lf 108864469794886) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 5838675991) (lf 1116988376039227438) (lf 882803390479368242) (lf 5838675991)) (node (lf 66524279136297) (lf 131948912312344) (lf 66524279136297) (lf 66524279136297)) (node (lf 104575551798932480008470554) (lf 891817738707189768) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3260675) (lf 990866691792273416) (lf 3260675) (lf 3260675))) (node (node (lf 778267) (lf 116559172075604) (lf 778267) (lf 778267)) (node (lf 1135012671898730652) (lf 9150404808059149271080) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925351) (lf 14965669924) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 891794094777729044) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061023700435124228) (lf 3473791) (lf 909824986230177828) (lf 9740061023700435124228)) (node (lf 57728186064937) (lf 9297996761853464100880) (lf 57728186064937) (lf 57728186064937)) (node (lf 6241689613) (lf 1080963973644025910) (lf 6241689613) (lf 6241689613)) (node (lf 16846315699) (lf 1004418177570586674) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429028706310520840) (lf 783715955829489692) (lf 7305739408983605051434) (lf 82209907429028706310520840)) (node (lf 133603213631667) (lf 963865983540641816) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 981901273442500692) (lf 51132995625029) (lf 51132995625029)) (node (lf 1056891) (lf 1004423677276291154) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 1080963977066709046) (lf 7453376419664914595896) (lf 3959660571)) (node (lf 105565532897448) (lf 783712103512260636) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555817045) (lf 1004393985764278284) (lf 53332555817045) (lf 53332555817045)) (node (lf 3522833) (lf 891789696731217932) (lf 3522833) (lf 3522833))) (node (node (lf 1564815) (lf 1117012567442522202) (lf 1564815) (lf 1564815)) (node (lf 141300197728441) (lf 7896161319033439420456) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 120959097602084) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 846758097833033748) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335435) (lf 3277145) (lf 7674692292762348781588) (lf 1335435)) (node (lf 319523) (lf 927820693310210064) (lf 319523) (lf 319523)) (node (lf 12027736550504854511682) (lf 9298275998224501112872) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925291) (lf 122606687420454) (lf 1925291) (lf 1925291))) (node (node (lf 13624270987) (lf 927848735286345744) (lf 107759119400996) (lf 13624270987)) (node (lf 15771984011) (lf 9298113855443775946768) (lf 15771984011) (lf 15771984011)) (node (lf 8191291231262545068174) (lf 1116994970223116346) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880247) (lf 1004411581171810364) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 936852081955274800) (lf 5570453523)) (node (lf 30239992635415) (lf 927847081589604376) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986667591) (lf 1135039055815114848) (lf 7986667591) (lf 7986667591)) (node (lf 2023647) (lf 909801896485879816) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 1135014320964337722) (lf 990895279094595644) (lf 85837127663781805736280084)) (node (lf 138001260109979) (lf 9150539909450900865052) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766869) (lf 122605478903828) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326245) (lf 7305739392490930634764) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 765703198936973348) (lf 9463472261)) (node (lf 127005875314855) (lf 9297861653864642740240) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362498449544) (lf 927837187193028654) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175194319) (lf 122608163455024) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537279629) (lf 107212852920344) (lf 882796790993518630) (lf 10537279629)) (node (lf 91277957943849737030778894) (lf 783712100156669976) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448465) (lf 981890278326222912) (lf 14027448465) (lf 14027448465)) (node (lf 16980599027) (lf 1004418178778546244) (lf 16980599027) (lf 16980599027))) (node (node (lf 5704491029) (lf 1134999476013858856) (lf 6936804531906789441586) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 116554675683352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120868889) (lf 1004393985495842824) (lf 8120868889) (lf 8120868889)) (node (lf 8657838145) (lf 6936804508817045258248) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719730829) (lf 963883583041880142) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 7084333443002902364200) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 1004413777510744084) (lf 1827023) (lf 1827023)) (node (lf 3391797) (lf 7674755338759085572108) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 97859890708516) (lf 10134560903)) (node (lf 26940786663433) (lf 8855220860888101011472) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576127045770) (lf 9150666020136072118318) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194321) (lf 1004403883919212594) (lf 16175194321) (lf 16175194321))) (node (node (lf 13892706439) (lf 119857706909720) (lf 882796793409601574) (lf 13892706439)) (node (lf 62125695639569) (lf 954855485616750616) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410953375891) (lf 981897974907617358) (lf 120410953375891) (lf 120410953375891)) (node (lf 1711438235534327868) (lf 1004418179181199434) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 12282159239) (lf 837769597188259894) (lf 990889781536456754) (lf 12282159239)) (node (lf 8120705081) (lf 1135039055815114776) (lf 8120705081) (lf 8120705081)) (node (lf 121510733373595) (lf 1004417075240370184) (lf 121510733373595) (lf 121510733373595)) (node (lf 3482023) (lf 6789068428839538032652) (lf 3482023) (lf 3482023))) (node (node (lf 1319067) (lf 981902379597906006) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 9297996775047603634216) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 105015977410596) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 81370840072212) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9731907719) (lf 102265520676922) (lf 846777889042399268) (lf 9731907719)) (node (lf 101166412513416) (lf 8043645186436697161744) (lf 101166412513416) (lf 101166412513416)) (node (lf 1495245659191148556) (lf 9298276005921082507318) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16980533461) (lf 105015306682418) (lf 16980533461) (lf 16980533461))) (node (node (lf 79724190736521) (lf 878304192388087836) (lf 882798992432857130) (lf 79724190736521)) (node (lf 1089973376620322978) (lf 1116988373152940056) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241820693) (lf 1135023662652194900) (lf 6241820693) (lf 6241820693)) (node (lf 1007735) (lf 122610311299164) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 1135007172595253302) (lf 8117477220718175928376) (lf 10537361547)) (node (lf 1116998273120780456) (lf 819740900531290140) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241869909) (lf 1004400582834143244) (lf 6241869909) (lf 6241869909)) (node (lf 3424537) (lf 990868890009763852) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 136350381572192) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231151776) (lf 9150539916047970631720) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781927) (lf 1004396186532397094) (lf 16577781927) (lf 16577781927)) (node (lf 3375437) (lf 990873288056373268) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 7305712375291212873748) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 1117024662070427760) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 9150548923247225389096) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 1004403883113906214) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11342585993) (lf 878287698908119056) (lf 101162049536036) (lf 11342585993)) (node (lf 1400875) (lf 7822347307946563190800) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 9298023806540972556346) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16913416404) (lf 1004410481391730744) (lf 16913416404) (lf 16913416404))) (node (node (lf 114909770817677) (lf 963859940924637212) (lf 936846584397054000) (lf 114909770817677)) (node (lf 3825623077) (lf 100062001020952) (lf 3825623077) (lf 3825623077)) (node (lf 14295916741) (lf 9298140915524447191126) (lf 14295916741) (lf 14295916741)) (node (lf 115457138689183988937637950) (lf 8117197971152999383048) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 927848738104918074) (lf 7305793462074738245692) (lf 12550627467)) (node (lf 67623924949035) (lf 9297996768450533867548) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 1004410478438940684) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490077) (lf 828739301008605196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3490139) (lf 7674728321559367811092) (lf 1089541)) (node (lf 1466531) (lf 1080943082922508304) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 9297978763947629002798) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 1004411579963850794) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 981874338628845584) (lf 990902974870536228) (lf 1155085)) (node (lf 1400973) (lf 981863890047156240) (lf 1400973) (lf 1400973)) (node (lf 6510223439) (lf 8855365002464456196160) (lf 6510223439) (lf 6510223439)) (node (lf 8121147497) (lf 990895278490615868) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013723795) (lf 864783498371137576) (lf 990899676335603760) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1080969471201902616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 14965792816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445859000902036996286) (lf 6567788562548890320904) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186389) (lf 963877535526600768) (lf 8117504248913009967172) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 981870487116922908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510666338460) (lf 122605479002132) (lf 121510666338460) (lf 121510666338460)) (node (lf 3162411) (lf 7231970430594467725324) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 882796790993436708) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 7822176171160722800656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107553867) (lf 8043744282121173909550) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 111063492804656) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 100066497314840) (lf 6936777503711955402790) (lf 5301739535)) (node (lf 1071961176664260750) (lf 963856087935844376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 63228026216531) (lf 1116998268757999680) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315707) (lf 909835989198389318) (lf 16846315707) (lf 16846315707))) (node (node (lf 954848892909928580) (lf 963865988708352046) (lf 828760194950823986) (lf 954848892909928580)) (node (lf 3825655849) (lf 117654187327512) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 860285394489851912) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 7231970428395444469768) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414155484147122316) (lf 1080977173353726030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 8855220874082240544808) (lf 12685107357) (lf 12685107357)) (node (lf 876645) (lf 1004423673115541524) (lf 876645) (lf 876645)) (node (lf 3424567) (lf 936825695286984716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 111055640854564) (lf 11208417415)) (node (lf 31339370061861) (lf 9297978747454954586128) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436432397) (lf 7822284278442500816950) (lf 5436432397) (lf 5436432397)) (node (lf 7718199347) (lf 1004410480989077554) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854089) (lf 131954482479128) (lf 846770192460939306) (lf 26939175854089)) (node (lf 11216124835161333628944) (lf 1116985074618007576) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8929188018558074372242) (lf 9298239990318203011150) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249050845) (lf 122609103339594) (lf 17249050845) (lf 17249050845))) (node (node (lf 2214797333) (lf 927848737836482614) (lf 846777891995222072) (lf 2214797333)) (node (lf 66524816023593) (lf 7895963154052764991516) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407790235) (lf 105012488110088) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326217) (lf 666609717644263436) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 1117010366271782998) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 864783493874843688) (lf 1564847) (lf 1564847)) (node (lf 1089999768120737954) (lf 108864469516324) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3547567) (lf 8117315071340380995604) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 7305739396888977145876) (lf 1335429)) (node (lf 6510092321) (lf 1135043458626453624) (lf 6510092321) (lf 6510092321)) (node (lf 1663171) (lf 9150566937645734903848) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860028456) (lf 1004410480183771174) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5033271307) (lf 819744752043212816) (lf 990895278289027108) (lf 5033271307)) (node (lf 10994736874783047434250) (lf 9150512881256066826256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300559) (lf 9298113878533520130106) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 945860937456959544) (lf 8121147447) (lf 8121147447))) (node (node (lf 936828446616682632) (lf 89620667432988) (lf 891813885987192880) (lf 936828446616682632)) (node (lf 3422855189) (lf 954865381221548056) (lf 3422855189) (lf 3422855189)) (node (lf 121510330671253) (lf 9150666042126304673878) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105567) (lf 6789068426640514777096) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 102265520914490) (lf 8117450201319434911804) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 9298023790048298139676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 1004417075508805644) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 936825693676109836) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 7748542319452104507412) (lf 4630585349)) (node (lf 30239321546759) (lf 6862891436130552741904) (lf 30239321546759) (lf 30239321546759)) (node (lf 127008023109831) (lf 9297996778346138517550) (lf 127008023109831) (lf 127008023109831)) (node (lf 16913400042) (lf 1004418177033715754) (lf 16913400042) (lf 16913400042))) (node (node (lf 1946296333) (lf 1080953530431176720) (lf 990907372917112868) (lf 1946296333)) (node (lf 26941189349415) (lf 1080943082923098128) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412305) (lf 8855392024062220468288) (lf 53331750412305) (lf 53331750412305)) (node (lf 17249018041) (lf 1004411581708681284) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161436819) (lf 963877533915988008) (lf 936859778536783920) (lf 14161436819)) (node (lf 101717107957911) (lf 963883575726948376) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120885333) (lf 14966128703) (lf 8120885333) (lf 8120885333)) (node (lf 8658067553) (lf 828737101985349640) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914654638229) (lf 107215269396544) (lf 8117477228414757322822) (lf 103914654638229)) (node (lf 35738222026781) (lf 1116978477548699676) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 860290892853379092) (lf 1826911) (lf 1826911)) (node (lf 3359023) (lf 846753702739410956) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 990883183660941348) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 9150341744470226436112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107521035) (lf 9298122879135705120814) (lf 6107521035) (lf 6107521035)) (node (lf 70926084153393) (lf 115461539381296) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9731956875) (lf 105564055535640) (lf 7231952430489609371686) (lf 9731956875)) (node (lf 26941189333009) (lf 1116978477548142616) (lf 26941189333009) (lf 26941189333009)) (node (lf 120410953392339) (lf 7896161339924160348238) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298289549712696230074) (lf 1004418178912763974) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 116558702747780) (lf 107214061436974) (lf 7305793456577180106802) (lf 116558702747780)) (node (lf 35737953558553) (lf 119853210615832) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398212635) (lf 1004406080123928584) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 891787499989942280) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 963886874261880867) (lf 778273) (lf 778273)) (node (lf 16980123837) (lf 7822239234749645635624) (lf 16980123837) (lf 16980123837)) (node (lf 843811) (lf 122606686879780) (lf 843811) (lf 843811)) (node (lf 3391803) (lf 81367081975828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3383707) (lf 6979715108) (lf 1122313)) (node (lf 57728185999397) (lf 7896044212248988041232) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241787973) (lf 954863183003811894) (lf 6241787973) (lf 6241787973)) (node (lf 1990835) (lf 1004413779524010034) (lf 1990835) (lf 1990835))) (node (node (lf 44533509398541) (lf 138551552344088) (lf 801734199140040746) (lf 44533509398541)) (node (lf 7717969971) (lf 864786790262095896) (lf 7717969971) (lf 7717969971)) (node (lf 6241820755) (lf 8855401042256591503444) (lf 6241820755) (lf 6241820755)) (node (lf 2072765) (lf 122609505992784) (lf 2072765) (lf 2072765))) (node (node (lf 84626873552489231146975240) (lf 981891933365026870) (lf 7748515317645549535288) (lf 84626873552489231146975240)) (node (lf 136902151184567) (lf 9150341751067296202780) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 105012755988492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408145) (lf 828739301008506892) (lf 3408145) (lf 3408145))) (node (node (lf 1237135) (lf 119859854442586) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288176160) (lf 927833888658145320) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892455) (lf 114362027737124) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 765693307493105684) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 7231970434992514236436) (lf 1335431)) (node (lf 105563922071696) (lf 819734300642705424) (lf 105563922071696) (lf 105563922071696)) (node (lf 14295801989) (lf 1134999473396383784) (lf 14295801989) (lf 14295801989)) (node (lf 1958123) (lf 1004418176765280294) (lf 1958123) (lf 1958123))) (node (node (lf 11476770955) (lf 864780748316999696) (lf 936856480001851428) (lf 11476770955)) (node (lf 15772016811) (lf 954842292282884112) (lf 15772016811) (lf 15772016811)) (node (lf 131405532717199) (lf 981886979791339578) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130775) (lf 122607895380024) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 1116982328255512604) (lf 990893079265738800) (lf 1204243)) (node (lf 1387141674337452052) (lf 1080966172666970136) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1761367) (lf 1135026961187078234) (lf 1761367) (lf 1761367)) (node (lf 2056415) (lf 74770012209160) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 1116994973108994106) (lf 8117477222917199183932) (lf 51131384569869)) (node (lf 138001394393267) (lf 7896161312436369653788) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820701) (lf 1004423672578670604) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 801717706465624076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 936830093333495828) (lf 2483200005)) (node (lf 100617059377319) (lf 7895909104260166680592) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027382921) (lf 864786792409727022) (lf 14027382921) (lf 14027382921)) (node (lf 7449731119) (lf 105015708942384) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 1134996725959720976) (lf 801731996492890150) (lf 10537246859)) (node (lf 61026049810471) (lf 9298239956233342550032) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 8855401031261475225664) (lf 7583965201) (lf 7583965201)) (node (lf 8389615675) (lf 936856487451033668) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946361877) (lf 1080956280485314600) (lf 990906273405468720) (lf 1946361877)) (node (lf 100617327796375) (lf 1135020364117164056) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885273) (lf 1004384089891045384) (lf 8120885273) (lf 8120885273)) (node (lf 8658034753) (lf 74773770403848) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386137229) (lf 1116999922857476160) (lf 8117513259410799607882) (lf 103914386137229)) (node (lf 68723570860061) (lf 9298275991627431346204) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 891817739512496148) (lf 778319) (lf 778319)) (node (lf 3211569) (lf 882782499758440460) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 882798990016725028) (lf 4764917767)) (node (lf 22542605918217) (lf 7822203192758487072784) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314768011) (lf 1080959575597514798) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323012656) (lf 12818645040) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 11745222795) (lf 116561319460888) (lf 8117414160427787976742) (lf 11745222795)) (node (lf 62125695688721) (lf 837761893560287256) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410819158163) (lf 963883576398102606) (lf 120410819158163) (lf 120410819158163)) (node (lf 14020102025499227422780) (lf 122608834904134) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5838921751) (lf 1116999921649516590) (lf 909824988243640370) (lf 5838921751)) (node (lf 66524279136281) (lf 136347495694360) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 1004411577682149384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 666609713080860684) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 116561319559252) (lf 188431) (lf 188431)) (node (lf 1564735) (lf 7084387486198430908456) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 105015306240036) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 936830091722522644) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061028098481635332) (lf 3506559) (lf 936846584397053988) (lf 9740061028098481635332)) (node (lf 57727649128457) (lf 7600923328666862616592) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495245659191197764) (lf 1116992771199860790) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16309182643) (lf 990896933328093234) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 819744752848519196) (lf 828755796904312874) (lf 82209907429036952849072140)) (node (lf 133602945163411) (lf 981880382318559256) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995624981) (lf 9298140914424935563348) (lf 51132995624981) (lf 51132995624981)) (node (lf 1056887) (lf 115461539561554) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 1080971125167358006) (lf 8117459206319666413624) (lf 6107144219)) (node (lf 1116998273120780456) (lf 8855220867485170778140) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321755) (lf 105012756086796) (lf 6510321755) (lf 6510321755)) (node (lf 3277077) (lf 909804095509135372) (lf 3277077) (lf 3277077))) (node (node (lf 1826959) (lf 1135026965952036954) (lf 1826959) (lf 1826959)) (node (lf 869299194305118368) (lf 8043735271623384268840) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 122610311200804) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 882786895388868628) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 7748479269057321205780) (lf 1597579)) (node (lf 352291) (lf 954842291477086224) (lf 352291) (lf 352291)) (node (lf 12027736546106338197510) (lf 7084369475098456277038) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 860288695306485802) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 954852740864573456) (lf 909835981346619428) (lf 11476885643)) (node (lf 129204361715851) (lf 963849491537641488) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092566125297806) (lf 1135009369001033786) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781975) (lf 1004413780195098684) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 783718705078321192) (lf 990895278289027120) (lf 10134659219)) (node (lf 65424633258023) (lf 954868679756480536) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 1135043453861691488) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023615) (lf 945830694041714696) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 927847087293972544) (lf 891820485338775620) (lf 85837127663781805736280076)) (node (lf 138001260044443) (lf 9298113862040845713436) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733455517) (lf 860278798225293332) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162407) (lf 7453313345080875483148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 91262686642212) (lf 10000343173)) (node (lf 127004935774343) (lf 6420223621556246741008) (lf 127004935774343) (lf 127004935774343)) (node (lf 13289160840) (lf 8855364992568851546158) (lf 13289160840) (lf 13289160840)) (node (lf 16175194287) (lf 107764957872176) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246853) (lf 92369915805720) (lf 909818389160394790) (lf 10537246853)) (node (lf 96218744414351) (lf 837755296490422296) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595473) (lf 8855419045659984740416) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980599019) (lf 990899676537126980) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980732527781374738436) (lf 819750800632234030) (lf 7231952437086679138354) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 1080980466318344216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967193) (lf 860280996443275272) (lf 8120967193) (lf 8120967193)) (node (lf 17249050873) (lf 7231952413996934955016) (lf 17249050873) (lf 17249050873))) (node (node (lf 6936696433977169445004) (lf 981897979403911246) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 7600842277067709333544) (lf 8389107741) (lf 8389107741)) (node (lf 6510321745) (lf 1004417076045676564) (lf 6510321745) (lf 6510321745)) (node (lf 3424565) (lf 7748542315054057996300) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 101158828245028) (lf 11208302727)) (node (lf 57727649128487) (lf 9150368766067990708240) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173196812426) (lf 9298239972726016966702) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952529) (lf 860290894866645042) (lf 17248952529) (lf 17248952529))) (node (node (lf 13892968591) (lf 119859854393368) (lf 909818391173873702) (lf 13892968591)) (node (lf 62126769446929) (lf 963862685005709336) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605092909203) (lf 1080977167783559246) (lf 133605092909203) (lf 133605092909203)) (node (lf 2072827) (lf 990902981514461258) (lf 2072827) (lf 2072827))) (node (node (lf 14429642887) (lf 878304194132918326) (lf 7231970454783723536440) (lf 14429642887)) (node (lf 3825541145) (lf 1135043453861691416) (lf 3825541145) (lf 3825541145)) (node (lf 138003542139035) (lf 945860934235734024) (lf 138003542139035) (lf 138003542139035)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 117658683703382) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 7600923341861002149928) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 122608163455012) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 747678905225494548) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11342520455) (lf 107215269134371) (lf 882806686598234148) (lf 11342520455)) (node (lf 12349415590) (lf 864770299735310352) (lf 12349415590) (lf 12349415590)) (node (lf 1695823) (lf 7822284280641524072506) (lf 1695823) (lf 1695823)) (node (lf 16980582613) (lf 122607492726834) (lf 16980582613) (lf 16980582613))) (node (node (lf 114908697059469) (lf 864780749122306076) (lf 8117477213021594533930) (lf 114908697059469)) (node (lf 1089971177395601554) (lf 1135002771930857496) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5704818709) (lf 9150666041026793046100) (lf 5704818709) (lf 5704818709)) (node (lf 1007727) (lf 5460866824533992112136) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 7748569360841078079544) (lf 12550643867)) (node (lf 136352328261800) (lf 7084387479601361141788) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725718605909) (lf 860288693293219852) (lf 68725718605909) (lf 68725718605909)) (node (lf 3375389) (lf 76972793561100) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 136352529055840) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231119008) (lf 9298113868637915480104) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 122606686961702) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 81370840170516) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p35417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127224dc5bd093512862de84a086770f9419d433f87ca0cfa1a0c3e506810ea61f183a887470f8c1d143a187c60e82126c223049909261118248849f088c12742fb844e0bea17fc22705fd13ae20884ea89cb104427242478446091a295c5bb0a5514a62dd85288a4f16ec293433987ca0ce219ec3e5067947861f191e08607089c18142fd844e0bf2180c22706010a8611282a088631034218445d881e117222fc40f08bd13a620884e88a4716ec29145258b7614921fcc3e107f10fee1f083fa87ef0f841fb45718b7215c22b6c5b90ad915ae2dc856a8adf16e42b752bf881a4afa271c41109c549961099264a42316ec908522d844e48b290ac3e52429205e0238816a59b044c031824aa59700f4044477d90b21df2163c247049a17e416340db8586036c06980888f1b1e340ed52c980721052963c5d70d051f1e42c87c6a58b084c1fe52c38312053a960c05f00d610fa95fc06b0bfe10c295ec0db01ae009220ac40308294aee7fe911f03223e428e3c187238d139e20884e6a5730f9c069920ca56f08041d7817503394ad61018839033a1e263f387888d871b0c1d14fdb9fb642647e984f7213514be29e85390a5e2d1a959c63b0c72179a77fd2b3256a06540cb8efea56b3c4c0c88f06a5673c4478281931e954ac602f92af807e0222273c67709cd4a9e9538918a55b05f405b81bea55716ec34f84290a51139e09784e6a55302bc51452a7936e0ebc4cc43a587c60e923d6c7d90f594a9609284e8a547004400c8088a54317f494e529f802a022294ec05f0499138e2dc85bb09c517f62fe85f90e4d4a6e16b8c3aa15f1b0c1d24fdba15e3f6427a8fdaa15f140427c90aea5331d0c1fd52978822139a94ac5f1009e211e30580770fe7211c3b2c82b0ec91ebe3f987aea527031415d43a787c60e9a948c3e30d860e9a947c72b0dad4a3610880bd02210b261f382c8a5170f8410983f6a51317a4305428b843e02341455287858a4a1632386430bcd4a0e28c8544a503110c21f8491086149fe2f48414a4fb11cc238846723453c0e7818f2f01d63e1a781c0ef01e23c0a93dcff302d23cba93cc7130e121ac293bc72d0dad49d61f1866b0cde0ea2939c3e30cd619bc1d14291843e024414852718d1219b428a47ef90561fba937c6ef0d051de63ec8778a4db17542eb86cea3c717fc8f1526b827a06728edc63523b549a631a83df05ae031415c526781a60442932c3d124c71d0c1fe52618e620fb292fc5b10e7212e42e1525d842a0ff292dc0bd016e47140318024a4b31e9c3ca52578d7a1cfc3935255881a16f42dd8430822b0244147410f822a07840874a5385a20b6c52952538bce19e43175251825e13aa193c3dd064d493e3b087eaa49b103403280df0861492e01291e905ee0cf2924c09908b5491e43787ae833716c42e1819b0f0320bc35fc8630f011af635f86bd0bcd3cce83490c104ae3cca922c61f0c95092e111824aa487026422e51e38446478a1ffc3e10e8e0dbc1ff524187c20ffa91fc215022948f60bb8556a47718d41688658a47318d411682baa40316f406f9200a46f026422f449f881a0b2424f806b086148d636284d50ad948c62d8820f2462170c919c7e3106b20dc41a5231841e0fc2917c6bb02f20e3a916c677025e0bfa915c0d32453085408541c98cd2179c34a8684838f071c0ee81c8a44f17d402c8420a44b095c911c229244301d43cb876190ba1d8290fc0430289487608280c0a43706dc0a2521984e208a290bc26b0451485635181610679484e0dc8146a4231a8c0b085268eef212c3bb520f83c2077c164871b067d483631f82c8829f1b042b64149829e00340a45209881e4822905d2030289482631380a308b9481e36583a2a40b179c325866b0e4d480e090811f03f147ce2f980030c161e7e8f9879ea403192424f51ff87ce192416451fd87ce0b1a8fdc5bd0c92128a8e2c1a5035a02dc0fc811f0446030401281a5035a47128e8c22723a147e6421860aa3ef47a40fc51f58b7a127a3fcc82b0ff11fce437884c8e9f1d3c3f94003800600042f98232a3e7216c421480190a2200240bc40b23e51e9e42d87a68eaf1d5c40b48458be2107a3a9c75310891fd63a987f48f4321743d051f38a261062161c3e7058547c63d0885d0f5147be42d879ea3db17cc30551eb90661dc6428877082bf056c0af8024a3d305740ac802487fb0f841fe51e78d8206042b651e5818a0b4c07c51e380d609328f0c3c304260ff28efc7cd10de217a1f7c3d907dd477631a84b30e7216cc10685c323b720cc3aec75d109e195a8ecc07b01020092635cc6b06ba0d141ac8bd498d74764635834717d547661a583611799475e8ea91d706c60d2c58051d7a3aa31ac1a48b28a3ab0d741a2835b1615474e29d85390a5a2d2a8e8c1230cde0bfa8e7c1df03ce07128e6d1cd22e211ac8be51cd88da11d48b551cb83c207a40e251c9865a0de2114c21b0451450e8a191c9060a0c4483b51c9a2920c1c84651c78e221c2414c83a6911b22344d9889905ae2512446c88d12a60b4c4585143a286420c1859162911b0b5416f888ca38b019c0fc51c385aa0b7c52f51c18e1e1c240c5856ca37f011420c5039808605327abc4f109f640e2785d1bf1e1600a40168f569e1746fc78580331dfd46fe0158031006e3c028dec20f07d9) (ReplayFast.packedGroup 6 0x31629dac7090e1a4ece2b793b183d247d29d7c6b70d6a32629ccc36d24821c2c3869398a75b4c240cf53ab85ae4a8462c53a98f0e1f529d3c1750d6e4c2c0cf53a58e5e497c999875d90661bfc3ae52d38b264b4a9d1c29523f94e861ed87cd0eb60e3c0a882e906794e7e115828705894e760f4856ea73708dc16282c30e364cfa9a2c2d705ba0f041fb934506862f241b68afd184a04dc0a981a301d205ba9ccc23705924cfe0f7833ea383062c99f91c0a72f0bf417d812b24694e562679210a5430f049a2417381be4a8209ac13502e5472e0e391cb038a043401f807d02f94e4e252928ca6c30f8c9b05391807e496c012538f807e4e3692d8088a71707a408952e5841e4b929c4c5dd0d094e1e21384a0a70b108c21d53838b8647ac9a85381904220ba9bfc3ef033e4df63c387e2a6f74cc420a53798c66031c3ba53778b22170a9a5c06f08794d169a5829307fa07740f09344a6eb1d2492e5371842202f49b8537385264a429b8c08702154d0e0ba934282fb05ec0be8024a6870edc9a15263842a498a9b7c82110114db60bf9290a6d73e447c584691f194da614982aaa6cf1a6c3935365888e4d8e31b8486a6c31b1c1d286718ce21c9a9afc21326bb1d241fe42b98c6e0ae29adc7530f2d4d1e0bf9346a6b34d6423a846d22454d66893846b22614d5e06286350ee94d563348684a6a705d41d7819ea63b07fc9a683b726394d4606282d301ed4d3e9168570a69b164c39785c2a6970a4c384870d074e07a49875349829e48b4857534785264d169878715074d4d0e35b8390a68315c499fd22d07494cee398933aa67b1d24330533b87de4ce636c933790961f7299ac0d525194cce39c927f24bd4c560e99314a6631e743f8532fa48e1db2996c6bb088e155a040c0810176043a995d1e9067d4ca60668488a64f1b342b8417382e60672992c4c1010e4c8e154810ea64302ec05a8024a63f15c42b784cf0b594c6698c82c4a63b05d42c98203105e1afc057819ea63712e416f92e4a63308dc8eb52e38c664b8a98bc2d3018a4c561f792ef01ed4c4e9598660a61b18d416a930ca623034c987c29323f94c3697988550cad1e3635f878ca6171b64984c78910d54c1e043810ea60b034c9465303884a179a980c05f04954bfe1258340a5fb49fc2e152fb830215ba974c20325d14be60c586cd0add4bde09c819ca5eb1c6c294465b87220a1c8fe46558cb61be432a52f384024bc639d83eea5df1dcc3f152ed81a647f2975c73d07dd4ba692f8781033d4b9e06992d4a5cb1cf41f79233a466170a971c0c7090d4b8689384711f214b7e0cf87810b8521563f28854a5bb02bc0d152db8b864b6641a8852a5af034c14992d58c7e47f2950c64923f90aee31b82baa5271d5c3f6528788d6425a93fc6d9109620ba930c26520dd496e02d805d03f11e463ac8790a497076c420477581ee195c3ba8854a47b18f4250523980260222918c4230a51489606380f8a42f18f4330520f8c7e0b128f2c7d7107147760978677060146f642586dc94a7010c92d449f87ce127a43cc3e5249521de2bb91dc858f088c163487587ce4a1a439c2232541066e101819a90df00b4912486385a248e2430c3d924612176017927e90b70f7c949485985ba294a42bc3d924c1045630a811490a316cc91e484583c6483a41bc405108920ae2f5921687e30f641f842b987be0ae2146c21f05190a3e10f828e904f082c8f245c38b62170a20ec40508391086202842086530f741944235843a08d2119c21d04650aee1ef82ba86570f74195432587ba0c92191c3dd06450e361ed838c857b0f7c15e47e787b246f21f6c3d907d90fae1ec83ea89971024265441f880a107a264c409099115562d985548aaf16cc2ab44878b6e121a2a9c5b30aa51e3e3f3878e8fcb1f9c3f247d78fce1f5a3e5c7e70f951dd63f3877483b720dc0ed4787906e1e1a401c8371005203e41b880e8fb320dc4134773906e1dca003c7d9000d1e763ec879c8ecf1f643b3475990561d623b5c82b0ed520664158818909f2144427480d90a220323d8c8510f611efe42c87be9097218c430482190c620823ffc8630ffd1f3e43187ce8f7b218c3de483d90de20f23adc86f0eb5207e437881e900f21bc40347cd90de1f323e1c86f0f852076425881c8f73215c3dc47b790ba1eda41dc85b10751d3642d874c9027216c409470790ea1c1a438c8790e0d21b64388706908321dc383483f90e61c1a41ec86d0e0d174e41e85d2907720ec2e947939082174a3c8c83f0ba5076e3c881da8f1f1e4c0ed478b8f1e076a3adc78b03b5001e3ad80068eb31d6400347558eaa001a3a8c751000d1d363a68006a5a7080c2d885c3105e4b464318861259f1adc36b450f808e143c20c438b87b60e2a1c7c3db071d0e461ed8390890b16dc24244898b6e1222266c40909993d5e27f8f56a58716e496146c387c61b0a0a7c5b9029d4a661f09298a53b088c94e51bf881646fa857c3e3215d4a9620892a4a4bf083492f42918c2a0a42933c21524cd49262079248a4a319dc9285237881e48da917c3db245d490e2079242a44f101491352358b7248d2906c3e72419481e1f19206a3cf16848f342c587ce0b12165c3e70595128e2de84a28ad316e42b4441988161062230c40f08c1116e207845a88b3103c22c449d8b7a)) (q (ReplayFast.packedGroup 6 0x7d40f193db1df61c44252945b0e3e394c6b1827b0d623a4c35594009ca73bec0f587190ade1c4425287230cc2394c0788651151a2abca198aa8a8f30f941f3845908b61754009824ea8b71c8c0fa83e507ce12842128427049d386630d92369c1b004c0604e098ab248da702c50d237d373630d862e9ae735cc6e64e018a2206e40a44d9f8036052a6b9d4591c020c3c1858d9f1c1238146b983e307c2516c0a44d73837606dc70c8d7308ea205c7065477a3ea10c2702ce0528eb0f94a39c3e106f140e60dc9038a8e31bb4344546f8cda51b63768686a8d71c4438f86b0a8d317c494454678cce519608e84caa8c704940a54e0584fe3812a30c04108314a9633692a4a8bf0f94a2ec3e106e938166e694591c020f941f083071c09516e33f83d49c0b0dd4702545987c60f94a2bc66f05f951561f283e728a7017c12353ab8c6a4eaa91ec4bf247951461dd8856a89f0f6c35b883ca89b0ec40ab869105d60d1419388570f861f6a998d3310451512e1128223058919d626f852a8ce319d433853a3804a4af49d1487785ae21daa24c0af03fe067aa22c67d25094d8e8fe82c9052e08e42f34a6994d2320a981c0cd26c5321e8fa84a108a64c0a534ca6916fe321c642853f16194e4e2618442990f19fc640c3bf190d29a62b985a30b3e320c6438c810e5e1ad49c981fb042229a29c9c5a3190e167c64086b519061cbc288857307562c34104939314d329a425a9444a88f106c21f53938d6a1cbc05e81bf03d24e4ca22d435288720bc42586d2a88320d43ec85c30396155a93fc5790d6a1cbc101934d077e49faa1fc18b0d9a15b2a1ec0cf01a20092a1dc1750d6e0e3aa1cc3c9252150de3508340a86b1cbc2bc85c2a86715dc22384a7236550c61e683fca85f1a440ab8328a85b0854a0ec373283950ae2c9819ea8531f1c3e854278b364e9aa12c79d0f25508e5af93a716315086136906ea83f17b420a541d8e8e49029d3c3b7274d506ea0d941d210e09a488c541d84ee09c482f541b9e5e3d141358f18a833057c294541786ae054c3478328a82b14142b854138a6e14f4676541182c214aa568c57915a1503e1db93c4825b1ad49e24129825a04a40fc540d8b1e16442bb8baaa817133c29154098b1e164456854078b1e16442c48b9ea80b081c1dd873128070d6c1f65401a8022ac42538a8ea80312d42558ce0a7ff0f8c0bf81f8a70f037431e9386a7fb05fc1d353fb8e1219829fcca83095e32a29fbcab9095e33a2672d3f71a362ad42578ce4a7ef4fdc25c84b119c14fde55884ad151d4fd632480df09414fce21a8280a77b055c9de53f1886a0a129f7c7cf0fb94f6e0438112a6db0f2c9b652eb841e4baa9e0d3c1156212cc55a53d582fe42ba9e0c4b5096e346a9dfc66f0d0949a610592690e76491c3ed83f08ebb166c396820309664d343ae93c4a76f07fc39680af26ad4e7e06381ff095e4d349cbd1eb01ed4dce0bf9372a6f31ce41069378a68b055c34881db0f920c9a8e0c7092381039e267852681cb05d41ed81ff01ce066407280e90f164bf63be816e81cf1e0c3bf877d0eb6039c0b7448f854e0e9a23ec47d25fa123c9a29397273d4e9638a856ca73f12dc9d28cc6a68b11f497e848f268a4e5e2c78cc6a6d319249df534588fa4bf424782d7187612dc396934502fe0f1c1499369074e05cc05386b30d9a32a436c8cc1088e21a4401847aa68b11f497e848f190a1adc9998cc6a3c30b0c0f78340891f1b4424783c302fe478438483a723ef1874317448f896e4d149cb85730b1e16542c183e1079a0ff488e8e3d0e1227f44ff84c319f634540c081c3038a15bc0218141016e123c8fb93c0a72f12dc9d2872d0da20f3488e84c3193a1adc36c8867109e195c31a8c5902e60a5c3175345896e4d142b9858f0b2a160c16b83cd193a4edc62c8cfb1a2a31dc9cb818105d645240e284c3054e05ca9a2c2d70e5a0f341fe83f70e1a0d0c9a28c9d276e316435b8c770db20bac5ab886510be054c3e387cd06464e7c1c653458e5a4f6a97ec47d19964bf48f087291a36083425a858f27b2170a97ed2fd0b1e346a97ecca10d6e346c397820d096a4bf223ed3451506332c5c68cc7015e1cb42cd81ff274e321425b925f26664ba4416882f10661bfc0e988070d7e1ffc3b8884f0cae194c07981a308fa0b7416b802f026e17a461d9295052612240b98ca8a68b4f549a28ab114764fb62cd93eb8e5a4f649eb53e9833a4f9e0e8816ea7cb04dc0fe819ca7af080c259934ca68b4f549a293d6a7c71ad436c53458e5a4f749a28baf096e497c99988330dfe4a844278b7927570b5c32b5345a7ba1cb40ff84b7015e4d149ab83c125420ff47c48c59054e1c249748171074d4d160ff93ab24be20c4417877d0d7e4d129f0c2d716f14f5e9eb93d4a7bf4ea40ce53d7a7ae4f762c7859b175d4f5e39693d727b7497c9ecd1bd105d4f5e3968baf193a07fc05793a6a7ab346c55a8bb30b3602bc0ff84b5269a20bc35f81a3026e2d6a9e9c15906714f4624393cf901a20ca9e6c17b02820702917c2eb245d476e16b91daa797058429453c98f9621c29e3c0c7018a31029e2c72f25f94f0664e93c118ed4f0e208840f0ad54f0617d82eb22054efe06f82c8a77b1a4419353bb802a0512408c78f10214ee60c281f8a76f0b7416b8c152732) (q (ReplayFast.packedGroup 6 0xc6c1f183e109f60f540de8df4860b0c146eb431b9bae0c6c182c3051bb90c6e27d86f11be90c266eb8d6f0612366c055831b07c60f941f383e1060a37740db83d5054637446e982af183e30841ae867f18490c261848dd69cb747bc1194e1f85f637ae006801b0181379e12982551c6d20561f183e70c3a2052698c6510c1100be698802f00523612698cd51006a34c26e4c2d705be2bba6ddc513029536ce1f183e70ed136ae33685e69b4702340478e210fea3ac26b9c03b1acf4dec1144d63805e105492780748ed30aac30e82a0815702ac3b48d559aaa17ac2f48de09aab3b0c2f68df88ed302ac3b48d728f171f1c3c54d4d8baa18ba0a3c1bb028d351e16f82d7186534fe30d924296231bb43404a93809e01da41bc62f0fef17743414769a7b60f8c1f08b110ed23ab46f08e63080a086c185830f060e3a6469f8db31d0a1bbc6a38d4d07aa354428581b7054a00b40278ebb1b0a2a4c7104769a7b61fdc6f38b111bae20dc6ed8d471a72013c017822108060f8c1f08d551b3604641868ddd0dde0f540c782a50552374c6e88d6f011a03a43a68769016135569ed8de71a8e34e4027802f1bf217c40f8871f0a5235543768df509f610543f4874f084214646f88d5f8cda3566092850b252d35569ed8de71a8e34e4027802f1bf217c46ac8d4d0fd2142c3a78df11a6b1464210483787c60f8418483051b36377437783d5037606dc6fa84751add1fde9ed83e507ce00ec41b830b061e0c1c69f8d550fee0a9415482290f361e5c3b587ef0ea6357c69a805f1a8e093c74a8e890bae51a4352926e9a6b356469a4d5f87c60f841ea818f1ab235ac6d18da501d202340584d599a9a13b420a4d4d87ca0f9c34385d7049e002400a814a8fef00ec7408d471a9a1fdc20a84ed09e21a1c3368ea09aab00ec37786ed1d023a9427d84150fee35346a3c27b28a934fe128945504a20f941f08dbb04d609c46a1483796224f6c41b8e7d1a7e094413894551a8d34fe01d82290f361e5c3f78753082a51a427686a50d0a1a2433686ed1ce613d473b4b1187c60f941f382fd05f6175c00a824e906f0f8c1f294571cd1205604b82a08fef00b499847f587c60f9c38cc62701460a8223fc82b05134d6c30440ab9ae64f6c0f883e30e220f9438f83e707c202ac766852908fe091c124945f0096004c00a85d50bae17bc35882a1060631ac70f8e5b1d12352c2838e8f1d8e199c20284ed08421fec3fb8757051236ac28494651d1d0a2610f83e307ce00ac08c8169000e2c441448af488ff35cc0558ecd0e3e4f6c0f8852909da0f8c1f28251102e34fc41b8d351ace17c4283850d0e32357c28c811b08fe1a9433d82fd1a8e34e433385eb0996182c3a9881488ff34d408d85191ac617c4a2c8d470cce132c40a87f5083a11fca3c8d590a922d146828b4b8a7e340a41bcdeb0156205c6aa825109da141c2868719169600ac027816900ee1d7c3a78813106e3bdc28c811b0842172c26548378be220dc210847f0a3251e47788edb28b6111c2998b4e9697013c128871f27b607c429483e507c237246e085f10a3210843a7884316961aac1bc8daa9aab013c12884ed07c60f94352867b0a0e0bf46aa8dc91b8236a42f88519023a199c21084cb1b6f1d5c3fb4d558056013c0b480770ec620749418e73061e37c269fcd7327b63b546aa8db71da219ec69f8de69da34f6c2868ed10e3205a41f283e128b61aac1bc8e88a8b72d442bb8b5696970f9c1f0860d189a32e416a8b4a9d9b37ac38883e50e3e0f84a2a843904f6394c7464ec79d1214647474b4b9696342c65c8d0502da1cf42bb88609cdb14dc29f8a9e95472a8c51485351561394e35891d69c8f16dc06681da9c5b1d84712c797045136ee1ba8e949b231e6c1144d8982d201da69fc3e307ca0c3c17e8e6881574f6c0f883e30e4607d41f2871f07ce1064004800b001a009c0238041008a091c12782510baa175c2f782a11b76117422f84a1097a151c2949297015635ac6c88d891a6205a428c84f3167102ae38f81f10a524a5c1f183e50606389420280ab1b9234d46cd8da31b5237042f5804f04362a4e046811d1ca608a2055c40507c60f9418180ab011a391c6a3830f1a7102ae20292971a7e38b4723851909e602ac5494e259daa36dc6f38e691d9a17ac08c866709e608a426688190f3536ee1f183e5060607c438f8ec71b76101c047945b1cda391c76a8e251bce39a42f5821f0c2a08a42948795252e20ec3338ecc9cdb101c1f183e5060607c438f8d391a7e359c6a3821b0c2a17ac2948229252e1e547368d5ea8b7101c1f183e5060607c438f8dc91b36368c6d485eb043618542948229252e1e546e08e6d8cce20ea723c04f07c60f941818e471ba2375c10f81190e9a05a43af80769c8f013c1f183e50606086c723874f0e9a108408d81190a2e4a5c7394e478f2a08a418785eb1cf937ae9ed83e30e4607d41f283e7094a128472384190012002c0068047008a093c2ea85d708ba0c0c76384671b7736ec6f5830f1cd93b1e6b58d7b061e35ba729c7590f35391e252945b1c8e51e438cc71903d6141c286856c9c8f1434729846527b63b1c77284a503e21c8c388871f0a5216fc2838edb0cc2391c28c86511a114f6e1f283e71d2717fc035824e9ca712941f28e5323c651542204e53894a) (ReplayFast.packedGroup 6 0x13de949830882cb13dc76281651b3211ac98a4b138b7216f4924416582ca2c4c77e85111b9633cc0de8eab062a37ea697c74f1026132c26485cb088e1072679cb131dfa16e437685aa962713dc7628469262913de0b285071df22c4c2898dcb02d235a421a8ed70a32143477e84391dde16fc8f684731b3105960b28ec5102e106402284f6999f16ec2a5c53f282513de6cc84f71d56138c77c8b130b7607940f68dcb037e0644279854a972f38140f281ed0b72205c76a44f7972e3bf40b28ec509ee205c6e544f782ca3b142718ef9162616ec27b81691ad210d476b84390a323bbc2df8cec972f16e44e7c6f10b4905962718ef909e2273c0b2803b1bf5273e2f68dfa8a972e5c29a8b9a82cb10540b285bb09c63be42dc8cf519da14642a589cf0dda3bf24e7c5492629152e2de85bb1dae4afc70e85b919ea138c77c872103ee507c77e85491dce504471982cb1cb2310a0b2c7e916261c3c2dd871d0b7214d429f8ceb19e21ac40b28cf30af2169477e416586862c4c29a85bb0a7e33c42dc8ceb139e16f466782091026138c77c84091a5e16bca4084cb26f6199c73f92d91b96059409b8b9729060eac37883d11dfa32ac2a585c117032e041f6548383ca07b476d81c2a5b316ec8e8812325b152062718ef90b76045c08d811d1b9639fc8e892d982960cb41b8803f1c3a2fd496c8d688eaf14fc66d47558eae1d525a5c5bb0b7214dc5a5547f80c24952a3ec50709c53b6e2dc8edaa8f71bb42dc85110b49142628484e4a8f316ec2dc85bd08b6116400d85dd09d5515e3688682a83f16e42d254118b7216f4051862708c14dfe37885a89d2f19bc1804b138b722c4c74b86d10b56063c2d284ed0a1a14442828ec51b963be401c811b027e1ddc3f6941f1bf535662dc8d59088e50426acc5bd1ab12cce2598b32a6f70324065874c9d2f16e42de8ea11dce3a5c5a98447166d3a5e3768b129ab32cc42998b34969f16e42de8ac9088e2b0a589c5b91dfa35649bd8efd0b723564568937f079a515c1e383ab1d2e0d0c5898583169d2c4e39885790fce2c4ca32c7dd0d6e212c36a54578b722c942bc8b22a6ff3bf42dc8d5915a21c5c38781e503da3aac0e282a7076a0eec1fe83a716194cde99b86d49cb30abc72c537b96a615dc5ac53318b724cc2766c5bb0b723b426acc6ef1dfa3b342dd81e503da16e4755937b26fe07140218e191bf63b9c1858e7f0cde048c6ac814b1df219fc2a49411969e14cc5a8537fa6f61c3c74b8efd1d9a07cc2dd81e50e3a16f40a4867f0a16144c77c8ec50a323b5c95f937f02460d041fe8378a6ff051402184751b314dee7558efd03ca07b42dc8dcb038606549b5cacb0aee2b22568cad126d62d3c2c98b52a6d715ec2c38b58a6632cec59e857b15893a5e74b93311bf60c4418983071d56372c73f93598cde048c6d753319d9a37ec74b81f30b761c742de8313060e372c73f814923a2142c19f92bf1df2146476b53159d423b9a15cc0cd057147b62dd85b91a0616f48f68cd68cb319642e152d984ae37ea544c5bb0b7a4b6454f84a715114b6625a85bb0b7a12ac66b524f8e7212e492f8659a5b2196251bcaa5077e28da766c5bd0b762cbc2dc8b451d423b328f6d2491d9b111c7734ebb841e1cf435a857907764ce4a284e2d805203a403cce2d00f13a266cc85e91d123b348f68ebb082a1fc43ce82291ae1484e37685110d1147b627684f109ca364a766cecd1b313a266b68d9909fe47b435280390bd210543f587531d9a3a228f6cd6d23da360c937866f1afa0c3c6b851ed9ada0c546b84ef78b7616e408b811b0232364c6be867709d53b6e37685a489cb16ec2dc84e489c719b42714ed5837e169a272c12509c93b4620892509d9b35c41358d789d8f362c95f8d749d7700ec6b84ea18b7216f4747c61b08b13a262f485bb0b7a51a46c592bf23da35d2742c46908ea363273ec59b096e02bc0ff872d077a0b7c98a937e973f2e7c2bc8b989cef1b340c583a69ce70ef41db8b0c9cd34d649b54e639eb23fe42358ff69cbf088c13f4ad195922b445654df58e8a1ac26f8ce6d1545377602c82329baf1f3c1c74dd1800a10826d7c3c7060136a636085689b37186c22e4d958baa092a6c0c62708bd35fe9ad82289af706042b8441f8be2013c20f481990321eaa6b5c32d0499359e2f8860a98c736dc2644c298d465042610c43100c2110a40ac299030e0e823d1c23305ca1ee43d143058bda00ec6bd830b060e36046bf83051b2a13ec40a8d66983f17b401d8228902b0f941f0825106e91e461298228860b0f8c1f081bb102908c60a6945904621e4418583048f2336a418a8e5e84630534a2c82a91af60c3c6b5422f843a08bc118879097031d6c3ed4a6d84024dfa184c11d0611205637883d48613199c2664305861e36ba178d4590616398a0a6d4591bae0c240a68d9b061a37720a6d4591bc235bc18283091bba376c6eb814d070620546e8414d9bc20bc40a68a6d0a1614446f88df5023a378405583e307ca0f841ba837904a21a9433f8df90be64a244218813099a160c2bb8c9e94db37741f183e707c230a463f83b9170202f4536831b85a6374a178c04309da13c427d8df11bea0494909414d80860f8c1f2866705de0bc46f8850b024a318c0a684fb037237d2184c2a91add0c166b78309060a)))) (q (q (ReplayFast.packedGroup 6 0x17c13d832d1ad6146417f85d50036118471e8e9f04d6152460045cf8cde143428381f30b9e385c13d83928b9f089c20d85190b9e0e4c21c840b0fdd0e4e39081f700be0e4a3f7c7210e3a180470d8e150bce119430d8e128b9f09ec21c808715123852277c1330b7607940f68e7b1cea14642778e6f162607046be8193174610e42df8e7089df16ec2dc85bd0a92335424084391ce10e4e196824705fa0e4c8fe44e589522fba228c4f308a213b4271c4e309fe3af2228c9cf09da138c27e84f31de907ce0f98450898f11ac70944518b7616f476a41f3891e07cc74582710626381c2728ecf081217ac10d80910b7616e42de8169061e380c18a866f09de4afc6ff82811c5a2b8456d8ae315be3b1c29984c70c16210c41d861108a2173a277c4ef03e63a2c01682710bd638447228d05065a38b42ea82fd1d8e507c1c083931d92389c4159259052113962dd85b90822494470184e5061e35b22e7d41f1c2513be2dd85bd243507ce2778e45091e13bc6f481f31d9610e4757803b0bd613fc20a87f10f3a20aa0f9c4ef03e63a747088de90b9e0c546b645cf86160c447018cf31c0d07ce2778e450ca21c3c25287210cc238440f985d50b7237a413585cf172e35b476384e51dce507c7678ed31d921524606823d04f6474470383071c05173e2778e111bd2017c0f985d70e4a07dc18783131c06381c196827b05fa17361c982c689df16f42dd92bf1b9e16f42dd92bf086a383c2778d6d09fe17a401c84150fd61d4c21b8e15012234c46ff44ef8266123a0f9d47f1bd207cc70185cf1c0e51fc3f741f3a8fe13bc6f440918bde17cc2f880911d1651fc70885cd172e35b47638dc3108e380c0f9830b1c0e3a7413d81b71b3a0524289843a908f17bc2f985f101223a2ca3f8dc30b9e381c3f7c3111d3a19bc42345cfa8fe504a2e6c5f30be2024474585ef1c22370c18783131c064dfc7034091812209c46e140918be617c40488e031b8613be187848e83e70c1c6e1409189de01bc2f885f30bde1c3c2dd871d0b7216f40488e070d6205b43558b410cde07cc95f843f0a1a516c73f41f383e61c74708833f24aa005417f40918fde19bc04883151b8502462f985f11d9a3b3c3f7811b02d200ac2e685cf0bde16ec2de8d05257e495476b80911c16012c00a875f1d8e1d34180808d072637f2682c72103ee384474e832d05fe0bf400a839323fa093a048c5f30be23b34767811b02d200ac2e685cf0bde16ec2de92bf24aa3b5c705804b002a1d7c3a68301072637f40488b131c651fbe2f885f30b8a2e5c6b68ec71b86048c021802d1b2213bc2e687ef10ba36ec6824e038b7616f470154139c224dfe13d805f1ad5486e74e92bf1c1547e633f85aa9db706e42d344ef8be217cc27684e309de3b3c2788d0489df13b42f885f309c63b3c27984ef172e39fc7028ec69c0739ac95f8e029d9f16ec2de8e17257e3b3a76bd255009601da745c5bb0b7a355c95f8d3c9c0f16ec2de8e8b257e381a763c5bb0b7a3b1a744c4c10881374612c82711a79370e2dd85bd1dad36d610f82af0229123e6b68b970b72123c6b88e19102e51ec6f68de508d237da6ccc1f70591211e387871d1b31123e6b68165091e211a6ccc6b124dd211e40b947b1d8200ec2728ef50bd613c420a87f10f3a20ac72a448f82ca17ac6b68b970b7236d46de8e19091e211c75a803b09ea10543f8879d0b7238644158e48891f0aa4272871703da3a8c1858e75091e36626d0c26b04e23512423cb971b6a36f46e1854902ca17ac6b685bd108e01bc0828437098619347448dd104a209ac6d04dd189de05942348d051d5e182428c88431a5f34bc3a78dd09d1317ac74484691a0a383c75794130c11211e0b285bb0b7216f421f92bf05023a246008469181614cc29a88469d1309ac12c8dfe908f17ac6828e411aa6383c135802d009a211a6e1cb971b6a36f46b685bb0b7a10ec221840d184201842ed8dc3055211a474d830b1ccd370e021871703da048c6cc8025012e486c1d34dbf8ece1fea272c50b09c936f67448d869b6b205c6b64da19a8a367608292b09adb2e5c0b28d6d1b4236726d3c32d05f936862f58da11b6a00ec6de87f10f3a20ac6d34dbd8b7238646de841508d213b476d8dc69b4316e470c8dbd0bd636842dd91bf1c0a141c6e38dc30a924dfc6df8439086634dc6dc8271009e14642108b450e9e2d2c8fc4d318bd609ac698541f8b7216f404c8460a8271464421874f244d4dfe6e384651b794dee28284e290df01344375315862e1efc3e84dcb851208a25cbcea11b9651ec5cb52d982460512949c0331055387670e87eaa43310d46f451ed807e4a7c0a54efd8be6013413282329df317ac90c4eef8bd608a2773c1bb0b7214449bf4ed78be617c476acdcf257e37a25cbcdcb1b7a3b544e7c5b90a1a273c5cb4ed588d636d2762c6f10d0d36862dd85bd0be617c46d092bf1b7138ce2dd85bd0be617c470992bf1d91204640884869a0b16ec2de85f30be2383c95f8eae8a9f101c719811d0ea915362a7854d2495336e2dd85b90b7a34142238cda9d57011c20c4e7f8b7616f42f985f11cb3386c95f8ed29b97396440b8dcb1bf611b46e5cdcb1dc539666e3846d1b7938ce2a483089c3b1d4c3024dfb88d63b026e5c4751d6936663378d6982460c02679c32d23a1) (ReplayFast.packedGroup 6 0x215c97780f29a87003c00892b29a7b506c13382751e4534c62f285e302be009421585289a5f08448e54d298d464f2a693c59326653496109943099ab167c66a4d058d1e0c9a679c2931ced33ae04b809323f9336e2e193cf091133562678cd3830215b2600c1e703be07025d0c06503f12e7e11d833e972309cc13c94209697084406881f8962717cc1194a899bce02aa182c3051b09279e055825704a6350a46dc1ed03d619c418048d98b7a03540fc4861844610342ff86bc9077236446d85e6903b0804105820714211fbe4f3853513f91fb6107820716ad1aae2d885b51a151aa6102820915611a9e62c80c51561196e8e98b5723a614c4685460585d60c5a2e6c3cf24c5154632085e68a8b1c548fa454385ae031425c939724bd150639e886089c7031c2588633091113262dc93b8898f084c1fd44838c66493a240c17103d2196a230c4f309c511460bb841c8893080c0ce441d8406067a0b3c20126a5015e3a7883b0892107a002c00528fa059c02b89cf1de9015e0b381f300ae001404885190b7607940f685bd139e205c6b681c1083a11445c884a71dda10e46b28169158d11466cb803103ee079405784511aca10e47768111151111460278169084236fc039441d8b7616e42de8cd71a06111c1c9cea11dc5059e0f98057000a16ec0f281ed0b7215cc0b38519102e07041c985910b0a340a1c9c5bb0b722e842bb8ba282cf15cc02b800528fa07940f68d93172e04cc0e081930b72059c2e68d6082cf10e42398ee880af0014a3e81f31626381440b805702ce3b741c9843908ca3ba21c9c00503e651f470288171ada059c6b0802b02d2015c1c98b131dba35643528df30fde17ac94a43939ada16ec2dc841d0726358220ec439083a3ba20b3d47d1c0a205c02b8d6d008a106458985bb03ca07b42dc851902ce10e420e8ed90a92340c2c8858f1742341c37781c2883b1c8438785bb0b7a16fc66b84a90cc234220b3c5bb0b72059c6ad839382d22d142bb8b4682cf16ec2dc85491a062d142c78b4b1a0e19fc66d40579ada2c4c2dd85b90b7a3bd4771851900ae10e46b28169168a111c59740578e421c3c2dd85bd1dda120466b84b30cc23362029c51928cd001624781f3083610ec2528167072611440f985e9007210543f6881d0fe21de43f488130e9e02442d785410ae64dec30284210a8a150c002805700a61aa409f82030b8620b420e87ef099205dc3ad8d2504d6349a20ec573072611440f985e9007210543f6881d02ce151435485430fe21de404887e90e9e1084002813f0406170c41688070d561a9c352805300ae10749bd8b9f0fd61d4c26385bb0b5e16e43048633090e11847488d29168a154424144618b7616e413d84611802173c93f86f1181118162a0937b02ce2e7c1c9845103e617a401c84150fd61d4c26380910a321fbc94486ab0a663a4413d8ae28a83059c1c9845103e617a401c84150fd61d4c09985bb0c0a334c28a8b39167a1464299854099a716ec2dc8ccf8cda13aa302c167072611440f985e9007210543f88779026616ec08b813f031e1814766851516724cc428c8ef48c0b181473d830f1bed18162e7818f0b721bbc5684167898e2e7c1c9845103e617a401c84150fd61d4c20d85bb0b72059c9bd866d09d600340b586050876333c08294791cd1181602f85e90122022412892890c1214fc29b8604999f2e7c082839308a2059c9bd85e9007210543f8879d1b7a4a4ca3c8e851bed059e1c9845103e617a401c84150fd61d4c0b385370a3215063f7946882cf333c0b584c7173e017c1c9845103e617a401c84150fd61d4c3f6881d0fe21e743f4874f083602442dd85b90b7a10740b38d030a8210ec3028d090c1213041288089088e002c01e845b1b1a37b49498e488c0b1c3c2dd81e50c06300c13d80871c72490473682df1969059e2f48039082a1fac3a981670fd21d3c048841d0842014c002853f0c0a18cc25687390b8620b440384870c9a204c20d843b19a6041422384c908d6364a669c5bd0985333e1c9845103e617a401c84150fd61d4c3f6881d026616ec2dc85730a2a333ca348cd30a8215dc6754cd383e614643f74b9fa88e07ca1c9c1f3083610fc24783931bc92d3e3378682908f2e7c5cd47ef9be609ac72845cf8b9e376418a8e608b9f0c3c1868dde89df334c67c84af1531120e09f92830d5205dc10181db0eb6210441684830b85131e7508e1309de383c263937b0fdd131e70b81f30a32131c27684ef1c1e17a47508e13012234bc3f484150072123a263c4ef1c1e3a8470984c71aea173c3f7c4691c35131e2778e0f1d42131a2e7c4ef1c1e17a40f9841b087e10ec04885b90b7a041426185a70c9a063c0dc8d6d08a200e420a87f10fd61de43a98605199e4dec09f811b1c2d13be2e78d7509de381470d44ef8b9e35d48df8ea11c2613bc2898d3d03e616ec2dc8d6d02d2141c70b85190a922d122e7cea11c2607940f680a7172e04cc4e78e1b038213bc0c98d3d02d22d3a2e6c16926d513be21c84651c29118638781e500be09ec1968d6b06ee175c17e83fd065a1c940fb85cc87270c3c189831508c2383c74d8e871cce09ec337839288c30c3c18983150e1e1c742308e831cba1ac4337926e88c3010420c81f3061e0c542dd85b90b7a141c28684ef0cde173c7058ea91d46)) (q (ReplayFast.packedGroup 6 0x3162a6fd52929bd54de68482d5196954d639187212a67025404981f8aa6312d42538a44aa5f002400580e0aa5b0bac9de552b8bfa093aa94c5f905055256a4a87daaa4f14cc59c55258a6620ea9c5c1dd2715548e11582bcaa4314543368682a65b1044996551f935e129c4d0551da0361194810551b83d20ea2a86c53f2a19546609b94f0aa2f089411389a9261a2602a72c1df29c9545620d852aaa2705441a054f18d6a161c0bb94f0a793054c9e455118a7e2f12618c4ad1861543e9968526aa1b14f4656550b8a6e300aa84d2651179541e2998b48aa0b490c2b854d18b3e5342a81c34304f9258e468835712c5540629f88d0a9ff14fc44151e1844a088c11391e0a9fb308421d54fb8dde1a1aa7cc20107720fb2a7bc1530c0a0baca4587baa9eb175c2ee864aa9ab16dc70386bb29a953ce2b89209075153c60ce9309a6124a3aa77c46d260553b68df8442a9d7166c95b54e9867a0cec0ae824aa9cf07bc08954e583de0442a6dd4db068103961d980e4a9c7134429354e183ba0ff2a6fc24f050553762918507087d49ae0ba83b324d5536e0f383a8a9b3088c113833aa9af513c35b83b710be1b5aa6ac82110d94f7e6e783b702ea4f7a910c02d2442377a2a8c6450aa1534e3ef87bf062d533e0b094cf1851534626a8cd2a99f19dc1a054cda57e1102a65c411081a148aa64cd0505d20e92a63c161068248449ccc227082219dc2f3484586da4e6411b8844a98b10c40348340a98710c421f54c1844a088c75454bf8cda1a12a5ec6f10d1152ee2688522a973179c69ec4d1242109ce69e8273283548ce107873d0b1e48cc1ac9450a96f03840fc54b58b1e0eec9198856a7d3083c1dc93e8a05b111c81644e98a5213a429154b38a7e3072a58ce0726de383aa57c57103ce14aa7f0c22d1fc152b635a817729571b5c984819ca953129c66d54a78f8e0c9aa52c26b04a63caaa51cf2104d63d52a50c72b293f50141dd91bca1c3527c856825321c14b3698092cca93f09ac12f904aa93b09dc12e826920a1526e05783bd1ab152662538a76a92f1cf4103858f2466501297dc5a125f529ae53884a714d528ce51c84a714655256347944ea92712ac6205491896a12ac61e548f98460bac6154781826e1e02a45c7c3291552362e18831105a1f1ca45c7cd06460abc1c65489840a04dc0578780a90f05841a0444983a211223c0c3bf0f01521629f8a12a9071cd49ecc59310ba0efc9ec53c9a7923412a40c06f05014ad695a85c2a8f708dc13f5479a5de304aa37c209040a292aa23c73518312e765d7853b1739301e29a8c069bbb018424e47f98ff23772818c447206150ee2348fb289d3056c2745431883634a2a15cc130a7e2b92a10c1e706811d860a98d048ea31d843a8541f8a7e2b62a09c56f0ad2061494b53e98b224fa29fdc73d27d348cc3f34cef8a6a33ba9e7d20302c501e60168078a79704ac0fc51bda37a1f729dcc02d1bbe013c910528382c20cfa72dce5b0f2947ae8f580f29bbb17d46ee4e2582564a0a3dbc7b71c494ede10083bd10ad4eb60bb93ad27c54e8e09b816ea72f4e5c0d0c1a10396068a9cbc72d0f0e21a436e53878efa054c0b7537f83fe164c42e8781106220bc074877d0d7e4fa23c0c59310ba1e040d153798e5e385a9b9d2bf249a0b0a9b5cd1b16b6343e29a8d0ea3b3060c8ec536584ea096c8285363a6c60d8c1a58a16a6c729941a48a28a6a729349a8ca45269b12b4525534797e2129c6095345a68a3d1412f8f28a68b09dc12e90d2a66747741a0533195ca2fec29d8c12a65b134c0124cffa5122d6c67f853b1a354c6e66284a7194d4c5e5948cc7196314ec658530d83160ea2977c53f18314b4e035824aa5933c5412f8f229dab1ef43e240d781ae3b523cfc5f31dfa1e7c30452a5951a129c5575295998a2c9c29a8cb6a5134a245aa8539167d4a2629f853d19f111f623e8d20a5070e5418052698f7e1e0a92ccafb0a7e315a928c53f144d493e50a853f14b548f6386871b0d61486e3478153249547c602f805d0681479e1bd833303f108ce8f882328ff31e943fc9226a3970d041ba4d278d6e349a82cd059055e412a77cc74f08413b5e0dd81489dab025c1614ecf83de042a763c21524813abe32484c29d53034c1614e9f9066213c3294e9d8582192a748c1dd03d2042a6dac2af1b6a47c477e4e8b842206fa743d22d0a4d3a16108810a9d070b5c3044a538446294a24fd24d093d36461d58d908a9f08842a74e7fa8964e8a738d28526c539be2da93449cc31c549fd4e5d85ae4d5a43cc5e310f134c634d8d30860b5164182412d8af204b2723c4b126f138f6101942a9c7312dc9db4e338e764c32716c20b262d385e1da92d290e7515443948db8256236a32dc52f0cb5150e106854288a315ec2284e158bd24b22709c3df1c8d384616f92689c1f03349b24e0b878e4d1a703c1792659380e10593509bff083498d486387be218a6fec50528dd379e3a49240973f05745cf446189da11826efc02d1df119d634d86749b9f0edca1d4dc387924dca42ec2032699100e201885c822b087c08a47e78e7a1f9a6dfc50b254936ee06a923c9b3b12ec9c34d938b72479a6c8d375017a35aa6bac1dd03d204426b5cd6b1aea266c1d7891a9aeb0ec41de88fa9ad726044dc83b711fd356625580c70416) (q (ReplayFast.packedGroup 6 0x1c8401291c50bce05ec09884d909be46fc9405505868611f439a80810a7e286c9f48a10a61314fc5104ce588fa029c040870d0e3654146928ce507f249041d583c1079e077c9a0833d23ba4c24ad14ce5ab4a12d4a8295a506da56a423e8735010214ccad68afb018a1c346928acd041a029c706952b0b223392ad6c2d72b572bd43868d25157a1c6c2c8948324be2bfc41683cf100e0ff40ef85292462106c2718af0ab5314fc23e55a588fa020429f8a2709665414040847d0a7e2854ad29582aa1f50640af842b2a1d56963868d251422080c39a86310e3616442e1882d100e520c51583cf07fa077c294923108364ca450e550588fa020462554b58b2251229e0c6170bcd4d06142827f00be54aa743c4b3150133065418ab92802083c39e94b499632a0c55c9575041e1cf4a2887e3106a50042e1447d814e020423e8a292b122bf494d863d096a2cd42288aa38c5a2d7a228c70d1a4a2b3c38a872f077e385c42e8b19105a20bc1e088070d7e0fe41fe930308a20db40ee844526822d4223ec0810e2a1c34551847d1a4a2c2425a86390c7a490c5cf862d2b4d2e7e104872f292e163c61d8ca90b8620b44038e0f198206042b7859f196111f65518209014e1c349e0847d096a18b45cf834307f249041e081df050a09fc02f95052a552e7e551847d096a4f0410480a70e1a1c6c743836d173e0fe492083c103be5416aa891dd242254a2743c63d278e082405380811c1a54ac6518bb70e5e4f74672d48123d5328e10485b10e2a1c3438d81370f0231f40a980e5194654a41e083fd03ba077c74383a488fb4f0455180a707d2020438d847d0e1a0f3c1fe81df0e3614d462692ab2462185c3254c4da6d60b5c626447d841256946908bb3077e1e0423e8ce503be48c49b553c19546029c0408b090c7a18b49e054938e7a4fa29e0cb8d0412569ca498780971b2e341698b78954702043868aa31a4a2c24541863d2802525c3168ab89547029c0408aa30c7a28ec45988b5041250043c0853b15722a6c33e92b29547020455a873914762a8c09b80a70e1a1c6c29d8a9b2a0a0f3c1fe81df27821644ac1819b01ce05dc55555059476082455c93c10f012a8e09b80a701021c54584959d150618e431e873d2a7605c40bb853b15562a6c55184cf2a09524e9fc82d3292547ae8f585c2ab4f31841698ccca61314fc71ec73515da2b3458b8b5d02ea164c35b93091c792bb616b84b9157a2bb470b8afeab4b0b5c25c8b790f023182612c2d71849568e9089582ab4337ac90f559f884634a2aced59d15060d8c50d559d86b60d74514559b855e1fe2accc72f19b545461879150ab2f0eec1dc8a3cab2b0b4c10594cd157a0ef457f5593915622b4959559191a20b4c462558b915e0b5444b4d1b98b20b5c68d55839be22a8cac385331441470e5848cb7189714fc6e44aa198962a8452c4cb7a386560a625cc4b05ae0b4c65b51c3a3860b7cac54c4b986a0b7c6255583ab062aba550ca7b05aa2a82ac7cb252b1b0b4c57c558198b20b4c663529b96520b4c57e51c3998a0b4c62b4b099612470c66582d318b9470e8e1929a9613560455a4aeb96120b5c575558996b62bf416b8a289b9356246e48a1b05aa2852ac5c2d7186d56265938a2705a62beaac3caf916aa0b5c5125585ab0a0b4c5bd5585877228e2ac1ca5b05aa29faac0d1c3150555feabe8c590a6a3132abec53f0a6e3122abdc00f003a0302ab0c71b2a9a0cf4ab092b2aaf3088c38d8043028a006c0118015256621e4a954e0d80123832abbcd1b1a42164c5d9557595622ae42c98a3aaae72a9c68982d718a155c6a728340a95f1c5438d94aeaadf258c1a888c8aa872b2c5838b3116b22c5434785b70e56550aa8cc2eb27bd31ce5be8c792a3231caab6c72b199155ae4db834f12f53f0e23484751f851e8e02c87a2aad30a1c15554f7826e1adca7b4081810e02028aed03b21660c3c8ae551983fa5462ab3c299014947660c391d8aacb09ec1bc91e90681558e39d83ecaaa70cf413d8340aaa31c6c19e952b04fd281650289b505aa2552a76d21106f1533639b83ec810353b432e810f0102539c05a8281299a088c38d94cb0a4e4acc26f8d30a99b0a0431e94ccaa7b2e2464183b71991541e9ee8d1ea9db185ca9e864b2a0e043c30b8441081a0a04111862f0aa219f4a7655078c2e12f4a9e864aa6d74daca9b950716a9550e2cd94d6aa6f14fc29b8d08aa5314d45d287811a21343eaa18d0f2a6e541caa84d0faa8654a46879552aa87550ca9b95510a662c8416a8af4aa6f14fc29b9536aa8754a4aa985352a8555860118300aabf17dc21844d789ae15c2aaec66f05fd556e06a849c89af15bc26b85acaab300b49115557841e080c1048ac09d9f084405e810a82bb077c767406d81a205740365553aaa62d6aaaad52b0501554e59482d515f955465aa8b2505aa2be2aa7ccc917122c94a8c8cbcaa9b2e7c43c5419a9965062aa5c68d29a92e1e1d683b907762e1aa73c1df29cd55261d68c9f077e2e0aaa3c13727bd551659281fd1711550e62682d5197154dea9b8c48a5034a042fb843eaa830ee4a7c953fa6fa068aa9ec5f905014c6e98d84b30952329264cc17702ea3262a9dc201077253e49be819896f70ee41dd8b7aaa571c8c38a87210e1a54aaa9cc61f08b954a668d8cc705aa) (ReplayFast.packedGroup 6 0x56248e28d1b0a6a4a047368c4ca503346c29a92311899471630b8b8f8e36560c5c78e6da556192a5c7d2312b0529861d983b5171d28be1dc83ad145d0cde57f82d316550b9e1dd83b51909025e38680971a4a0b9c0408337164a56345124337866e18b404082e70e1a025c6928fe714c202dc05f8fed23d2068c19b86390c7a490c31d87150c621c6c73682a9054e4ff49599561238a4a0413d806100b6533ca829308a38b025c05f80b701020b9c3868d251fce3fb419b91e905521c5415393fd2ac218f431d8639050208ec19680e1238939b6173870d012e349404081a314c20cdc29e8a972b2634f47364fed9fda22aa984c7b5205a329461b8cc9197a32d464183df0b06552a816c2d32af93fb64d682d312993f9e456894f05a626ba530c0970e1a34949a047b58e6e55b23c2c0c7018a30f20d1d5811561025e530870d012e0db43da409783460b9c5ab870d14c20cdc31e80810e2a18c4706862d2a56550c1e083fd03ba0e9c04b82810d4f00f406041a3866e18e431e92430102383453082e7014e1c5431686a7034628e45ba8b93040a0314255878500de00f407980c10eda02544038e0f174e4c7c29b8ba299ef0db4aaa41a394c21a9c04083370e1a37ac70682e7205a068c1b683f924820f040ef8e972aa1068e386803d0182025404b801f0c7a18e4921862d026e1c5405381a303fa37ac90f8e0d2af618ec38d952b0cba0aa41fe83a72566077c29b9309263e16ac7f394e319ed3f9e81a8fe71fda0abca48530988624f04984502d94c20a141b6808120594f0638a871b0ae615bc9e094bb19ed4f0668185871a194c266388c912a323432944c1df07f91e169849554834707f455981370e560efc2cd94f10a6e068c5538a9f0f0e4c7c434818b0dae1aa635b8a708d4f020419b862d05ce2ebc354813701020cdc31e82e728022ebc3538ab1014e347ca8383bf03461e143b880f300de4a24984c36d05094a2604082e70d4e029c19b863d28022ac4a838baf1a3e0efc0d187850ee203cc037902d9c1a5552530c3370c5a2982672c1372a8129861738a61164a29841738b8914c20b9c672859b1991339617383370c7a3394ac08a61040a18e492180a70e2a33241df81372a9e068c29b8787196a21a498f928f03161adc6414a6185ce339404080a704160b4cac28af916ea298462d4cf78b3616142cb8cf699cb020419b959d0c7a0b9c0538e0d19ca29fc5128a39042e1cdc09b93412a7605c481681611cd949161428333050140b639187212a6a52da672c08105ce2ac2535c37929bd2986a0281370b3654fa19bc2e701021c3419b8d25196d0cde535902d0e1a339404082e7066e1c6cabd958714c20f3c1fe81df0a6e4f04684923119bf12ac66f502d81020b9c9848ce501020b9c9f4833694d70204386902d1a4a29aa816c2e701021c3419b8a6119ca0f3c1fe81df27d2561c38d957b1bd6487c9e08bad2a6e4a2409b80e724624aacab984c319be491481653c18a7a1c6c16b957d129e4f0462153e98e1a0f3c1fe81df2b0e1c6c45588ad0a7a2a5cac193c18a4e14a426885f727814d061bc9340a72f4aac918864a9a8f351c9f48cae94c3298404082e72b0d29861738081066e4e5c05382050e2a1c6c5308bad25123474a9b8137077e53c468980e72816079c2fb8423248a4c7a530c2d716ea298462d53e985a631129cbc08105ce4c229bbc1372a314c260539587155e28e45598a61826e166c5304a33946629e2672c08114d70b9c65b4a61877e4e5a519ca9905aa295a23ec6170c5d0cde68d8ab085cf0b9c25a870d066e1ed4672862d066e0db4173820d0e1a3494672863d0c7611f439a80a7010214fc7069409049e170c140883300de1dc453542e78e1a0cdc6928ce50c7a11f439a85b101021c5431882e705520a9c31683f907fa0db40ee8a61074e1a3c9848a330b26535c29f8a18a613129c54842e78e1a0cdc17387b585520fe2173c33706da0d0c1f48ce50c9a094417387b50e9e1c34692863d08fa1cd404086310e3614fc50e8a151422285c06682030d1e14cc98485910b86336c418841b244e1f1c294815106510cde6728337096a11f49bb80bf016e18f4ab2537788fa14cc29f8081042e339431e8337096a4fa41068735014e0a149a0806f007a030453595350ee205844199377158d4fa619b8ce50c7a11f49f480bf016e559629f85330c5a0834318871b2af20b4c06288cf16562c74590858f2ac955e610686310e36230c57f8af115ea163c0639565a832106cacc55058e461c5439081810ade06cc0fc53e988fa14cc29f8343066e0834672863d0e6a18c41bc93e915822bbc58e8b210b220314a188cdaa7d30b4c9f48abc94d70834079853f018e0314578433799ca11f4040871b2a0a397cab282a9054e18b4142827f268200f419b80b72a9a53fc95943378c7a526438a8217018254d404a8337074e29acace9579227b403489e830f20f95596a828ce50c7a11f439a80810e2a18c429f85330a72286c50e8a151442287c10780cd2aca106c66d85910aee284466a8a22aacb34a49a0550599ca541431e847d010214fc2538a1c94c3129c5304a6b894e29ac1d88a90aa1f46fc21e550588fa020438d9505017e02dc29f85330a72220c4408a212a1e287a940c3792aca009417b85e6a38b088c05b80bf0e46))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc29e8c25191632440738c9694d718c438d82e9245a0c5c3e087bb101e1f0c2448761083614ac638481d840a1c3438a8137077e14dca788cd719ba29ac636836d07f2490490a83c103ba0ba48ee881d191129ae1028137077e53c466e853719ae1c3438d853d184a334464480e707824a223bdc2050c7a2ebc6708a6b09561dea535c1370e2a1c3438d834306920fe49208c77078207740ef8c9d067a0ba48ee93df0ae6161c2b68d148ef718f467085b70e1a0efc09b82050e361dec1b683f924820f040ef8c9d067a05d435b80e505d247741c7815527be1f546858587101e2bb468a477b8c7a33842db8137040a1c543868c7702a6039464e83c107fa07740ef83a505d248b4535877b02de03a432e8faa94d718c438d87c3100e4ef424495151a15298e31e8d1f1762338c1b185b714c604dc1b187150e1a1c6c63c815301ca327c1e083fd03ba077c1d2922d0a6e149c6864a6399c616dc5d8870d026e1c6c1b683f924820f040ef8c9f067a03948ee81552422343250cc45110161c1431e80810e2a2ac45598a3906c604dc1df81fd29e214dc5538a9f1432298c53983c1031639dc904931e943307f409b870d0e2a0db41fc9241242a0f040ee82e923ba2bac40ed3df0ae615b2228c80b0e0a207450c8a6b08a212d4397820d0c7a520c5618abd018e18f456186310e3614cc29c8ac7158a50242e18cdb105a106c403940b1c1e2b22228c7050c7a020425a8acf15fa2cd4954845094d72864106870516be2bfc25a80c50e6a18f459b86310e3614cc29c8b4d1686502466d85c3083620b4a0588071c1e2d4a50cc7050c7a02045088a15145228ac50e8735019a129c38687150c62217470b927f105a286451188070782062c24383f9074a11141b6934e903b14fc40e880b0e0a18f49e38a6b096a29c45bc863d172a1cbc10486310e3614d45ce8ba527ba170c66d882d0836201ca058e0f175129c609b83bf0b261cbc104870d0e36385c42e937f105e0d0c35f83f9248214d429d819d0782077c6498c8d01ce3262535c63d278e1c3404b80810e364fdc535834306920fe49208c7d0782077c19e91dd0a6a48446884a6b976e29ac29a853b0b82344468080af19460db49ca85ab1f4929ae5db863d19d2082431880af0b22328c66d94312a51207629f881c94774774614481d8e0a020451d8a5f157255d431e8a8f019a1cbc10486310e3614ec54d8df12802217466d882d0836201ca058e0f1555202e382863d01021c5440e8a712b1e1c5404087050c7a20745388acd2b021ed458b8ca509560204382863d0e2a207453895810f6a2b3458b820506c62e2409b8537196a0efcaa78ca50f0a1c6ca86940b099e4e54073806915da0544535880b00de4bf258bc363040a1e141699585205a50145ba8c3d0fbe1f8c29e81370efa203c62194f118a2133c57680ef01e24f9ca9d4aed8c621224243841b088a52ba538c71501021c1431e881d0c6229c439a8aed066e2c5c58e8ac1018e12bc70b885d24fe2c344168b23100e062c243844516b908d602c823496bb14cc98f8b20962f0d741699595157a2bc43f184af106a2172576c63101021c1431e8715103a14fc538d55725362e34ad393c7026e0efc397859314e232a49fc8cdb26fe106c8eb85351a5232e2538c5930e5e0efc09b835b19ca03bc9bf481dab3a2bb453f8ab1144a2acc51c881d2b2e533429b81370a7a1f7c3f18a9f29e22a5c3df8787154e0c5c26782e929d629c40c594f295db5674aab8aed143628445158a1d28a21f8c41a84a710b92c2629f8a8295db14fc6584acd999229961698c5a8e0b020438687051a4a2c2465b870d1a4a312a382c0810e2a1c3438d8705189a0db41fc924107560f041e781fb03ba077c19e82e923ba568c53295892b0e1cd471e8aed01de2b3458b8e1716b929965328b851bae0b5c29f8bac970b4f845d94a6594ca2e1409b853f193634749ef94f10ae615b4ab94b8585ae0d8c09b853f18b630ac98a8dce94cb346c09b8b85194229946904b8585ae1ce425c8c2d1c2e3182575c53f14e1285e2cc92f68e0b02043188b8f075631341e083cf142e1c145c28aeb07ba1a3c1a58bb5159a2c5c5ae82eb0d6e1cac8e24bb58e662bb4ac34b85970a2ed429f8c74976b0b5c29f8c22970b18c41ee83570d1e31ec7368bb5170a1cac17586b70ec21f143e387cf107e07541c74e6d984a14fc64d4c25826e054c1ab8c2498f70b5c63d8dd78a7e2dd263dc2d70a7e04dc1ab8c2b291e181476a8760984b0bac0ba80e50ec21c046eb87c48e0b56243828c2518f51c16102870505ae2ecc6508d21026e0bac532d57727bd1c160a98349185a2de463082eb026e373c07287d10e0a529a50bc63126c629947368a27142e284450c8a2b0e660f7434782eb0d6e47166e787d10f9e1f1c43681d91a0939b65328e6d0a7e298a736ca6526c614fc539cab314e228e4a7b8a5a94cb56245328a3b14e62ae40fe813705d655d49ef4c4d8102470a5c7c0810e1a4d041fe81df189a2e3c73695870c2e1c6c8e282d7272e4daa8e2c6170e364e5cabe4e6d971e4d0438683fd03be313425a87350e1a0ff40fd809705560a1c318853f1cda2bec56680c5015e16448f585c300de20b414092472a4539b616b85332b552e3e9a0870d07fa077c30b8081171d313630b80810e36) (ReplayFast.packedGroup 6 0x2af629f95248a97152c55e4c6f88de11948914c658c3e1162616d0e11859318660a8c030a6e2b8a5becb7d19f12d6602f8b5898af1c5438d852b03ce15b2628c4691f7931362c2859119e9312e7bc84631eed2e365c68f70988b3e4c12c8f80988330ac8904c3f88e611d489244e5a68e12cc2724c3d859a0b6c6224c2da0d244e412c90c09857418412c90ba984b0b3461f4c238982043a1b3c36716ad301e069810a849317e41244b7d96fa2cfc5a4c52d16912df629d8cee927324e416682db18ad2b2e5658cc68caf1ce496d8656962f2df458b492992522f9a5e9cae515b20b545694bb7979a2ee416a8bd2976b2ed4573853315bd2ed629f8c06976721545684baf8a6a30125d6c53118052ea639c8e9f0b852e9632d8add17fa14fc5fc4b9f8bf23a725cecf2f2232099485c4b95870641ea5c7c5f70922192a564d2f110ab21545644b8da11211ac8454b85a586366a5c1c57516d12df6a4e94a525912de629a8cd896bb23944f1853513f12d4e16882db128524b645f892d0a6a24ca130c26116a63c8c78a82631e312d4e5a9826f04aa3caa5a9cb531e8909865ae827904c209b48284b5d96ba410c132908696bb09c412b90d296b317e41254b5384b23ca258bcb4d1e6e2c5c78b4b4d969a498481f4b4d84e2095c8624b239e6e09bc78b4b1d9ff23ff42348ff6962f09c412c8f2492a70b445774939998a0b4461b492998260b545e24921924224a44d982d1128924a616d82cd12a5248649c892105aa24a2536c3af14d92c565f38b6b075e2f62584c641246e556a57bc9991322257c1a8854095e30ebc4c84a9b95362bc2536c17514d92b1e98b950d158d2bc6aab954492c7083c10388e08faf258c3eb4aed922615ec4f84aeb92e6270c488899113de1a3c2c294d495a31cec1f84acb996a14dc5924ac7958e2c924b1d56f06d2258a564c73b0cad2b1e29c8b1e958733c429a8b408a5f152c2978abdaa4e2cf255ccab908de11948c44ab9a32e118c8c74aab881a102c21f4a9baaae081c1008aca94e70a4c0bf83c7074d298e35b81752955288e05382aa9433034c9b84a15882200442058023028a1452436c85d23ca4d0a26bc18509ad1e8e2fa87a28faf55ac47547cb87762864a7c47bb88d645e23bdc7db0f9a0cdca45470587b61a3c1a582eb10e21f2c3eb84519a0a0cde0e8838e83471f5407787870839025e1068a6281031c342288d250e0a18f431d86390e2a18b450a8081066e4a6c43695910e56025c4678aef164a179c10684b50b1e170c41688071c1e4c0c59184451af6135426d91d3163d025e3868d2510da031c94d872b2b221c5431882d30416230c57c94910bce163c2e1882d100e121c222844715ee35ec26a84db23a62bca040ca150e0a18b438684511a4a18f431d863901021c543dd877b03463f9c7f68acd0f6a30dc65285e70956025c29b8c83196a0ed435b86d510d2203c7079303197a111426d8d7a8f772854382862d0e1a114469280810ef6068c7f38acd0f6a025c3dd477b942a1c14316877a942b1c14316870d08a2349431e863b0c72020438a8a731456286c5128883142a28a450e88810b1e1cac10784a70bce170c41688072606383c2228a231af6534426d91d3143d29ce38684511a4a02045398b0914fd29ce382862d0e1a1144692863d01021c54ace8a7315362accac994a10a7a160c54b94d1154d2a6e04087050c7a1c342288d250c5a567429f8a72812f1c1438684511a4a18ec31c80970e2a05fc1e383a50f9e179c17a9340951f129c44e4a718a762a6a3ddc2d3280a0eeca328c2a8ef714fc102870d08a23494382863d01021c5431881a3096a1dec3dd93c714e21cbc2c7844527a2170a539ccc1034529c60d184b5173e1dea535d0af00460bfa228c4510c5a1c12531c0af0b224b7a50cc59b237921b657882d31639207605793a690173e840748f408f9f089415547c1877e2a123ddca8f18820b4c654477bab4e2ae2228c7050c7a020438a870d101611443bd8b57144a2b2c5988af90f0a07fc2db83df0f760f041fe81dd169e0e923ddcb5915960efc38a870d0c621c6c58a81750d6e1eec583836d24824e840ee81df10be0cf494791dd0ae615b456847bb8d6e1cac34782eb10da1f3c6e7477b88a21c1431e8a190f761dec2558b928ef71c143dd8a191016114453180970c7a1e143bd84ab10391eee04b87051016114450c863d0f0a298c3bd870d0e361eec5ba83df0f822df41b683f924820f040ef833d23ba14dc9088ba28f831c341b1863d172616dc395863b0c7218c438d868f0a7a14dc5cd8ba30f82077c1fe83c117061adc17593c88f83243c48894e30bcd1eee04b87051016114450c863d0f0a298c3bd83630e0a202c2288a1914c6025c31e87850ef61c34318871b103a04dc1df853714d60db41fc92410782077c19e82e923ba0c5c3e087bb101e1f342448dcf083630a46484a6b8e0a202c2288a1914c6025c31e87850ef6207409b8537077e16dc38d8a6b078229c46398c7118ca03940a88527099e14f46374a71840a04dc1df94f10a6e1c5438d853d184a29c46458c91192e079c267856d15da15cc40486bf25b929ae382880b08a2286453180970c7a1e143bd881d026e14dc1df870d0e2a1c6c1fe81dd03be29ac1d28a7118e631c4073868894e3081409b83bf29e2)) (q (ReplayFast.packedGroup 6 0x10bc33692fa885f12942d985b1085e27bc4f68d2b0aa212840f784971ff2477a24bc5b10b6610bc4f689ef1a56129424b92f7093619b42a84497884634aa217cd2b094a10bc21192d2885f34ac27485af0b6210bc0f481f5092e125479785610e2615b426789d526ad10be69584a5085e1c5499c442f894a34ac217840f09d216bc2d88d5f0846128462b84cf0ac6275490b4d5f8cda15b40f381eb24c23cba695c4e90b6616d42d884a51a0627844ef8ced1a56357c686867d0d8215449d984530bce4b7421284a0a5bb16c42da89e113be13a46768d5f1a1a19f42d98d03094a34ac3608551276607a424a856d0a0e10ea6afc5b50b62357c68486d1096e2a7c06a930b0b6216d46af86d10b66340c229862ea59316c42da84a50c8a12dc54f84252505131e1b784c6a42f1b142f384530add36b60f08de69a5734ac6afc4a5242d34ae2da85b109d233b42d98d030b3a342425b8a9f01aa37349854b478a0a4d1a2acc559268d1aae335866d19a513a627486ab0d4a13b434444e989d2129435586a50dde1bb42d985b10b6a340c36089df13c213b42d78b4708a634ac5d185971d4e357ca1f83b31921357e27694be9a571b040c08d930cda357c2f38551038607840f18e3909412d1ea09866d2591285e0c586cd07491aae27485b50b622d1c27486ab0b6616c42da8d03269e2e8c09d8a171a1a364c6af8d231b59285e2da85b109d21aac9a78ba3142e0eac1dd8cb504264d7492e92dd1a11285e36885b50b6213a4355813b269e2e8c2d98d0309da1a1c50b85af0cd619b47978cd31a4606ec695534f8b6a16c49a78cb507c204e40c784ed0e0207540e786fb029236b468a8d0c9b5b16d42d889df13c216cc68185af0d824344862872718e21ab41a48daca69f04e40c785b50b62277c4f085b31a0613b438085af03aa073c37d8d151a1a1b04868814906b6348c6d686ad0e4d33961ad8ce49a2b0efc2a244e989d207bc9a793550b6616c468a869724614d5627481ef09da1a949aa9230a6c710eca308440a69f13a49a785610d2e07d42d78f2f09da1a129abc40f094a4c2228fc7130a3e4bf22b0c1f503de16bc2528727084614ac2b0849aa69f13a40f7871b093214a29a0ca4b096e304a985c4a523ea285e31e847c8a8b16649858a16885f191421784a089d312942a2934109d219b49a3c42325f513a638d84ed084613a29a0c4a52671477e20791de8a8b12942a2933988461282320cf2f0cda19a40f885268a8b12942a2866d0e36532c32086452672179a2a2c71b25f6149c2498544a67313b40078419094a4e12999c4b7150d4ca62528e9d8e1a1c2c74e53278bae176c2179308a63f061401253178a7a338298ac4cf1942502c29287130d3e079c0af85e708ae15c2984c5510936128422981ef1ff2179a2a2c1e703de15142b852fd83d212542b852fb8a4a148c0f7871b094138f671e85e6a5ef126c24e871b25bf07bc29552dd896e2a7a96dc6c10ae14b4e24d849d0e2a4e72964c5690ad61c549d84ee183164c9a759ceb308de3b82961c46308ca3afa94dd4af09351b1636286c90bcd4a2631e91f4a507035425052818142117a930c71b092614aa8f2c6190c3615a28efc61b0bcd474e08188d8a38b00f491b8495013215740fc8103018146f604c80248127024c04c91f4a32f1d0c1fc47918bda1e428c4c79d1bbd45e639c85c2a1a7083c9fd50d18cf21542862c3e50d321c9a194c68b0e360ca411582c8a05b18a42f34ffd8c7e33a26c0c0a31b013fe634f85289fdb19c417e4f45849a0cd43934f4182ea4d0c9d494488ce71a6c39386730a550b8e949826b0f321ee417147b78f6e0b8a79bd1df0dad3cbe33586690e4d3cae91b86cb0c4e0e9a794c14102864af2792c34505d61f9c9f7838c8577033415d4f238c6e08b442d4f158d2a1a4c2f34ed58c56179a74fd37505464b9a74ec423246207bc25048638e8e3b1a3d7c6030e66031491d87af10c539b61088e8b0de6070271ec01d08bd351e1f2837d18d62a246ed4c7b8d2e14a25e3ce17178e29341698be89467351c5194c7998f231ec1378263207d38e62fd87269c2f385c16f82d5147d385e5de82d71485375ea258025257a017c1644d2197d6293c16f8c189a3f094c13390d29a37088c1654d1184162b22667cccf0a2931fe1da83bb18fd0fbe10583ee98f3446463c905e9a030f3492e4cfb87761cc499c940499f3188c22c43378fbe1f6c3e387cd066e0c9a678c1611a524844646933299df0ae4981880f0f650016002816499d31d1433046598e72080c32c4653888e18cc39685830d6a194c42987d9101e155c0e9848699b32d845b682d516c533060c981971fe931de2068c76960f0d941a68b0698632d8c5f683b717ad24a64948bff0af22fda5c1d5492a7924e61688c30925316345c14275927224a212dc25b04ea436265cd1291f2611ac8994cb197920b545f54ca985ae38e25cfc621173d1ed639a87b499471a6ca71476186ae1d82650c69b2975327631b932899371b14a684c998d824bea649c6a3250532362ff92d28ceb056c33a4c8b87964f522a6c5b30a9920462db881098fb12dc9ab4c7ba18a09548374c7984b242e263bc5f70bcd31d68c190d104b2420a639c10508752b0e23a846f1f412af65618cfa8fdf2af43f788e8957b2af4470853713bd) (q (ReplayFast.packedGroup 6 0x181c5e583510e6e5254a6642339c4202ac37d825304651bee05582af1c411b9e01f814a8b93081c1058a24880b0e7446d439399823d640ca8f88800337dc0b285eb0dce00041c98eed0ca239521c9c6e702ca10141c98ec10b7a10e42618d6501c61bec91044058b921934373816500030e4c76080910c12210c424874f0f3a08a46ef8001006e35946e384350a123b4c69a8ef487270e4c326881d1aca17b40b286e701220a261448dde872720746b286fb0bda00ec1c985bd080a3bb426180e31caa09a491144058b7216f42318404903b17b401d83930b7216f40b286e7012208a43cb87530c12193438092491dda118c77147018b7a04142614405a4923b8a1c9c6e7072610142e4c5eb02c910166cb808f0e02359440e8ec10066086c114879b086a3b4c2028b970b921d6402c8004903b365c23583928e03365c72a826901d21c0476993b902c91c0613486fb006616ec2de92bf1c361c0477194111c620abc2b247019bf6119c2198eec8df716ec2de804d009e39622e4c11b02321722373c16504d639522e4ce7b1d9a3bd22e3c4b322f1159604682338aca171c2e28233051d159611485650f2a17243d3828e8b5f17ac1388ddf26b6359a2b2ce5b0451157e2b2855f0a291516572813716d911461a582eb0d6e1cac228885f0da9137601b8dca88a31f0c3e68450892f077c92044578d2e148a217c67b0bcd07561f386470e4d073e10880bd0389061621785b70b6616c466e89c3138216d466b86e708521b140c28697039e133c33d80e703ce477c2b841cf8b6216dc2178185092e2e4c38081d5039e1bec66884570cf2338c68a8b3088af16dc2d8842f19a216d466b81850d2e1b9c21484971726270c4e085b319ba1c042d781d5039e1bec2f38b3102720524691845719c6185c92b44578a8a0eac1db8c89053639da0c2c5b50b6216dc2178cd7030a115c0f386850cda19a42934457885e16dc2d985b119ba270c4e085b519ae1b9c21486c509ba15c422b800b030a4e2422e44dd830a52fa22bc5b70b6210bc0c285b319ba270c4e085b519ae1b9c21486c50856207433684dd0bce009422b8b110add207621785b70b6616c466e85b519ae27044e186e708521b140c284970ada1a0637685ac830b10bc2db85b30b6233744e189c10b6a335c37384290d8a10ac2678681030a2cc2340c50d082e15b40ecc189263d06162da85b10b6e10bc66b85b319ba133c373842b092e2e4c4e189c1039e1bec252844303b206240c581851912009401f80830a2a2a2c2b9859d103a338a0ecc5b50b6216dc2178cd70b6633740ec8ca3099e270c4e086e708521b142b6859d0d0507662d885b7085e16d466b85b319ba133c9088c6d0d02270c4e086e708521b1424b8b930e02073c0ec86fb094a079c2b685730a1a16742218ce300de1b4c432877d27452d1e01e91bc8dcf10bc252851f0b6e16c42d98cdd0b6a335c4e089c3168e334459886e7262d2d1e20b93148dcf16c42db85b519ae16cc66e869728164d8a340c34306ae0d3c6708ca50d2e16863a386b08a3f129421d4497892e175c28f44978d0216dc2d8842f0b66337424b85a119c615cc0c089c3138216d466b87010df61b142f3866d0cd235ec9088527241231b459881df24ea1b4c644886b0c5e1f943738ca5153f0f349ae46e7839e1bec1a783b107d91a062d8842f0b6e16cc66e84970b42167c2b1c5dd0d0d147e2db85b1085e16cc66e84970b42167c3434497892e16dc2d8842f138627042da8cd70b66337428f80450832335498a84290d89147e24b88170b6e16c421785b319ba16d466b870103aa073c37d86ab0302270c4e084530d3e147a24bc42f0b6e16cc2d88cdd0d5606044e189c10b6a335c252849708a617542b191cf2555158e377862f0d0615669598ce88a3f071c28f83c71911147e0e081c71802084c1d586ef1662329467186d510be21ac3e687e5071e0fb41748343069e0cf46364497885e16dc2d985b119ba1aac0c085b70b6210bc4e189c10b66337496184530baa490c75944538d8a477c2b7442f885e4ca42da85b113be27842ac8497085e1c3425284530a3e342425b8a9f01aa321a28fc7450e821a02229c5b50b62277c4f08559092e10bc252851f276a114c2f392c91a121d0421785b50b62147c24b89df13c2156425293b508a6179c9648d090e8a1a0a28fc5b50b62277c4f08559092e10bc3868709094a1434282851f08a6179c25284250875158610a83f68ab315642d985b50b62340a2acd329085d125e2d885590b661294217870b0e1a19b42da84971a051566336842f0e121c2c2da85b10ab250fc2b68cd303ce15842938ced1746165c77984f309e2371440b8ebe8ac319f4337870b0b6a16c46518d0d174632442cd83bf1cf23a9c17583d518e20fd419e4559894a10bc33785730dce1564286859f0cf63a7438081d5039e16d42d88d0d1746342c1df928f10d21e1c0cf819d08e239941878de28ab310bc37384e90e8a1a2228fc49b25fa47d2274c5dd0c5d125e21192df094110be2528d2b09d219b4217842325ed10be2528497085e156469544e9894a34ac24b856109d216bc2d8851f13aa133c9a345618822103c206929a8a3f154499393090d8a179c22991f503ea147c3934497885e34ac27485b30b6212945a38cf4885f34ac2118d2b094a) (ReplayFast.packedGroup 6 0x20bc42582030e7208dc5628b1925421dac5944ac58b261adc551c3b70dad2a7e143829310da2c6250cc63f16b6192459a84ad0e721c543868d2514e62ca458c87ed0f5e0ec435b85c3105e212c93b48db8c7e2d6c5ab88db159e499459482df05b628a450c8ae691b7192459a863f16b612b439c82030b8620b441c87cd0fca236c51482df16524a8458c817507664aa497448db8c7e2d6c38d85cd16520b6c1dc956323ae2b9c1a1823727360cec143829305d22c640ba838a8f5f18fc5ad82df14520b6c5738b570c922cd425683e90f5e3aa411b91d71432524c56747d396ae192459a863f16b612b431887ed15911ebe5ab82950f5e163c5af47af8c922d5c6cd859128b63264567432596ae08ac11b832516151bf637e8a2926d22cd425783ad0686434c2c78aa28dfb4ae497380d316ae08ac11b828716160c9459482151bce3a7c13d810a864b0bac1d687ed0e7a475479283ed0dfa1f7c3e383248f434a8459482db05b22d6c96b8a288f37084c54f476b87d2475ca28470382c21a8c90a83410def08dc1bf40fb8a1a106207ac0f5039a03ea32cc65916aa12a45984659894e2cca12ec0ab1a7209746e945578aee111c0eb454b8d3a120e1bf833e83af170c9c0855681e7152c59f848315ba2cf43d08ac503ae287c0ff80af096a164432c862d168616b4397885d10660efc88f919d012e1dc413b81d301e5120e59e848316821d1c0eb8a1f06e60fe425a86588a972cf43d08ac503ae287c0ff84b90e72152c8bc91db15e64a8458787a1158a0ecc39c87028cb31e8456283cf07822d0c9bc8b0e8a971e843cd44838f5e2d0c46d86f715ba1e8456281d7143e07fc399860305ba2cf425c854b25422c3c0ba8591090619642e18b2d0dfe20b40b987cd050e0ecc1c8454b83ae287c59e84b915ba180c3998af32476152c3b588530d460584694880f2462106c2718b2c8fa31d241fc47af8da21eba37bc6f706da2c0c3e883ab079e0f045a18451161d1f463d08ac50fa22c3c95087d3077e2d0c0eb8a1f15e62cf43d08ac5015e16442a188db8c5a2cfa3e9c7d1161e2cf439a86f706da2c0c1a187a1158a075c50f81ff012e12d42c881d102e205dc2e18b3b10621b343e394c88fa32cf439a81d7143e1e8456281750e570ecc04bc4b5012d1c0e3d08ac502ea2cf40eb8a1f0972025a37bc7af04830f3c8cb41d78f422b1410a85cd16861c0c0eb83f71bce0eac59e93eb167d075e0eb85cd16861bdc5a087a1158a0db458183bf08a22c3c1e088db26ea2cfa0ebc1d70dee2d042e68b430e0608543d08ac504822cfc3a493751d8e0eac1e0837b161e1adc947885f0f9a373c17484c10cc21c6c31d82a9259a55c2120cadd03ae2bcc37b8b410c060b4459e81d715e618d42e68b430e061e8456284b30cb1075e37b8b410b9a2d0c395870303ae0a1c10a87a1158a0f8446a88d701a605cc75491fd25422cb43188721161e0efc2db845129ae2c0c3468241167248446948129264248ac21b92668def1f4ca168add0e8e075c14382150f422b1438183bf24ba0f041ff9241161e2c0c1a181750d6e0bac1c787d10f9a1f1c42f8b6d167e4b9c579822d064a1bdc36b4b6d8e5a4b3a588c05f058d28fe3a48ec683af17340eb821507fe1a220ebc1d70fa717345a141d7842a1e8456281d7167e1f4c1d583b707fa2c3c3a388da8fa7075c59f87d30e061cb4588874724ba0f0451f4b1183ae2cfc3e987030e5a236c51fd2cf161d236e59e8b410f422b1446d882d27ad236e1e08b3d0b624a845798635042a0ff4581868f0e5a1b441ee87a1107a1ad459d85ad23811f4e3d08ac510d220d49eb8b3c8e071e842cd8ac4857b01342f48d628493092433041d78e923b1c1a1937507562c0c3d08ac507822c3c9a1845105d61f443e98b410f8e1ec4a168add03ae2bcc40e8b3d094a4de20ebc22d06460c940eb87030579207631f933c8f431e845a087bb8e8e34923dcc5d70d0d1ebe35286888f530ed422847a18d4a499434444c78e8e131a3cdc59115891e6616e822d018a18d442d932f01f11dae29f8a1f16062b7457984b90f5d1cde60d8bed16e20b541d78bcb05262f7237dc36f0d321ac2327c5d50bba0c04a7446138c264a1c851461388ce11c484a46078c36117a182c3051add15969e781f88917122c7cd8fa108c63e7a245c48b22da119c8b5448b88e21eea1ebc5ed0bd645ca178d43d02210b962f0862e85c3177c317428b844a346a119d21123c503b66948c8d192502c63a283710d6101561f281592796014634c833c805f05f40df400380060bc46f040039c7e02ac74c82a51c421bec0018d51009a09741548d85005e15946f040039c7e3a6415286fb1c4202ac1158d2d07ae3b0c12f8003055236146f0827f1b4600cc949834304661e543cd879900b2015402887a70ed61ee4756828b01da0b8417280b10c9e08040ba8b8081db03bc21b8eb680073a6400182a91b09000e71f80ab1d86097c74c82a50df638840768eb1022a1ea43d387a10f2a3784001882a81db368c0538e3f01563b0c12f85f31a5a0f8c0fa83d703c60f941f383e1088a1fd471086fb17762ee45de8de11aaa00cc41585650f2a1e6c3cb805900aa01443d3876b0ea63ab4147861301da038c08880b1094a122c100817510222efa076cbbd178e28fc70b862d01da)))) (q (q (ReplayFast.packedGroup 6 0x438c2a3855d0612432c1138025024e474c0444117886e438421a8bbf08c62e8c30d8bb9092a10942de846f08e20944030840d1702053401e8099246e0a9c2a38b9520a2413c2f486511c12413408b80250552089c820903d007a39dc82283831312264c5ee859d1b22030208bc117004230e47e68039082a1fa440984cd0cc6477a61cc03d2406040c0444b95886e438421a8bbf08c62e8c30d8b81246e2ee424a91ff054e026401e8471029a16f4237825100c2103412f905b21660abc1548e7721222f748e28b95004a047c0938fdd061a41ea5cac227172a25025eec03d266a02225dfcbbf208e097c84e4bbf84d6094c86e4bb9a1c211c42318ba31a7e2e0413582531f052e8e5d1826b04a6437a5d1d0a904be41225c9c4ab19492e0687084711ed22dfe12f8f7e94bb103421494b890b3216452e82cf059a2a0252eca5d05b230e25b6c4ab17dd2d7e9288aae8d370354067845c89b7103421484230bce1a6c26f8527287a009426d8e8f0149137e206842902b6149c26f85e696b752145254b519686410c12f9086968709ac68f4b418cda477a58fc63f010103ce0798b1e967f1c2c38d8660967b32348f18173242a4afa59dc6ed0c5d2ce631e955e96671a5c3584b2d9bea1c6c6744b1981a60b22587c0d50c7a12fc8fa4af38d2e149a567c2030af6170a562c4b30b22195a329c4a90ca52a7e2608ffc8ff71a8ca4346cb8d960ea23f9c3b505d648bca1493bc846708cc95f407389e601ca3bcc00b011117463f9860a88bf117c2e58d948ab7188c2ad845e8b9736040b9845a899714648a744218ab633e2039c16902361024018804f0a32132c2e885cb08421fec3bc8767000e04fc0548072899705a408d8031009e14642658a9f10352a8e204804f0a32001c40d84ca953f1de43b3813f015e01ca3c5c1530f161d82539c3af25e528ee0ba83b7033d28662c393ac91d328ec90a48db84e24ee23f6c7ed14a20b7c5f647ed85b60b7454247a1a4e21a0a37ec50d297910760e18e05037d0e465c38a6116fd0e2e40b8002864b0abc77e41cb879e0ff20d1c39107160e443d081cb16b6068c9318b2926222c6406991fd05920b6c573828706490e460e58b5b034628a416f8b2924ca4a845678b19255205d41d98b570b224ba21c5c1a30b9a1e8406982c90346072c5ad839115ce08dc58583ab23fa0a1c594873b26220f4c58c91d7159e0baca7c817527de0e2a1c8c2db079e2ca21c6c0051e5d0c8e2dd9366839718b40d1c7a116be2d5c0d18b29039628a416c8ae706462b3c2c983bd071a037c59a84af153e4c64869438d8b261e848fe930f050e3d0458c432383462ca40e58a2905b22b9c3d0838d03c20c8a1c6c1a31652072c51482d915ce0b7c5ad87ed16be2d5c397838d03de037c59a84af07221bf42e188390fca107411b876a8dfb07a447588e90ae6162c0e08f29168110761dd87a111d623a4162828705262c6435b86fd1e4a2c2c19f869d0d4240b21c8c1cb14522d5c06f8b35095e030c0d18b2905b22b9c3f68b5f0e5e029c2c785c323d620e403787e50ed6514411b9502871b1e84191c2c923fa4c3c14383251631072e0e58acf06461294982432396be2d5c2c781a316520c8c3f6872f0b8620bc42587a126224b3c58c43238f420ec49888b1883972d7c0d18b29077a2d5c2c987a101a647f4143872f26222c649a187cd10be4b3a0d1cb5f034628a41c681cb0d6e0c8a0e5cb5f16ae1e8406991fd050e0b2410a83e726222c641da81cb159e164c42e934302ea12943ea81110f0e029c20e41cb876a0854397879b079a34049468ecf16b60fdc38784a504f6163c1bd91790666072c0fc839103021f345a8885f27c50e360d18a290f42034c164821516be0f9c41687cd071a2b3c46d9311079a34047678b1907ee1c3c1da848104f6479a46dc6b30d6e28621c6c82d0f9a1e840d18a2901a647f41438b5f26860c8e9508b1883472d7c5ab872f25422c6435b81a3105e212c1918acf0b262a8a191d2a116321adc3d0879b079a4a2c5ad834305ba0ed457388451616074617581d083474a845ab8323159e1e6c5ad82dd03462b9c4228b0a864708345af872f0b262174077942283472d7c5ab92a116320ed417581a3159e1e6c5ad858f24bd068e2c9885d02ea068c6e741d1906220b43e387cd071e0e340e88287064608ac16247a18f422d5a3e9c59724d51ebe16f84b115911e863d78b5f0f42163c46d47a18f5e2d7c3d0863f16b6192459a84ad0e1a0eac3e98b290782349458c9379159d236e3d0863f16b6192459a84ad0e1a18c446d8656943329cc58c48db8406083c56792c516511ebe3d0863f16b6192459a84ad0c62236c3d78657041a083c51492631651073622386bb02f2381c0eb8825039a203424347af8f5e2b3c47588e90ae651149428b410d5615d45a848db8f5e2b3c3d083ab07a21f4c59447af84061e8431f8b5b0c922cd425687390b22170c41c87e50f5e2ca41dc92f08f5f18fc5ad8649166a12b410187390b22170c41786bf11d623a49508b19288a49ac5a047a18f422d7c46d87af165249942c88ace8f4318fc5ad8649166a12b450c8acf0f4228a416f8b2925422bca3d0ca19159e18fc5ad8649166a12b45628ae70f422bce9bc8b18958b18fc5ad8649166a12b450c8acf153e3aa442e88390fca) (ReplayFast.packedGroup 6 0x4be0d18437025e0fdc2288ea9054e499a228c12f07ee085404184370346045c030840d08a215841fe870b0e121e0460a8ae31266127c99080b514d214dc0af8c0294d314dc601852709a634823c0c12f07ee0854228926307c2068c08b8437083610345348c1d12762f24573863504121e046ba94e5022223640618bf3095a56642b985931a5e2dba3c0c209014e02f45b784b30f0129a609783f7042a11441fe870924c6158404181a3022e10dc29f8ae9093e02f455d84b32905127e20682ab044a0a9c6ba8111013650f43b483a505e60dea228c3f7010604bc0d18117086e0eac10a85cd05520f041e68111093e11445ed8ad70a7e2f62228ca69081a3054571893308a250f45e8853719da300a534cbdd145f1adc2c9820309664f123bcc2d717962f145dd8d2716c10fde1fb81a3022e2ee40d181170cef19dc5ad82d72a2119de56982d71425172e2938bb487ef04bc0d183f70e864da403082410c560f3c1fe81e105921c6c2fb955f298e0dea24fcc1d182e14fc57443f7825e068c24f83f719da48443fd867725420c021fbc37b034604bc24f86890d06328c0ef81ef07ee0a94161449f83464da432680611a9a10c2097c1a30b96127c1bb812e8e0750cc524412f825e068c2e59369022e1c0c3bc412f834619342e59369022e10dc030840d0106530475480d3052a0a9c15282c9004a539438d955f0a4e33b409784e506fa450a2e5c1a3022e32c42e5837f0c9a068c08b8bd301da14dc5e145cb8c9a068c08b8bd3196210dc21a8c6b06fa14f42e5865122e6421c430c5ed1ae51fb649382df11111de60d18117086e10d463585ca8e0712dc9a845cba10645b48c185eb1ae613ec27694712301154e9b48061081a020ca608ea901a60a5416480250e36137caaf449f80c20dfc24f45218852131635194c6893f4da4649955f08620b242fd933e83470184206822327b617fc64691e324aa068c24f862b1daa218434e867914e24afc32486e50e4d127e64681a300c22d04044803d0bfe49548f193db0e861bbc36f9197066a1c9c16082aa84cf51e457241a380c22d04044803d25621de42ff9255086e10d426281a304ce323431f86610e8a20743818bb484cf323440e863f0cc21d141bf85ff0446103481687030cde493424f8b3d261e172c15287a11936450c2a982d901de14847cc82671ee1154eace913d145e14865308a68834710dc64684c50c7e19843a2864d1682068a262cb410ef232348f1843708362e9411992bf098a1a8c2908d391946039c22d85532542477490a836f0d05194e1da812c8aa7194c51385531502329c5f48cbf0956111c6aa91b48aa71fb416c8c0d17e2154c60d47ed956e2a3455485538aa65012329c7ed1a6a194c16d82df280a292452285538fc61ad42c184470fb2154a329cd51148629f453b84470952194c6aac26b2145354616e8bdf17ca138c35a8583088e4dbc2a94d39974a33141194d3599820b7416d8a1a998b19b43434ba5991a10dc6e692008e07478c9088c8d0c7e19843a285ff0e051de60308b410ef129e616d8a78955f2abc16c8cc495634a142f3861d23f9068e2ff8c8d23c633fc40e8ba503462ac429747038c521c0a5d2cac705b22e94558c62914e34844381d3990e05068e0d18a711561347e5b58bef2936305a68ac5391a3d289e5138ae4968301842ff8223086e10340418087191a034c68a8d751a6a009473f82950c9202945a082329a6b10dc0438c8d1a2a5394933806104464f6c2ff925523c634d469c82331aa2480265dccc9165614d465d4d51a3be1a743378f2f067a1abc1bf4d39810e323421b8d392402088c2ff8b409a73088c0438c8d23c634ac95f86a309bd34d60438c8d044634ac38d864909be4afa68ac08723c632341118061081a4c840ac8d1495732ae48cc918b08ea3eaa696c73f0d6134ae30b861d25d9348e5718c151a4314f45fc4d1f95ba14fc5fe4d1ba9662ba268ac0610bfe495400d80d3010e0f9c21b8103099204a422f8d0da40208ca67cc4b3096e12a45454cd1a6d254e466844dd89ba46a467c903689bb343486d90270be61372686c03b1ae608a43cb87530c1213fc2f98fe49a1701849654cf989fe35ca5d7cbaf17010a7e14f864325d933d65f884af182533b63fd8cd3825e4842668d2090589332e29d8d08944f289c16c8b269983284c56c82df15c932be2698c9182b62bca644c6790bcd321e1e6928a98e31d1c37d4c6d810e51e45c04c6196560ed45864c57996e30e66e4853515412a0e6908c3905ba0b6c5414c39956a0b646654a99953230e45fd4c3da6d2482261cc2d9195d30ce16e82df17c130165b58bdd96de14fc55d47378e6e0e441de8c30975f2ebc6094bc3980a2f0c16a8be2976b2ed46304bb997920b5c5274b9580c202225c0c08715c9295e2fd869708612626579837a8abb1a641a04117886a045c5df84f109f6157412f8253216237f4859455d8aba09ac8718dfd21c915768268dfd209d136ea728d7509b5135e61e8c3305a232ba266c4cd059e0b3453c44cd98660b6452b449595de14d461a42f189ae16aa0d7c123007e089c030840d25b202240d781b705e10c262888ed6822f10d45df843721c20944030840d08e211bc2318bb91746186c08b85ed007609ac129841521ca02ac7c187e91c1200f404c92371026)) (q (ReplayFast.packedGroup 6 0x103c2088ee115b64f0c2b48983120207a436092d513760a1c4364b7f936622645a889a10c6612c44d784c30e722dfc1708b9596a226842088d931b8626ac4c18b818aee07325bfc7391132083425880c7081610344808591015e4d2c8f54b618a4a269a5a8c64916a12d6e4c186b51dc226aa5a8c40d081e037c2514b4383ce077c0e14b418d2e532a570c63d09352b6e0c093c295530b549724a8d8a7e14d454689d90d2e274a546c5352996274a540c0df23f529f6261943294ef235c29a89d694e30dbc1fc4a6986de1a6419e81df07fd295e2598656945f478c9b4492994960b7c5f348bf8dd21b8439347ed842a0ffa3c0cbc505a62f9a39bc1872acd1c0e1d892ce8df732c460c45538aee16442c48b9889bb164c10193c489b7305c5ec8b6b05d607f42cd9546806b136c7bb80352129136e019803b1f61127e5a1936516a1126612f905a88932efc5d1846b07ef0fdc1298b7e87ef3e0c1358f68835f11d42358ede8347163c2c48bfe825f24dc48f82d5124d045e03084370346045c09781af0e8a198438d863f0c2e18ec59c863d247a531c31683f701060dd43a2841b0f36497415282a929ca136c579891f127a24ac49988bf198a133ca06872f0412127a1fbc1af081a10dc0d18117025e1d14330862d0c7a018459c863b0c2e1c5421a85530f360224005800f007a00fc6a18d9b085e151433685ad03ce077c2b7935d0e060eac1fb9531125208348dd91a709e21e021fbc64d09b906be09781a3022e06bc39f83f7089218ac5e982750df61ac41ba852109311bee2068697125a3c52224c3f7035e04bc03085cd0e7e1bec04483cf0016003401e876907fa19e40ee82ff215d0fde09781af0e7e068c030840d26d2295c33c86df0dde0fdc93183fd011207840f2800f03aa2ac21fbc1af025e01840d1936914ae1b7c33c873f022e10341fb80d30aa60b221fbc7ed1daa4a146cc81d4835f068c08b83f7035e112439b8cc08fdb1fb449b473780c204bc0d181af26d2295c1fb8449022e0224006800f007a00fc2a982c505920a940f481e1037e07bc1498a2f03de0a4c152861d0d5e151419f924d0bae0c0c39b913d148b0d6c1a48bcc945f1ac41ba893b9d2e0d022a9c617247a557c2908374889334ac2a941af8346045c1fb8a2f178e09d45e98209010610dc22480bd266a4a3452281af0ae60eec1ad84e521a506be0d18117178e020c13a8bd3041202f421b9335251a2914a728d75042201bc0e281c1026606bc49d8341280a0d6c5db93870fbd29160618211083610345f48bbd124e2f7c31a943d095a56642b9858b279a2f82224c3f70346045c5178cd90346045c13a859317a608240378a45077a50141ad81370fbe1f8c3be8787089205ba522c2750b262f4c5de872f0412106c29a8be30846127c5ef4a2f9796306c16a8bec927704bc0d1811704ea2f4c34b84998a6a2f0a1fbc3f700c2022401e84990ef347dc1554545881a10a46d58af289331514030812f07ee022401f800f0e8e10dc1f081a3086a0a941e08779145e078492081ef081a1ab4133893b085e12646628af32abd28be1e0874707c228bc1f986b1247a3cbc34b91df28ed28be3a383e1248211f420686ad1277099c3938f2f0d8a1b3a3bcc00f001a1d1c37d83e1081a175c2fb8425085217ec43a87272a5e058c358926d07e61a1c2af81f88a8b018409783f7011200fc3a381a3022e07940fb872102ca35b41fe82c9075634941e085450ef219445288a4b145a4de452043f7825e1d1c21b821507fa0fdc0fb881c87ef018421b8215025e1d1c1fe83f712760f84133862e927717ec21880d5103b0aa408843f78346045c09783e10e8e08541fe83ab07ee10342dd842908461a5c1338d010782154c9028933127a23c4517892487ef103449b8c1315ca14ec5fd8baf0b7610a434b842f04cf185c30c8726825f0fdc09781a3022e31b413343f78c5a0fdc0d18117127624cc29f88be87ef099c0d1843707ee539408b881d14d22b8c2068bb50a7a10a45228bf894d3207413381a3086e0fdca728117081a2ed468a8429148b328c816481d84ce068c95c8117083630545738c1d17920824397858f093e2fcc2118bb4893f033431b94a884cf04bc0d18117086e106c133849f086e2e5400784350346045c09783f7007e099c20d806f0c5a2d6c40e820d148a0b4c062941f267a1e6c318863d2a6214fc57494092b322b6a522c40d0a7e2ed468a8ad30852483481681ef1945207626e8ae3103a2f9a26ed33d0f3618f45b58bef015e12ac7d98fc71ef217a426e481d8c5a0b4c1b48bc526d248349078d1f03d2078415281be8f6b14fc525478197fe04b45fb470394961c0c522449f982a293c10684b5093e2074316920f17d6307439e858f0526170c5ed882f07624b4224fca4f096a08345e482d3018a18b45f58c1d267a1cbc2c786310c7a336c5f94451924e2224169891e87ef342c09781a3022e10dc07e82a7251a0fdc60a8c130552029c9ba862d15361ed460b8be716d60ef4a13859b275a2f6473b8c0a87ef03f421b928d0552068c15380a7025e045c1fb8c1915ce2dbc9ba862d041216445f58c1d0e7a0ef4a1393ad17b639dc60743f781fa10dc94682a903460a9c053812f022e1cd429f8b8115764dd431682030b222b6457493a7077a2b5c9d68e7715c1) (q (ReplayFast.packedGroup 6 0x8541fe85e30e8e1a0a0e6c01100460514950821501a60f9c2f180190816176420883ab0ca650741ff8863049a0d0c95c8ea905920a8c38d87212456499c03784a52996058c34381f90a2a05c42b981cd117a244429a8908839b12040e688ef119a4de447141cd83fa04dc9f287830d7e1df4417816f22f2221a0cdc0e50b9a07340cd89ab03ca103c208859d134615cc7708983027224044d782030b8e20bc35f87d28337066c0e6c62d1365066e5a889a1088e547c0cd86f3027224044d7857b040618cc39c85c7039a20bc4c187ff0526288c23d419b827224040bb89af0af6080c5a889a110fe039415684010816103420784112a3e111ca1991a3236e46bc26089b30c661ce45d481cd0aae17a42f889830cca1ae4149879321fe1eb414641398e8226bc5a880e50e82268409c862d136618cc98284a50e722e5209cc2e101ca130498240e58272066c07283030efe0f6c18c868f0ae62d4420784112542321c9328d2506861c2438687471af613742958a0713fe26649d7925f076a0742295c7a90a5623321edc319003217642d0824d07b623ca2d0c5a106e6246445e853f12211686347877f122a15cc488925f10621f1c48885a1283a246429f88bc8b4324440f088bd02a60d2429f83290b4224623bfc3190efe1e6c48888f3117a14fc48c941d06e607843e882a525a91dfe00c85d904a209341edd2a3162d0c0e072813903361a3c2b9830307b622f41e6821325420ff43a3879b11c61f543bf89768fab497c417884b0efe25fc4af897b0d6e0ed4947477f8bc6177c2ec840d082230a441d853311d50f6ea8483038d1e0c0c1ed877f2546211444a836f0fa92256008802307a20514479807106be3c3c78c83150de23cf2422d26512310f6e181840d08221f54614926507b51f5693288f88eff211447c897b04265072295c53f13210c0e2f1802325420c04458830287b714dc484430391f234944b987470a7e25ea072c13903361a3c2b98b510bc6008c206841103fe225495087d501ca0c0418188fd12ce257c2db80c7076a04dc1ed81750d6e06743bf87870eb621a40a88155251e25ac4bd86970a550c0e2f188b112fd03963ea92a10d1e2d4407241a18a7e14d44e48b411379039601185e306320c0c0c781a1139a26742db80e48343054c0ff8573077e04dc1a48987015e06824c3c7830efa05bc0378aaa8f1b054c1ee878d27c91f563478b510faa031c46947d5a5421a3c3ea88c911fb178c0118301116329a434147d596a2228495087d502ea2332450c5b711a51f5695083dd03fe23bc46688a103b61f541758dce9143178c2ef85d9081a10440a881570a4a20ea44ed37913152256376819a910f1034208815302aa25cc61489e08d1f22b42b988a1110e1a3c45892a1112a23f444e82030c5a503c45c489d96a22a3a347c8a1110e080c5a8889d0ae618cc39c84ad0b8620bc41a86bf0d1e22d43a38b51113a16dc20684112542225444183db02ea23f4420868b120a29c41fe889103be1a4429588a4920b0eac9f2468f8e7215cc450888704062d4444e84ad0b8620d431985b7081a1044950889507b623f4420868f0d1a224461488a491fb103c20886b30d6e1aec45c88a90e860f3ca70857091431eeca7f88b4833704e40cd88fd115a1d1c69288830a76285445048fd916a53fc456419b8272066c3a0d2650e81234646889ff0e72281a468c7330e6a27ea3a0c79b05c1194e2f1868287a3084c1e8929889bb282c4ce89cd13ee283c477897f0c661ccc1ed81790b6e031c35d82052435066e09c801f002203040cd4481941626549bc89fa85c714d445e419b8e822d44205840f0336079431684c30902194c0578fbd28763f120f2c40f082236a20cdcb5105c24a8431f848103ca0eac152819b25aa24740f493c305c507963a4863f25420f9c2f180190bbe17649ae87d103ba07840f293c3241a1b3c7a2419b83fe2d44240819b133a261c4c8812d11a226340b893c2890312d425589c283372d440cd89c3139a1adc26e419b82ea02bc0ff840f11a2280c2cd819b0d6e3f043bf84470f9a27bc24093c291a302bc205840d081e10442c880971f823f247da8fbb0e6a1cbc223851909e2283c4fb89eb13b61a5ca0547418e82234447e82a50bc60b8496a81e1283a1a0a47ec5e305c21f441b9868291a32d442078743039607749e1862d13f627cc53e89c68e832d44950864d0e820b82072c2eb123a008c00888ef028a054c09b834901ca3fc23a0c64d081e1d0c1e781cb03ba130c9e186530e8226344c3943313211d06205840f07662ae2329c40f120a2444a19890c878b1d0c1e294e1215d0b8e48888fd121a08343294139827218fc5bf4139827226ba0cdc0af147504e65a889a105c615cc44c84ab041a04e44dd872f0b8620bc4258411081e2e644d58ee113061adc1da86d8827310442078b9913563b844c185b905c615cc44c8b51134212ac5bf83e70e82364c360859d12021c9c4d180af02ea269c4db8735033604e446849a78d2e14b44d34b9985c615cc44c820d16a226842558b7f0c5a26ec39794350d6a510a171c89916a226845bf82ad003e102c008840f05c6030456d89ab0aee111c89891a30c9a46e485385e904d600ec3db42e396a22684255864d055a102c2078e69173226ac2bb84471f8246e417190a69733) (ReplayFast.packedGroup 6 0x279425282928f270c6424287930f5a151c0c791f88f8710342088fa90a323eb23d6c73d040615cc4e4813916a222d44ab80af096a4e0a3c9c57301ca1d8429a88c511a604e4441828d09761d04473476181ca25244de8139114a0a3425d89e50e8302bc2a1451b895a12bc28d853511064dd4473451b93ca4dd445244858a8e063c18c85730b56075c33f89fe865710342078411232214648ca41d782ee080c19580cd8bc6177c2ec883b088e129c06688c501ca1cf42e181d7105a1bfc403881f090a14642aa40cd888e0f7c7078637019a202440888210a361552195c5350cfe27a218cc1470ae6103420784111852532c2928b410d161c2c389871b02a2079c0ef81ef0ae2128c1aa83f9064e1f2419589f513921d0448c89ff088e129c18c474196821034208852503de103ca65871b094627240f387130ae227d4475868b02a20fe419387c9106a27fc2abc53b04122a342d18a0f094e50d2195c147081a104429281df03ce1d0429f853911ae0cac2ab88bc865715cc0c7832a8e83051c20684110a4a077c0f3857311c614f44eb832b0aaf14440df4517939a383c4fb43f9881a10445a08c29119225ec29f897286ab0d0c1fc4319906a1f6418c432b86561034208852503de103ca65871b0946079c3898571185214fc488897313de270c0fe817707ba1d842d9878b0f92031c06687d9115a253c703931113210cae20684110a4a07bc20794cb0e36128c0f387130ae205443458b411852145c46f88c911d6234c45e88e3094e080c0bb8735088e170c2ab8831105a1bfc3e388071a0a0cac707848506aa1fe232bcb410a7a14ec4ff4147828e2d0437886528beb212c3e241478bea051c295c8d7062f2a344eb4147804600442958146833b103c20892b7033a262c77089dc846b09a41298f26833b08040bb819c828f051c1a185e30032177c20585d9081a1bc434183170f5a195c3c98373049a0f343e18741046a24ba3e1c6f10bbe102c20688c1046b2c5c11a92a28f270eac0cd868f13ba25bc9de87c30fb61f9c4f746d78d6a1cc436b4657828e1bc42f186830f5a0d0c2ef85d90f2620ec47788c90cae1fcc0cd83c111991e4e0a386f10bc61a0c18b87ad068600642ec879301ca066c1278373079a1d04484892f12d6252409b8fe08e831dfc29a87408f27151c2b986570f26132a3d6c3430ae60dbc0cd868f09961e0c32b88ef0f2714d4501478391be14d44f7468f881e1044770859f07a9195e2b98ebb0d6a33ec47143178bc61bc43418343075615cc011840f08220bfc180836f1dc2066c3478657123a23bc4fb813702ee0c5c93493e48caf195c35a890d11be04dca6993b68caf1cc467d86d7117a21ac3f293b68997178c2ef85d9107627744f586b519f5051e2f185df0bb2132c41d840d028e195c3c987830f5a11ac7ce83131ec11eb6206840f20560c4c8ba4783881610348b483132049195e205840f082214643c186570816103c20883131eca40a4235902e8f27102c206840f2126427c2358f748caf195c84c47838816103c208917b1f4611ac8b746b9868a3aea347c5e3004636ba332c40d082241e428c9072899715cc2f186f10d061a3c29a84cb0b3e27bc50186b519f60f340cd44cb8a6a051c35c84cb0cca1dfe2068411201214648034665881e05ac33246b98d721d0609b89108d73104420785e300460c0477086f10d060bfc34c83ab0ae624444f78a0303fa52b46fa872d13f51a3e1d585730bc6008c20784110d1e0c0433f8ee113d6277435a8cfb03360f0c484813703fa52b439789e08d1f102c3479071227e0c4c0a390048d1f0eac34789090376167c4f089dd0412168c4f586b91f2a3d6c1898f6c8d7311c4096468f804600440c78137028a40041ad8349033631c44b546659f2a11ac8a044cb8816103420884cb22a5195e7bd846b214917d627685e31d8917c60f687268b4314440a5452b837605120a3c511028d137634c833a890305fc1d0447b837a48721fcc3fb0fad0f6e501858313dd0f2e3a3925c8607104420785df0816103411a92a3283a0dcc93c81dd0ae108d631784c10875051e0118011028d07963a383f881631a6405841d18bea08d20e6c49f18f1066e0e6819b027310342078138833707444d5819b13760c0c0f381e50b3a268c4d7840d082214b45b041d1aa3e26844d781cd033626ec0728945081a10442bb84471c1e52c4404880713062084416831912024db41e5817f050e073c67780bd0b46268c0e884c11242021c296815d16c10c6642886f5159d0746205840f2342104427891b0839b26bc0e889b3113203944a281cd0ae6150c44c819b137610441ed89ab1b260c621edc0e5128a07444d9887711310c660578900839b07444d9819b137607944d581cd0aea54044d1867f136d0c0e207841125b507460cd862d1375066e0e889b303361294149951e8337066c1464293881a103c570428d8816103421d419b935e163c0e889b30e5e066ca2189af0b1e1cbc2e1820d098222620e8c64d0da20b820e6c0e5128a18d43268899111a083425c86568337103c20886b716b504e625e955a81cb066c0728139039a2d444d081d1135e0a3425692d713650a360728139033607344808411081e074477089ab137649fc4d741d181ca04e40cd81cd130626ec4808b51135e547c9bc41cd839a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c0f7871303ce15c414684a5037a0d54206840f094602f4261935d081a103c251819b017a06f42b982a70c5a4ff496a81d71fce083c39e85c3105a20bc403884b0196145c4ad41d78a822bdc4a789ef2962270a0e9c1d329961c4c2078411081a14940f38571185216ac14981d705190a4e2f18a6a83af2d0400f80070022030426088d1094a074ca65870b24ba2a6c0cd840d082214940ef8c2906aa029c2b981d70fc60fb495382930b8614fc41788bd119a1afc0b3429395e224420ebc8350f0e170c48881671321074ea658713081e1044206852503ce15c437885aa833b074c0cd81d7079e074c0cd81d70e860674003801f0022497406041d7833a001c00f8011018227ac4f0819d1212103c2088139137a16ac2538ee11139067600381b3037a074c0cd89e1023a0674205840d0e8e0fec1b9843f0876041495141d383a6075c3e985730b3e132a0ebc48503a7278448485df0bb2178c41d8207000e029c2b9873d19c906762f181d6828f14d4475412d8a760a4a08ec5e30bbe1764295831113a500663e189fe800f006400380358ae6102c20686ed05c2280c471853713fe1d1421f803503361cc4a4f40359a4a0c0c2d540198bbe2cec00385350a6614b40a382e90ae6102c206843b087e129425d84c100de0474101801913b2272445a80c7015e47ac01a872f088e283c2ce89f480331034205843f00de10ec25280190bb2220c09680e5033629a4951824f02ab0dcc13f412d815e080c39e91eb03a60ee404b411d800e102c206843b098214d444180070a6a22f4003852d023a168c53b411d841a001c205840d0876197c25285351a4a066c29588ef0b3e1e0c1dd812c81971b4c35b86b51319032607288c4806b103420784111f7214647df4007881a0554a65871b081e104429281ef0946079c389857107f20f740a88b411852051c2b984010816032446880cb033a0d440fe811d13fe27d44e48a0709662b3c223882d006a207c003411d83fa063c20784110ae20ba4200840b0a7e27bc4e189fb02ee111c2548633006a001c5758829074a1e2448240cb96820c62064c14702aa0ca40c7840d29961c6c20784110a4a07bc25181e70e2615c41fc83dd02a22d042b984010816169c276835103fa03244ff89f51392129c2238035000e209440f880d105a4c0c2e189570e7a0392064c1510816103c29f89ef1386111c01a80c9094a12aca7288ac819305dc2d981fd07ba10040038823104a20a43e3880d0f1e505c98180c70456253c95c88ac800f05dc11088510aaa1bfc08e94671022206c06480cb000d0d4611084010816103c47188eb11be234c4508735040605dc2538447159e00d4416881f0eb6155406480cb023a1d54a3343299682067418cc65711c60a4e29c88ea833b1034a65871b081e104429281ef0946079c389857107f20f740a8868b168215cc0ce88e3117a235c47588df11a6228439a85a3094e111c47786b528821f244208637118a03941a88328833b2d042f1819d0a7e24444eb81d78b461a0a0cec40d29961c6c20784110a4a07bc25181e70e2615c45a08c2913b227fc48c89f5139208242d18557094e111c507882d1072201c3f2930312ae1dac072415593c205544e985e30bbe1764188415593c20554378819d033615cc34784ca833b1bc44f583ab0bc6177c2ec883b033a0f34484419d84121cbc2b9840f082204dca5689dd1dc2298c4c5415582aa0c6448485730d4a131c0cd819d13d616744f089dd03ae26f41dc8292833b178c2ef85d9077a20ec09b940526fa067228dc3bd27ca4df4a0244c78632242435283e90a3627acab484c68a3715cc2ce89e113ba075c3b044c793c21b441f489090ae6103c20887610a3621b44c5832b9dc216aa18cc1470ae612142cf89eb13c227740aa84c7081e0eec14989bd094e111c8698307211505564f085e30bbe176433241478bc6177c2ec814706320554195890913c21dfc332c66513d11dfe3e984850b3e15cc26584c783361d1c96244858bc6177c2ec85a30f250cae3ea877f028e055419582e30fb21e6429a88d7028e055419582e30efe1f643cc853511d61dfc0a3815506560b8c2f18023090a0bfc263819b077623ba242c51109091e664ff8a03077603940cd894f098e0f2c109941d26ba25cc47188ad126a27ec10284b700e21e623bfc15505c6168c29542e385c624420aac1550efe1f6629987c38a6e238a3bfc1550632178c2ef85d913c2199629f883a890b1dfc18a866486570cac24287c282ab0c640aa87d30a571f5429547d7951a235a3eac52d0a62238a3e9c5e30bbe17643c9c9d313c20c4629d883a82ab0c642b9840f0822055418889e113ba3b842ce898b13d61adc6e7872f076e3cda188c155028e103420883110f861e4c28c8f75062a14447b047939ef60c542888f6486231e4c0c885e30046103420784110faa1464288877f1faa0ee418882ff0602066c3e9900e8fab14440c885e30046103c208877f1fb20ee418882ff0602066c80987d39dc20dbc4fa479386561216235840b081a10448c68519230d055618c85b302ee12143c989e113862d444a783df11c605540fe8139115a0a3406284a509761d6c4fd876d015e0b5c07b47ad8c6a0b5452b429396a22524206840f05262294587955b13ca1294554429396a225241698dff25ca) (ReplayFast.packedGroup 6 0x3d44e08071126608d44fc86330b6e089c11182252982512c16188ab06321c6c3868715018607a40f091e1075225c44c783dd06aa26b41fe941d075623844fe82050e661c1417590ed07121e2a1aac3dd044e088c11282df0e76082c88390e921820c7e1c2831d870e0c7418f924a846b088c112920e80e300441118225241e004407a94c106aa01c418c88af095e2712038c2270022512c38a822504460b0c0f483a90e364784a608251001e036c799807105ba224c44782eb046a41da038c227115e264c4ba807111c90d5600894c104a2088c112800f13f222ac16e831901b63cca1a8c9ad0653233c29a89a480e30bac0388f388633004407a8329063222aa194c01101ea12e425889c0864f225c44983af11090c66256889a85172bb44fc422f844e08941d083a303d21c54145401f8416007a0bbc3b107dd03d606f8649051500460088943044a08bc47a820102ee03d44ac8731077a0aac18b80a71296066ca13894081eb18b407a4317844a0aac0538a1882ef03d418b822f0da2256447a801107aa05dc0cd894a845f253411780f50b1e0c5e3168958845f0bbc4a0801112860c5c1d583d312b21cc4117870310d61f943f3894c862f0bbc4a080f50022250c099888b0416253439e84b50b8620bc425862d0e062562188c227044a0f2436141778022250c0bb85870a36230a117c01112860d6c46140f592a203d44a68011128625641dd822f11ea0bbc4a086b706221f74425858f24ed0c460088943280a230a177c227044a0f1c240422f8022250c4ac83bb27d903d637780f483db12cc0ccc59125c903d607a88f5044e0894361894102ea25440f6801112861cec15580a7118600444a18201026e066435f87dd280503d64a881ed0022250c39d83d3045e222c16f83ef0fc61dcc177801112860b7c11182250556029c25b948101e90bbe008894312a2222c16f873b07de1f844278223123e30ac25b8654845f0f4c09941ed8022250c113822507561b0c1d68940826702f43e7401182662564316895100221ce44a64011802225040f688f502ea04cc4ac85cd111608bc04b894c83db04cc932895882670c44177893f045e00444a085e50da21adc0f688f504260f349ae89510e5a1b54432885f0f7e1f341758605245e0e3c099894b0d0e05c42cf81c286230bbc49f8349118507b646181fd05de24fc008894103da4dda181c22505da55ec15542ef9186089c11187fb128e0bbc1b7853712a90bbe113822306760ce43858496845f00444a083b3076a08bc4ac42ed8b9a4dd4172422fa4ca23d20f6c593129900461138225002223d40f68137118507b6113822500220f0436183a103ba07a40f683a30e120fec17689590446079c3898341127e23d41df819b1296161c11742ed87c2003c905422f90f61794113801d0446003c81090031fa23f8c2ad868301f60bbc176901b06e6405c226844f123e00ec2f6822e8337062c0cd42e38dba1bd436d42e18cba197c79742938be617ac12c860a851b17b42f4906e83af1a5430041d383a631bc8988463224d074e897913708d244920e5c5810b32163468b41a187264aea0cecfab2332064c80e419b844e089436683a882f3223c44b88b7112651344514167aaf61f3a0a3c859178d04e654c8c3314f2291a096cd35144d0476003867b1ce1039610684b91cb9033634c833e819747347d240c9a35a3edc23691a480471d0c7634019842202f4603401187861202003c023081600442088007019603343eb85150266051400c8b410192194a066c0cb00322d0409640c980322d0420684111852178c01182ff191603241a183d123ad0326065840d08220064292800729961c6c20781ef09460684389856902a21a2c5a08c29019223ac4bd89f5133208240bc82eb064e1f243e28e130f7a255c30283ad01c90326065840d08220064292800729961c6c20781ef094606842db87130ad205443458c290a7e1cd446488df119a0f7435d82eb1a0a1f143e387bd107e181431b83ad0191032e2068411003214940038151168230a4011840b0022238c4ff89730a7a0d5c18b8515026647440658a03028a322c4c882eb1a0a1f143de8605075a49940cd40cb80322d042f19456806b1d0c0e5401f8c661eba00cc03513c2001c00c8a150a55006600c852b003e001c56d867f11c627bc50186b507b633ea01ac0070816103408e80350a6a051c50a867f15b623bc3c185790e5e1eec0cd820f07761b5c43488350a3e170a01ac007023a178c2ef85d9107614fc4f48a150cfe2b6c4f589dd0af2132c00fc7bb0335001e00f80cb033a001c01a8535028e239c0e9813903420334072819b118a50b446082d1017a0f2c2e682e307561d7447740cd8196067429a88e7095a15cc1079179105e1afc00380a7081e104405e82e302ce2334770878302ee03320e9c8e7014e15cc14688830a86130c5a888c4806b032c01a819c803f032c0ce801f0032051e29981468343270c0d088d2803f032c0ce852b000e029c2b9801f0816004420686a5087e10ec037847b094a041425d80c1254606cc2d1859f283a066c05881d703a60a4c47187991386280c1ad8d588527082c2e191eb1072031c3f289cd12ce0d14a2841d7915a22e445486b91121074e39e87311405032e20684110a4a077c61494cb0e162d0400381d30e36)) (q (ReplayFast.packedGroup 6 0x55c1588385062d0ac6113822500e21b0c159419f82ae0044111819f05620ad485d42b3856623ea0cfc0e7044e088c3fd8071033e18b4194839301ce089c11187fb05de0c6400882ad140a0b5429989e286330e4c11382230ff607b49b542ef841e0044489863505aa0c620cfc0e7033e16c40738227044600441ef823505de0b3410792eb0fc6076c0a8833906821a641bf431989662b22177c01111fe26c4101863505a22b120cfc011055a249c11a812f033d08d6316807081cf089c11187fb002e003c11a82ed0112039c49642558b6200441ef822704461cf497587e30fb6076c1c1883c82af01c40ab926302cd067e47881ed126d055e0ab807100220ab4316819f11fe249c4d689b104062d4c31a8ac4833f01c4112862d02ae0bbc0088223033e0c6410783af12260c9c47886350966414c85a82551765067e0ab82ef00220ab4112890f04ea0ebc873415785de01c4008822502ae26b448783af21ce18b416a89f882af0bbc0b380710f9e029c316815711fe26c40ba82030b22171c41786bf0766067a0abc0110446083c18c83af122618d416a84b302ae2ecc0829502863301c4008822521ce0b5448985910dda43ea177c227044a01c436188fb131e089c11280710d860ace4c08203044e089403886c3002218b44c985910f590816159859304090ace4858579121d08162c389ec82ef25741c9899682e31acc35a86b72a2d01c603881771cbe00840078171040a246c1dc814511da04dc15942058f9e029c177899b075a0d54500417187761f3c102818f0e620d0c18c86b70daa21ac3f2817110ad0c663e780bd05de063c053801111260c7c71642058686081439887ca8567004411182251fea3fac1578fe2840b0eec18b873106861f3c1c7837111ee05c4175885711f61f740cd884b1216160c9f141718416081c44080bd117501c60bb8071044e08944dc8205078626040cd83a106320bbc4d4817112c216cc2c1807111fe00440108223001e233c0a281fd026e1e347fa82b31fc50e4e113822307250f0e038822704460d5c4b0838f07270dc426e438f8bca1a0a1abc2eb062f00441138223044a43ac88182af218d08163e780711372081444b80bd077e23fa102c071137208141da8980840b038c3e782ef2af505de038831702ee26e44c083b500e2249c111820506ae411413590d886af004411282af04a64152102c07106ae249a0bbc31700e200441118177059a08143e780bd1ad63102102c20502ed0d5e1118c4082ef0c5c038801107be0ab41138223044a24f449283570e620e3c2288889217638ec8739103018a082c0bb82b7070a1f8c3ed81db289e0544190868b0682248a1c7c7cf014e1cc405e88f10402509a1c4c963135a0824467431f863e263a102c223040a2c5a1c1c68b2a250d5e49e83b112490d5639e8011017a22dc25a8e2c864f004415682cd08a21f3c05e88f0863f23ec05e84b511250c5e18b893d063225f41138225074205fc48d8011045a01c44dc82cd04460ee485d4317844e08941d0817f00e20c5c18f83bb11fd0c7e1df831780e20044193831f045a0c5a193c227044a0e840bf83a30d660c640cd801112c225b449188f7059a08042c3933a863f088c18c8071062e0d1c1ba90cc862f089c11283a102fe066c493893111e21cc4100831680e30bb40384319844e088c11283a307421c4ca10407180e20b9211ac22704460db419d83390e16077c1fd422f83ba4d72102c017001e0222038c7491a4a059a008c01104460894754807082f300742f0845d0aee16442c789f11226326450440f586b20eb449240e784462c5a063c51d114501c6038801101ea08d426140718022081403894c106320e242578235115d01c610280710022031c07a822704460894a60944b241e0b0c444871b0c621c5445780c303d207840f791e10752039ca0e88810a7e22ca073c739112e083c449888f0b6208bc18f8327116e05e41a290d30af2162c0734327841e0f741e98885068a0bac0ba90d31cde16342bd88a301cf227c07388a6863f0f741138223044a452487c831f21a908be44b889311360eac19383b10f9e22dc69f8c991702229a063c0c7040a01c4008822704460894a2582c30e1a1c540f481e1075208bc492892707fa34941e788f126f224f2117c011040a031ca25871b23c2089411182c303c208bc4b0941d118e14fc4bc422f802201c410280c7044e512c38a822504460b0c0f483a9045e260417590c920ee233c29f915b0bd617cc30591f31afd08bea25822504460b0c0f0870d07fa50742f283cf0d05031e102820d0b62004407a8223044a08bc06382df07064bac1ab944b05861c6c31880c323c20d544b243838022081411780c705be055e1138225220e0e0c87440c78e7a03d41c48235018e0eac1d883af1412244c3e7944b1a7e18c464c8b8113e1031e063820d04460894a2582c30e3618c438a81e903de47844ba8157069e23920abc73d07b21f9c86987e30ae6203c244848708361114294856f13c627c434881570a9908be0088205045e089c11182252896483c16187152a36264a1c4c0f50446089490789c4845f083407a822705be08bc97292eb06ae26140cd89bf0af615e44818c8b13950d5e3f1880f0ee60b7c91284e300de106c220422f81ea0eac11789850f9e029c72342058022) (q (ReplayFast.packedGroup 6 0x1c41d5801101ce26b44e0873107de1f8c3ed8773248e209c18b806f1266088c14040e780e20eac07381678b1e4b92073c071133e039c1e3898081cf004431b81710e5e08342d880c507be089c111822501ce249c1168317216a42dc1c2816681cf1cbc10686d108a2039c2e14451844620cc3b894812449054e03883ab0022088c1ab859905a611444d683c707a608344c089b90d6e1cbc2d0896105d609fc1a188cf02a6039ca4645a1844e088c3fd8393134a14cc4da459980e2004411382231156225c16683c707a6222444988b70d6e166444787fb0726228c29988b28b3301c41d58011068a0bac3bd87e682f301c42cc891302f20f340cf417980e205e41e689b082f327e403883ab02f116664fc8071075616842cc8a090b4e26c40bcc17925c9169e1e780708b3301c41d5859325ca26c41e085988b4301c40cf83cf078228242ccd3791325163605781ff0022031407b876f0d7e166c51d445180220ab416784508b0f01c41e982e48b0314bc32d8abc8abb01a45d0455b83161b34a1f84e7074915660c593488aaf05f40e04555845600142fe455181ba00922a6c4b32925150e258934c87330e641ea45398b1e295a295c3d3038d147e3368507252d147630785c50c19146e0158d888a2f17dc71c4007800e1562271c0071561132e0038c88898f001c76a442f800e10ba229c00708a512660038b46892f001c71e4487800e485a242c0070d89076600381d8805f001c0174481800e4c4a23dc0071bad05f6003817c889f001c78a444d800e4caa208c00721a1103e003902c881b001c8ec440b800e1542200c0071a5d0fee003944487f3001c73f43f1800e50f21f5c0071ce10f76003928487b7001c9c843d9800e4c821e8c00725650f2e00388748787001c52943b3800e495a1c6c00724a5072600381c88713001c35e4387800e47a20afc00702bd009600380248707001c2f3416f9aea02920a8c3cd0289003e11181cd04460944113800f06f61fec2f285e10bb61fba007c00f044601c400b86f10022089c010867f02960544116816f070641b427e896913aa23543fd853513a10e0e113825905170c3c8844151844e088c85b903f061e3f7a00bc0710bca0084111800f0d061a1c3568151002e0a2c7ef81450a22144c0db90c3217a11d47c0428b844640fc113830f216d005e1288223162e003c00b808900e2004400e811705a20e0c1c3828b16ba36ec260843b0a1a0aa48278d9b07ee11b45d1428b8446148c63d940b0a0e14140f381df0876413c08284c103820a2a1c3c22304a22c5c00780170112045c00882d10706089c13590cb061e3fa21c1c50b0a26148c21d84c116b90546008822502a2094c157849882a309441118b17001e005c0448071004205440a281b706ae0dd41c1832086af0f340384151802208b41288223162e003c00b808900e20d5c0a883f307fe05bc09b83cd11ed05be7e782591ffd05461288223162e003c00b808903da0d0c03883ab044e0dd41c487fb06420d440a883eb0fbe1df40b78383017a04dc4878535120d0e0ea7284c105c90d5e1a18071044e088c46388ed11c21fec190836f06a23aec46e819b07aa167c05e8c0086ab01c418883d311f50ca60558df904c6376a193c1eb0be10c8611382230ab90ade39682b6830b00fc2d0412f830a04ba18fc0ab07190c762dd8640863300ec3c84317859e3c8a159c5e5056508d62f2823484bb279c12e4303841e1722177c007055a004495e420384064ad2176c20d23d50ade16b8c7c856b2c2494142b38d3a5532158c72f27b1095625a9488846b1a7443c42018b2e31320f6d49d1699076e1d68a60826705cc9b940e78b1e26e2072c3d300e308d409980e700e24994072819f8022067c16982d71361067eac5801081cb089415580e50022088c87390bb056e067c457889703b62b2425988aa83b7083c455419f833e083410589ac833f088c07290bb044a439c18b8e3b014e067c0ed87390e7626b20edc9b10e7a27e20cfc011056a067c1c382b7070a03941ef831d03b626c44ba825513f1076e25b8774833f089c11280710d86039c099889301ca0044316899324ca18d416b84b71a222602072c0e5026704cc073417781aa47d207ac20b0eda1dc492387e110b61be407a40e5846a039207ac2d307e10396073807124ca03941d680f501ca089c11280710d8600444498993131e0b4c105863509722154568835d068a05da07ac0e5044e089403886c300220ab40a3819f1126264c4c7820b0c6a03d425c8bb2833f0eb4072c011112e26c43e780a7135a1ce4072418580220b3416889b082af077c1a040e78606039c113822500e21b0c0ab88ff076626020abc0e7044e089403886c302ae0eb447d41578772039e03880e702ae067c47b83030c5a2584008818512e9067e0ab8227044a01c4361835711f6067c1818980833f089c11280710d86004411a8993030b0b540f641678f661ec40ed83210e0d055e0738157044e089403886c300220f7c111898f121e25c40ba831702ce0bb411a89ad13f238cc100873b0c6a0b540c290bb056a0c72073c157044e089403886c30022039c0cf89ad131e243c11a89f90c6a0b5439d8a730fca288c11382230ff6277c2da822500e21b0c4c7801107be29b42cb89d50cfe27f43468871070e0c5a0cfc0e7033e) (ReplayFast.packedGroup 6 0xfb202bcea100ae16f410c846508da11a40f98eb91b7a130c38080e31aa6059472082a71c4607fc6f241f39d420864236846502ca015c0fb81f3043a363c765843502ca357472682a71b6a38aa10ec1650b7a130c219843901c6355c6c58e45054e389c0ff8de883ef3a8410c846d0e4207dc2dd85b9043a087c21c8d331a8a0014a3e822b1ac20b242a48519054e311c1578d40843f11b42328d8f237e13b4002848f28fa3ba42a4811b0a32318c913421d88363a8410c846d02ca015c0378005091e51f4220802b04ca087402784070b7a130c07180750ebe1d3c8f7841f1626112c3a68ef702360a9c72882af1c5d086602b85bd04323ad423784751db23634261870101c6356c724821f054e38a210fc16503fe37b210cc16500ae16f410c821f098610cc21c8ec91ab6038c46d8dec843f3b643288e488433015c2dd82191ab610e421a80411db23b242df84191a1214642838edc843305940488ded0bd609c41444205a312212202bc7210e1e198402b85bd0b72086422c864d1c92081475a84391ab6059413b80910b7a16e422c8ded0bd600b423f420580ae0864102420f809a013c0f9420582ca17a42de85b908b23924048864d1bda09ac01d847e83ff00b441588db0f2a07fc0f940578e421c3c02b84c10cc1015e234846d0c9a1c9439087170e1e1c741168057041e10dc102420f82ca087c1078da11baa09dc69d420f8e4a1c8438b870f0e3a0a441078e4085230594390871d052207cc115860108660a9c6a98de51c4617ac157879e85231c9439087170e1e1c7420d8204843f1c9439087170e1e1c746de820f886608162aa860080af08b40b28091005211b410c864d040a35e46de843908660e0c6998d8b0cc609dc6b88407043617ac3048057108508161168165012200a423484070c9a081421c8e411bca0a9c10d85eb04d6388c30486150ea6174c331840e840b0594014820503e608ac10c85bb162e0a0424784fd07062ed433c842f03462fe2102c0290432106c21f8383054e198c20d81650c5a0aa410f8205041d087e2848ecd0b9e35b2107c091080e083c6b08df3043e18542f594251bbd08b6390870f0cc108662ea85dd0bc2103a102c5bb0b720812107c5bb0b72389c71782058a921464683858f1a0507fe8f7832483db163c62a41d1901e1f220cfc6950d26103a0cdc58f0a810666544832882f339cc55f83b1158105c6005923882cf00f49c641558b1e434a0a9cd231a2a2ff429d8ae6826b13146468d2881f3039c59a8533165d039e29a875680b318d429c402981ce0164014863d097633a207bc63d09761982073c0ad05c903168839069061e3fea056c6ef00e102a68ac90ab061e40d202cc0710bca49ba014c059005212ac25a89c080b3226c01484a7115500a603883ab002200a431a8059015a0b5c0628d110151031639c8807109a4eaa054c0ad005202a402c80110e72031442993aa81cb16443a040c5802201c406289cb079e267a062c20d018a0b5c3b980f70e7220d42e1846d25c502b60548071116e02b41e78896818f133c29240ad80b20044014863500e20eac06340a980520164008863500e20eac05480ad018f0b541078ac8815b225c1ab888501ce4de444940a98052016400882d70c6a083429c405980b200a432682e480b301c41e78011015200a416b80590c6a01c41d580e51a2223fa054c059005201c444280a907a622da054c64d06ae067c44b80110c6a2154a02888080b322ac03886ef005228046548010805301c41d5801102f200a406380f900b2263c487819b07820c440ff89ed135a280435a82d3040a4cea02cc011018a01c41d5820d02a6059c0b8862d078226144cd86370b262174acc882d105e491c40386bf260604d40aa8925059e4e7c15d80a9015a01620aac22302a9016643e80110432088c02c87590f560a4415c82cf124a05560aa89970a7e232a0b8c98103360c444d4927f1371059e03883ab00220b4c0cc415380e20eac00888fb06aa066c1e0891b11fe081416992e481f3031c01488851156224c073c19b114e0c4493f88b6818f00a40bc80c701ce00a40bc815302e20fa43168071075603e43b786bf1096059c48d86b70e5e163c36c416780e20eac0ba94b481f3083400880c501f203dc0e880af02cd074611181ec82e30e04014807107aa18b40bc415382f2039c014890f0c5a163450040e7805205e400882270446039c16782d302ce054c49989ad02aa18b44fe88e114021ea429b89710ff6277a0b3c227044623fc478862d02aa246c48b88bb0f5214dc47b87fb120d054e00880e7059e05e403883ab044605d40a9862d26f224f40aa8a0d0e6a025a0a9c01101ce0b4c0bc862d263a26e2073c02902f2031e44288ab0c5a4de445b402980e20f340a9807107560044014889b1156225c2db86370e7a4bac97287e30fb615cc4079303193a111407288b70b1615e444f88a70302066c2b58893099e031ca27402980e200a4073816707a628020b3c07102ce0f4c4e54167802201c41d5873d1c5a4bac3f1880f29de4b92073c07107a626e2014c0e70052059c4b08223044e1fec1a8416780e20eac0b3402980e20eac0088223135a27043988e2d07de1f8c3ed8773101e491c4138c9d057600a40f68223044e25c43fd89df126607441c987a513fa1d9429b8a9281cf)))) (q (q (ReplayFast.packedGroup 6 0x11cc232846f1f6116262c8858916c91bfe605858516d50246048941a85ef0bdc1f846f98b362daa175c2eb1ff20e0a269c35f06b20d84594415b82b6134a37bcca10deb0e0c2edc69f0bb51b763098c4a8db72b0c8c084711f491b6631f8b588daf137c1f846d59f0e444c238910c8da731147b546d1a0d23fec18991128d8f0f8c08d46c58c6a1062361c67f08311afe2ba8baa8d7b01c4012436786ce2c9235dcad906ba2b9a35cca9f1d251ad69ba83788d47338c9818c5a88c70f7c23884631f191a4e0438c228d232cfc19e468f82d605b4786468d8b920cf2345c5c9068119d65da815309a7134c29246739a62137c33a467195b214d45f1466595f255f462c4067a866019c629466395f24c0c598404980920fc232dccd32429195e38f81f10a51195677d84691dc9194e2318fc08c871b34986464184ce1b3a31cc2e10d0d18de14486828c6b18e421741638026058a311d2c1049d18560f181f5021506e60dc83788c1f063c0a2831700360382306c063048d182e10881c0820f041c07f811a8c13172409f456580261592302d369098517f61ba923c8be31cfc13940118c7e0ab400883e70e8a113c09f45e7822e10ea126c5550499178e30c86c707051596004856486470c8c34f83828bbf01dc2ec45db885218022ecccab195a14d4079407780ee14ec2988cb48ba7130410b4579887e110c25d92be83ef07dc2ba8579153917462c490d28b9f05cc9c945c98d421a741c143259be20c92188c1a70621171e0ec856e8b7312cc2dc45bf855a00443238643085d16f639f82ad00221ab40ea84ca8b77188c09f45b9896a4a922dbc6ad0d5e04fa2dac61d0705058e00d81628b67130c22045b182620bba2d4c31f24dd169e04d80e0881b01c420683a68b433a4474545999f5603bc0748f488b1b0e1c08d4565802a11ea2aec1e903c2070a2a4c1b30356046a29cc1730985146e37b83788a2f0be41c141b9889e06e2284c6e5051113f625184c28223085408844f9810e0a12279c44f1be913160918024891f016c6ee447f8a0e331209ec47f027604f4508447f943e04dc51a4461862641a2228c1d90ad9112e0f181f50221107e2428568831b063408d440982620e9c17e440784ae0bfa201c4850add0fbe8ee92f91da10f7e7c5912508ce448a1edc159026104361f8810c80cf14cc29f8b4480c7019c031811a878750dc0ac84ea876700fc0c74393823605f40c743858a1633120c3c6a302c233c4676802507e2061c08d4001800215721c0c0012719059e000816686ab000428b42e180020b821a8c0011fd9099e0008266866f000445f4311800215920eac00103a90156000805485d7000433942e9800254ca144c0011e5d09ce00090c484cb00045a54257800219c210dc00127fd04a60008128843300041ed420f80024e3a102c00126c107fe000925a83f3000443941bd80020f0a0dcc0010765063e000920a82cb0004901413f80021c9a08dc00103f102461a18b9104e62c8a047c2cd059e29ea03bcb250a5a2c8202bc05700ee2fe429a8bf480ef14ec5d6405795ba2b7c2968ae2809b00040d2920a805712e45f74005879a0dfa000c07700ae00049bd86f1091e013419b802b02ca00140488df31bca13e401c85e9082a1fac3a98218805700ac6ec804d809a06e4002816504b217ac03b805700021bc4773802b0a1a1a1c33781ff1a9101360dc800502ca04fc24780370436015c000937b0b7216f47478dbd031e354c75e8eb502d2083c204811b011e1d4402641b9831e00ac0dc8e67027e361c03b80570002059400282590bd602443788b4f0d4a182c424879d252639020dcc07700ae00040b2800504b217ac04886f11dce4dec01586fd0a1a10d435286870c1619bc4218e7505121d3c10f418f882600140b28259091e1184430413f837a01de0158057000201dc09f818f062a35b45cb8511030a048c0a481b91af9063e0028165027e09640c78ea305d613cc19b88611d3504fe0b28091000a063c0158057000237646f9813f09e608142868de5007217a420a87eb0ea61bb410ccb4f0d4a0862102c02b1bb219bc02b946d000101de0158057000201dc6a78d3b1a920c5469b8511024640e45cb8d3280ef00ac02b800100ee08146ec866f28d9081603b8165000a099404885eb04ae081430542578b7614ba0ffc165041e02442dd8d6d0a3614bc2e8407782ca0014132820f00ae000427685110a1a35b428d87670fe2100c6f283151d350136016804d04ae01da0c7c05726f60002015c02b061a0c2c09fc057000216e46b68b970a223b6c6b8402b85d20c442e78311061e046402b80010b7205949bd86f1000a37cc27982b906a234ec0ff802b009a05a428d87630ece1ddc3f8813f0806063c6f2850d0b510d466f4805700024dec6f984f30de2024490c947f1bca175c01c85e9082a1a0c3f586a50ea6182c12881171ba90cde02b89cf00010ca62eb92fe864b28945108533145106f602b80010de216e40de85aa86230bac1888d6c862f00249dd431180ae3b9c00042eb9b62015c00085110b722e5c76d8d82857700fc96c42b98a32087c6db9466852300fc0a242899b720c3c73542198432182a116c57916d1087e28c9226843b1e7460f421984be09646ea41ff845637441328d3a83ef2a542c58aac83e71a441a282eb066e) (ReplayFast.packedGroup 6 0xa940ef81e125aa10ec99e848100c2323431e955f039a328c0a944f9802e18a40b884f908ba194e21d8463822e0f7e23183df225e11ac7c744f9965a10ec36a842309a62ed2266d10b20be0c547f944c181c2046a241c0250537060c14d4465816e009217bcff720c60c3c882423b976a0c9416c82cf09f101ee2668be1148e0b4c5e04017802e0bdc34c8745047601ec2608a9f0cc218ec2329323021e539c03883410c6a3234a87446585ee1d142608661002e1a6411d807b23e2020c23286d9016a0aa408180fd00e21c3a226c44d0776120a232c01705ee1a643a2823b00f61984a7286d906810bde260801708ca02ec05a865300e20e1c17b823b00f618a415385c925ce0d04646844086d30cf4a6c838686cf0d9c1b442f788ca02d405d823b00f6005c082865300e24dd41c382f68ca70aa4232c46518450ce634682230671172e2b8856f0a0616b2232c23b00f6005c260846489f32bbcabe8c3a82df00941f8816e88cb539459f833d06821b6499e837e880b0dac8d98fc508d6469a1b5c4650ca50bde1bf86908477005c1f2862906d61d1411d80b5044e02ec1c385c9080a0bdc1b5c23b002e02d411380bb070e18a42e483e506d6197c202c65d020e101409f436b802e0f9411d80b5044e02ec1c386290b9201ec154937506fe0cfc1b582a725ce32342e5809111d22ed21b5c227020603f402f84f9023508ee1138629047613cc3168b4e86cf0d9c1b2836b198d0da65f38c1506d22b8a270d08310c245b225fc26b23050ace88884671f0d08ee11d822709820aca241c3bf171111365d883b919910bde11382b38cde001a11dc017065e0cb411386290b9201ec2418749098248fc088848101060bda03dc01705660dc4349932500e2113425f8b0f00f602ec05a83870c5238642e483412aa608f411d938b081e12141ec84e10ada484c1ed407b80e201ea226c0170d2602ec05a932500e20e1c159808709822cfc314807b068208f420784410ce64afa03dc6290b9202d405d836d06e24724140810301fa01ec38742b3802e18a434980bb016a0aa41598071081e172411e844c8d73536422644f982560f62215c5710a06100a14ec29d0705039e36d875908e63e6a00bc0e7002e13e2073c62d01cd0a6e038829b074d0e8e5da81532832149c215932c869f04ac08d42f9869e2b7214cc365069a2c0a073c3a301ce0a6417c82a70982172e73086b887470aa414c42f9820a0aa41538e6100e20e8c1d3812b00fa0f6214ccc2301ce0a6400b8a3f18d6005c96b9453039a28fc3c48923068a249a14cc4c101ce172c155829900e239846ba83a5167e4b5ca29801700fa020c01282f9081e0f4430084350da9172e260873101ce39841528d75075248b4a728b3f002e4b5ca2981cd0b951e2631484f281cf005c51f80e30e62039c05e878907aa31ac048877720fa459c79e85eb11b645848f1886f21991e2607380bd0e62005c51f864d01c60aa415392e728a607343bb8c6b21e2433488582af022e4582073cc23002e28fc3988c6b01cd1e1e5f58bcd17ae1ea45f640e7802e28fc3c383d50e62039c963929c8f0f1cc400b84c100fa2cfca729305048e073436a843504c714a45da425ba68a2e720bcc25b2176098c89040e78982539459f8a3f01ce1ddc5da910b022e14a2073c4c1147e31d412f8b830982539459f8a3f0daa10d46dd8529094e039c0bc8b3684bf4334885825f22cd1b5621d81170da91e0e88684711f0d1d6636d91708eaf3e94233917c8e63005c3ac46d78b2e166c67e46c597a2305c60a87a917b11ae69c583a68a2f0dcc1ea4017802e145c04382a725ce1ae228bc693002d0926398933710ad005e3c1801683ff305c1df8b6a802f1d5c1bd8c23098209242258d7506ea08540ff80170e8a198431e86d72abe1b1200bc01712650a6e14d85170749076e0ed8c808eeb1dd47a546b98982110474982808d6b057c293424984921e1c35a42498492021c14086b91d11061639381851d151e1e1548c23010e092612487838b9a0dd226fc02109bd1dfe1cd82aa8efb14540948cce8ef70f841bb4777970e30c2124c37b098209223bad19d211e16bc8c9476f800606bc118475b8e5e510c2e1475785524dd41ba42498eb61d1454f8661049218ec3ab810f162e0aa403893750c6a2b6429d8be08e6b18d49b146538e6a49f4329476d8f360dd23abc7450cc218f43ad876d0dae01c400b892b127a249c25382b1079a23c236bcb3f010618a43a286610eae1b1492e82150dae20723b6c07d0e8a198431e955f0d8a005c49642af855e1e8a3b5c1090202046a191c323027d1d9e11187130b9207e23b2c44f0ec71b7c09f47618142116a05cc0b301720092320c1810c811d6e1f483748eb3130459647578e8a13042fe86608eab109424347518d8204fa320c1eb064e05fc320418787ca061a362c63b01061b1421d4555815615523a6cc0102861c723a0c7fb191a30a239ad1a724fa3ed2396c50715e51c9e03881c5038e00fc0be472583b215aa390d08f1e9609c48ce471d83ce02941c347178aee16445b446f98b1e1be2203c3a70306101c1d14305860a08c2387c3e5070e009408d812b06811c1e07d843a8dbb076494046138c261b747b947059e8646141389084869f2f841a78bce8e0719c45f3470198122ba429a8c1688cb)) (q (ReplayFast.packedGroup 6 0x14dc2a7805b001a03ec20c867b0cfe0abc3d18c710e8e0bfc692856521c21c0437c80a88acb19dc2724537804e1594020808900be14da2b2c0410112017408b85290e361592292c5e70a07009c1ef84350082022402f848f00ba00a429286a50a9e176420c91391f1e44ac834912f218211b414991371086140c3a7821f2269149607c84190a0e1492310c6250c4216da3dbd45f0b6d1ece1f2869904cd1d66357875885d74bd417546759aea4e9425040678cea4dac16880668bb3196467c92a50bb2337a3d8c325096e4daa3b3c5d51a564c022ecc4a716f1159602080890aca150c3b385d881f32ed49b580f91859180e7c7912f08da44da07cc7b101f212a43018ce08f633e4c23391328f5347347cd403b80761ea23d7c1e109451eb667f8ac705b6054a32bc657064518261f286088f5746647e2819120691e7e7b5876da0c611ac83346d58e3611ea364d1291f2611c489c44f799a213da33bc76d0daa4a922ecc677285514b65df83f708e230b2275c679098d116ea9c845d08b61b242db44d5945e4fd2200c4d509d60b6c66c42a184ea139498d8401094e309214bc29705410d361a680f2841f045c0b8812d15065064107407780ee17621b2c65926360d94272434d8bbe015c5838365069a14b4582407789da01dc02b82db0f3e2d245aa479f8a62332a16ec12d09da14ec3d5892905ba1e7a3d5caaf266117665be85d905b6015a3d4c033006e3d7a2a7c69718f65064a72817089ef360450b871889ab13dc5c5435387e2044217cc4d5083d0a66046854e81e70be414c8c6706a603ca097c54b025d1e9601491df1502130a3d1c14707ba11ee0b8800d08f6051a3cfc2db14fd135e13a805709ae14b429d8077059a2bd23b2c73f0ec91e46860912b220e0ae489a478f8846015a1cfc39f225103e625680f88a871e3c2a147678ece1e3e3c782d105ba297a3c7cc5d059e2ad23b3c76705a20b74927476d85a20b7452a84ad14b51d9e5af82cf24b11b6616e936a8a872ee460c402ba6a633d49a98543005517a620584a0855f0f74164425fa2c2459c8b190cd21e2097c32882ae89ef33641668b7689d733641688b7287d349b4290439fa17a096483142c7a8aa017ca2980d3058d0a861218382841f54dc6f882dd17690036006929e819332342ff8132804f005c00384bb0192482421c843702e200a4326861d054a18b46d9820f0d4a13cc22782e108c6103c958805f0bde022400680270542514caae82ad06ea18e41f484ed0ece151c36c8791073e0c54185900a873f453418790228543005c01482a51b66187432f82e1081e17bc279865d0b6e1acc227846306861a9431692090c9a34a463881b50666090c31c82a101c213b41cf86cd023613ac0fd87670a8e17a427b808f188e313c6248ebb18691b668388fd3061a42222f4c7010e06157e1dd82488a8f174c3c9846b1efe3ebc18a8f6689ef13dc13590930a32426227bd19f0a3246aa145cfff051641ba107c0c9002e05c41528db30c5a001c32e865f0c6d06d6196825708c5032636c87450d4a005c00384bb087210dc0b880290c9a18b46cd86290cba13cc22782ab036a0dd43b683e107d20f041f9820f05c216dc31c83510d9e103c23184ed0a8e157c2f7945307020ab4013878f09ee032428287930bd211ac7cb8f67061e3dfa2f4d19f22aa43f42f491aa89ef13b43c8878b0a0a13dc2e9909320e2426482b85e980a6206408a45d38bd2174a27bd095214a41d42f484f708291e66877830f1fdd1e4e8549157061e40ca3c8c5eb04d61eda3c7c4ed0ecf32e417b828d0ba7387420a41b5802e001c36c80290c5213cc3a282ab07560d0c227865d02e212ec6cd862d087210dc1f28d2918e209cc17086b3081e118c121824525620cb419980e10ece046c0fd85d3036a39a43c580c904d61e3638082490e0503260648fc322b91e2e3c5878d213611b47b9478d88d211ac7be478b9eee425423a90a68ecf19041cc47598d5a099c2174735802e00a42ed8d31081d1bde00b80290d721a74350840e8db31b6400384370cba1cd40e68bb5002e00a431486f702a51cd6003865d0cbe18a400b843700520dec1f285c9027e19ac23146d9800e08ac36c82ab0cbe16a2398d0811ede11ac83f46d7a2223e1c235910c8d1b077c0df411d8a960472271c54b09c500be038802e86d712941b546358e161d9a300c63b0c6903d616980f4835709440d543eb8a960faa1e5c54b0795155630d869a8a9753040144545810a01fc043802900491486115855489f3151463d440185b624e21bec5211a5106ae1f08d46826b01c42004007802e00a409a803d011201840d58745000e19842eb873482cf06cc0b341ab802e04d401e808900be018402e817101821e6c314802903560df42e4854b08c506ae00b8171026a00f4044805f00ba00a459f868c82cf06ac0b34463802e00a420783d10c0104d600b8171005204d43a280070cc2175c31e95390c6a4d8c21a846280cf199403380f8826b18a400b84f90dae0dec99e863d0c7e18ec36c81350a6f2ed41928c2d095712ac25a9401166214dc66b46d786fe13e2107c2910242083a349d4070dae2e6a27cc01702e213e4020808900ba017c34946d5859e5242349cb2d167e005c014868d839a0e8a159c2b3222513e600b8029165a13e43a487d12482) (q (ReplayFast.packedGroup 6 0x161c0a5811f18f60d322c3c5110cfe3734734456380ce031c080810901e601f421b854f062200fc0138e3702ca0ecc2c38024862300fc1bd837507c21d1c1fe816507660c440a58697281636fc22b454f818e019c21b807d01e600fc084810107ca34a40b28025001f003c49640f380ce10e40794365858e3aa2190c3750cf234b434a91df082103ce32c832100ce031c0848101004e020c03e8437097a366c1b280f910c603cc2b28cb90f3e09bc2a740f381e61b5a07cc6ad06ea0f8407c436586ca18ac2b143658d320f9431786ef00e20d94387448da8be1edc246845a8cef517c0cc417b87ca0e1c264811b02f616aa32cc32100ce031c33f84bd004e366c312847d0c321edc208c4110f3d0c8619080c70106196233acd290b01196634486ef0d0a01c42ee86690ce616022aac5552a421bbc931837f0c3f0a74266432180ce009c0638109020210e4041807d0642187a329c12b024e1b1c17e461f86f6086429b8607853a38da190c3e50433155428a952102521bbc35e40c78052003406383e1064200fc95882910112084c02e805b0432086c0d3928b07fa1c2c3a3893b06f517e61208688878b16ac6674347868e2c2a1a4c35f06922f52190c3c5018e0f8403384370872009c29b85d50bf20c8426145f987c2186430b85630b6e09022eac74707c200a431285d50c2e186c3ac92410f5e130a29bc37b0aaa09043d0418d87c20fcc1e0818c80a74194835805320b90f1603384371a52031c6388439001a009c1f080290aaa1e8426187430dde1b7c1fe81dd0a6e4efc34283c5051219243b44537999e14dc2b7455596761bb43fb454f80ae112e59984570e7e33121c6c403199d0d661af8359068e2c02063c067086e10e40148027018e186c6cd848d08960c841c6945503ad14b638083bb0e0511ae83088612235112e30d837f053a44347c384751676445a208c6d70626398a063c067087239a40638e630a2247b2063c0670872009c06384c30f3e00a420883130dad1046208837507ca567c02b867f022110461bf829d0dad0d96317838d06a717e43b240c780ce10e406383378da60e7c65c879f08d60d4a088cd4d0eb1031e0338437004e130c540843928aa514c9808b590d42353419b8e6880cf009c1b280671b9a010420c84350222031c20880a308571bbc15544118aaa181c6cd859d0a0e19d2063c02902e202243038d9b00ba017c02d80c7094230b42088bb486cb179c0888f8f00ce009c61f861b167644da190c5e10c5d044603380270642044402083650a5a10ac0138321022210d402083650a5a112c9fa928304ea1c6c3868b5909661ac424f92ef15c9112e01380670642044421a804106ca14b4225920909ca4c6c150849f05b6034c9768b110e361c3469486b126d514b6044805f093e11821b2c1110642009c30f865306ca153c272835f0cb10d9621a852d06c9194e0208f8708e603ec88b461f8222010419080270112017c0e684608a5b4a0c91e829c8857008c6e641118bce10ac1908067004e1e0c364861b0c3e1a6c13781110f060a74272923d250618943c7442b8642009c2158653022e1b0c9fa846104823534980852c8ca70c8401387830d92187c13784608c3f3dac23890628bc31bbc33c807108161d922b2d10d09fe3fca292d05f1fe60c3c88044d58e861d42215c06702e2366a190c0670c3e0c841f084d50aca010421a8067005205c40448d9b00b610aa26ac32107c2019c2b2861f06420dbc033802702e211846cd84d528a610ec08b86d308e20e7a190c61f00ce009c32980830a4a0c82215c4a10bc21062190c3750c3e194ca7283210856019c013861b0cee10ea215c067004e482430d842b0555194e0b8861f00ce009c6cd865328c21aea361c11727ea051a35dc61b087600a433bc4250719194e03380270c6b186c312c67f0c5d187e033837f07c215941bf837b00ce05c46cd861f2b3e160230fc02700ce05c46cd80290a6d17aea7a82888b77187c2dd45e18c3e19142174565a9ca35d410a88d90222033c6cd454f81aa044229bc61b0c5e1d0c33e86df08161822292c6c31b99134e7d9846d234111869a084b509662932215c6ef0c5d0a4e14985eb1afd0fde2308ffa8567158c317429d89a61aec054c35b06c62faa033c0a900ce194c0208027053a1734431844b1a9a0b943ac8418853b194c02080670d86009c05480670ca610d41fb82b329ca04bc2158c7b2ab609d414e82a108cf1c0c380949717a510ae0698d2b16320abc227923d0cde472a1fbc6530082019c36180271a9a0acc3298041086a019c054802705ca10646ba94e518f6556c225881701f61d6430581cd0e02139437c913686a7096485f42b38152009c3b3862e82df19e41ee876481f31d1c2e682670c5d019e159804101f2045c054802700fa019c0b7429da1c22e8c23383f680cf499caad94e51aea140c20c85d50bc2186430e842b06a6056c2e682ab00ce0f34178416faab6539409787ad097e3fe40ad8ca3004a0a740b745038b9a18ba25fc37f176a4dac26982db263612fc84142b38bce03e628180a907be10d4aad94e5004e03e4694852906f61c2c1598ec718d5140e1ef84350152539401387670c6a18bc29485cd176a0dfc26982b2830f061c11387fa815314940208089091e140c40b8117008200a4013808900be) (ReplayFast.packedGroup 6 0x7401e808900be42e4030910f1c6e019c7f985651c2a1fa43a7821f222a48b40844027803a036c08b8c7301b6007401e802902e20034044838701f20dfc01340db81b600741f2807d020603f405e83b302b6173405a803d071e0f641c38129099248440bd877d0b01056e1bf829d024f3fcc154807122160f640638109861a440206dc0db003a00f4044802902e20e1c00680f981f23832080cab71a3a12bc67340f980b6084c932879b1a4a086c38591f109d20c0206dc01d007a02241f2837f053a4434706801d007a022402f806702ce3fcc88b8501039a218482f40b982ca0ecc0db80710171020e5e9808315f60b3459340c7824e0d3a04fc5db071100ae88e910b02f200aa03bce0d00cf00f40d281ad0701009e00e803d0112017c02e8171067e1bdc36a402384160ada00ec07700ce009c011801d022e1d1c638809f0202042403e831110c5027e0138023001a34941484077804e0f8401180670a7a042408083b300fa01dc0f38165079a061203bc10902020ecc01f83930ed6069c0384027804600fc00e8117004e031c04f814b023e31ec03b409f818e019c04f81090202009c00e812f004600fc08b807d01f248f4285851108ae056c06d81d7085e51ac0b283b3072600943938163078e1a64327415b813e009c19b40f9813e01f403380c702120404013801d025e008c01f8117094a0d0ca2f8375072634a4199867f01b609d407c852d0e06055438040f981f20b3416d923318bd03e694a82d10929036e2df8b18818f007401387ad003a0dfc04f807d004e04bc011803f022e031c0e68bb502b6009406d827517a614fc37d40c7803a019c04f807d02120404013812f004600fc08b945502ca009410c8d291a1e0fe414f83fb0c5d027e013801d025e008c01f91ed028e11ec38d85bf041d008e03384390045020e16d89528047031c0118083013e218c01380f8813f020c011809f06ea007408b8027089601da041c023013e031c00e8117004e1fb469480768047031c0fc8027003a027c3d6808306f63b1c3858023004e007408b858102a60b940e694190433514c14a82c683f3027c00e81170ce906ae33d83e5055e0f7412181ab23f903ce0fc8ae2813f0864013801d01e6031c04f8863025e13b408b923d068a514c13a849f03ae2f4c21783210a6a187430d873110c245a4879959b219d0d1604f80f3247a031c013833716310b7656a834515b10866013801d01e6031c04f80670212040402a8863025e045c041807d247a009419b84dd03ae3a5c217861b0e6d07e62aa8aba813f009c06380f3013e1fb407c41ab8c4210ba04fc0c7010601f4013801d025e019c080810906ea03cc33f81ab004a12f408b8d2903f2027c155821907ca0cbc33782dc813f09d41ba83e5094a482404f876b0666112423342198d32353498083410c6a1c720fcc5bf07f106ae1f2801b025205ec28a40cba39a032c3d484691f3d036e14a80da81e7161c013853703f2031c0798067010601f42c380270212040400e8bb51a1e06ac0e682c7052a08620fcc0c701e6007408b8ca103f2008c34141f9803a031c0798587004e04bc14e811719421a0c37284c70dbe1a7c95581f903aa079c24f827517a639b429f840117d6153460c458780ce031c07980270202007408b8d290b0e008c41b4587976a343c0e68243106e19f427142dd9c4a1daa079c0c706fe009c2e68836818f007401380f3018e14f493c82dd18e21d1c59981f9093e015a16ec2dd027114f606380f3003a009c2fc812d150614f409c4563a02a421c18791468aab2b5c9bc8ae8818f019c00e8117004e031c2ea80c700ce19ec00e8117004e051c3d284cd8cfe3532190c35f1489031e079801d022e009c0638241106d031e0148147018e328434183dd0dbe1b94315865681e70c8401384cd01e6019c356874707c2099c15985e1098513362668321003a009c03b44cd864203cc00e81171a52115c63d837503be1d1c1fe866d29f50c86079802706410ac660182b116cd104612181d686431abc356945f06ad03ce013837b003a045c69480c7864a1b645da402f84d6218200ec0c70036002c00e814b00ce10e40138587018e004c00d801d0522019c0b881090016052c2888727075600bc190829d01e50c862b081bb0cb103ce7c3910b01e606ec88b401d805e031c0b880670872007401384110aaa13344318321056513363448023053a1bbc2664555882200bc0338437004e34a42c09279247a17c4159441180ce031c0b88439005e009c2aa867f1b9a104219bc7670c4900be03380c70872006c0058027005e052c19b858706fd0cde0638171019e019c0848013086e00bc188801b0016052ca2f801d052205f408d83331a5212f421c87ed0cb2158c19b4659879a1c9a2b1c59f1d1d0cde19b8bb4805f031c0b88067086e10e4013802f0ac603e41bd45638fda155433a402f80ce031c0b884bd0872009c017854f0d0239a415992090855153e1bf86af06ea1a641f2835784ce1892017c37f0d5e0dd434c8067018e05c40848013003a002c013802f0aae1bc41598067018e05c4084800b002600bc1f280cf003a05f408d8557097a167c1a682a50e390d362dd845881e711d421c910c818f03cc01f8067018e04240808027087201f421b854f0ac60d341f0816507660d5c012434d853a))))) (q (q (q (ReplayFast.packedGroup 6 0xb7421f42e98e261c6c19142dd884a130a0e5c1cb05fa53d41a841cb874e101c0f494f503950b6e31583fb00a90b3633e86df06aa131a163c6ad06ad0ade389871b0e3e0c8a15ac65305fd0a8e1aa838284f310ec13384f900ba1ee4a7e426d84da09e485942a1890a15c214fcf4701d23e9a14bc59901de03c478242919f1244740758f30851b1ddc8cc428987c650fc1a6425f81d23d32121c3e10c0d08ee05184f6845b565c3e08a308437163c3ad41a583de1c720bbc1a502ee2c920d2c36306b6331a0bbc35d16ad00060a081a500020092097c12f02ed06162c9822c82f705ec00b80290f1105ee0c2828304c205ea0c2c01700520a0c221825b0cbe19745da85db063a103a0bdcbb5030a05ea10cc67d0705084e52190d31495083e10b82e90181082e5098ad905a62b4a100c6430b5505c61ac817083f354c45b68a4a839b1a3c93d41cb818e0bfa0d8c86122bd06ae78d85191e3d06a6781880b2225069e2e4833e830f1d5c8c04185992648346d68c6a82ff172419d417b976a03b40bb4179882e00920bbc17715ce0d2c56a417786c60d220b8c32105b9059e20584bd02ed056e0638300825f0d7c1b0834681cf039c36d916c8253102c24d4127982a12e452741098396162c35f41058a6a325202fc6af0512017a080cc83076a332207cc4b719bd035e06b84b52931035e5c98a7e817312ac192402786d6101401384d2811312a4999407d820201f455984b119c501f625684b9152101ee1008b9a80ef07643b040678b76125c212834c80bf1b3c2db405d89d617dc3b2405b8c561d9202ac6e50dbe182201ec6492abd00ae317874b04cd009e23a8c50803b079c346400d83b215c2003c007004e003400e81030e8e0aa41fe400d804e001c00e80fd020601f4082801700aa00f40068117025e02f405a802b00720dd491e8b192506100404182a1026e0c8440b901080731a64387402b800e0074006811718e50036013800700fa0074082801700aa00ac21a800d247a51ac94181cd09ca444c02d83f6801f1a5c22b8d2d08fd00360138007003a03f4081807d00aa00f41ba8699001a02d4007870e8057001c03e801d014e00ac01c805b28b238d471b83070299016e07e8103017100e6003801d0056009c082801700aa10ec91e86d1039a1394211817700ae005c31a402b804e0dd434c8007003a03f4081807d00aa00f405a870f055201c2006c7fb030e33b411380d70049001e00e803d0112001c01387471a4a3832003c01d007a0224013803928d601dc013803928d648f400e803d0112018402e8c7b00b605c402a80c100be003421c800709424d8c23d802b0cfe0734296400d803a05c401e80c1004e00e4a3581670112017402a8061247a075c63d800d00ce073402b40678052333c33d818108a500e60b8801d007a030401c806707ca0dd201cc375003a05c401e80c1004e03e421c80a70462059c044806100ba31ec02d800d00aa1a641a0812709ce00e474b8e0b00f6015c7ab8bbe807301540138699003a00f4044805d0682018463d8171001a03e421c80c1014e08c40b3812709ce016c0848e9702fe156c7958b1d00ae0e7c620828d1eae00e420a87e90e9e0c54832903f043e41aa093c515199e0fbc8ee86cd09190426053823100bd03e61ba801d007a0224013805d00aa0f9434c8341000e007401e808900b601740308171004e03040b3805f01f211ec084814681f3007401e808900c24d8c013801d02e200f406080070112018421d805d18f6003402a867f1d2e147c0bf943f1e56123c2ec8c2d0a5a447202fc1b10352046a02ac027003a00f402f8089020601543a383ff01f20ff202ac01d007a017c044810301fa088c1ec8027024e01540ad412786ea017c00e803d0112088c1ec802728aa040c07e8129016a041400b83330992117c06d8127260213349b1412783564d8a084c5bf26c5036e6868c8c804f036c01385cd002e1fdc28140f985460b1a013c01d01b603f4081807d002e009c21c843501f204bc08483d906fe05e46358127002e0f9c3918e8d09420a82093c01d020603f40bc8c6b02ca031c05e82a70552049a0bcc3e5018e4f4a084c0db01f2007403e8027087210d4084815b854e0b1a084c01d020603f4a2a8017025e0f6405a803d1a520e1c26482b5097d03e600e80db01fa040c03e8027086a0dfc30380f9021231ac154807107b205940638524821334a40e68bb481f30dfc303801d01b603f4081807d04460f640b280c701f231ac29240f9803a036c08180fd044601f41ec80c7016a00f411a83690e361a84980829725d9036e00e803d01123834013843901f2001c00e803d0112017c0b88029086a3494385941901b503e600e803d0112016c02f8027087203e400e803d0112017c013843906fe0a740e69113000e118206dcbb50f6230b2013c02701b6042400e837b05521582084c0db003a04142f38108824f127c08b801701c60d9412f84012286158c1dc865117d1042614e801d01b603f4081807d004e0dec71b80bd0766049a06dc02706f6007401e817101b6321c06040db81b6042400e803d02b611ec757814682b7036c084801d007a022402d805f241a00340b8865d0e6a08ea084c01d007a022402f805b01f3001c0a382a70585036e14e801d007a0224013837b22320aa48858e0d221a) (ReplayFast.packedGroup 6 0x81611d82aa83a7076415041ad835a185c01a862e835b00ac043802b000e094426480350052101c1598dcd03ea000c27691f510c203e46f740d9852e0c9416b936a800300a4ad080b7000102b61ea83e3073100f61bc92d92aa500d60158087005200d401e8679066610ec27581d70816130a04dcdc9154214c451940358056021c014809b007a10ec26186490c8a1c6c3158343000e0204056803503be48c410c8580815b00a421d84c30c8a1294318862b043233fc16e8ac6813700ac043803d0876130c003808700520b3413d807f0136021c014862b0981026e3a1803506da49940ee81e10946016c155809b1b0208142ac859d0d09016e0148deb093100f6015805b0079027e31580ad00b9009e0138d810555016e3158437010e19e40148c77098e19fc02d842507c20f9c00186ed01f2392c77584fb1465024e128844a807b00ac01e8087810e001a01ec02b086e027c01e82a90de611ba01ec0930056027c003862b005231dc2fb802b086e018413d8085007a0a9c0d684930dda074a01ec5f7055600f424983de807b1c6c01e829509be34c2049c029005610dc04f82cd01b20f840fa8e4b01f247d43fa82ab01260dfa166c62b079e1b8c37584b081b300ac003802b0c56027c1668029086e018404280d901260c8c69f81d2859b09ec00341178dca0b3204fc02b022e09ec3158085010e00a404f82a5079e1b8c375837d0961027e0158117010e0214264827b0c560e24153837d058a027c1f091c286fb17dc0d68080813f0a9c0158117010e00a413d862b058a024c241837d013e1d0c1bc4483a9fa17ec68787430ec5024e01580870052021413d862b084a024c26380c124ca12ba1c4c02b022e021c0148085099209ec030862b05560e24a3a80d887131c6c0408c77052a19cc01e40d9855600a431580d92412009c191c6e10dd20c8c1aa94fc81b30aac21293690712120c8fa80d907620a6c3b444c9886e00aa1ccc11b073204fa260c05506f10b0e2e28ef90ebd06b616282c302661c6c26f4089811213ba000c1ad000112fe1e681ce872b161468b4393872614d451b439394560efc5084185942629445258a2d149251bc09b81850e5e0efca5642978cca55fc1c98afc85230a5c14842f58bc60e5417a83a88927124c32544b9832a065c7b1448380e21c640518482896f000c430814c896318241bc42dd86062eca04dd36905561da416e809a895f00a41bc85c9070e19bc1a0425d800609744308dd285bb30f438c409b8136128a015c02b05ba0f3c17283cf07c2101a256c4db17a104f681a83c302790b0e17782c2895712ac54b41918e423bfc0d08277032112ae559857f154d124613b826b1e410b76038802b07c20b742e6840685bb01c401583e1080e110c015807107c2130c21f82dd0922142426344a9a4120aaa017cf7d1f9600bc7da409f813e0c8a1e1d1371f8a03a47a843938a6614fc57a40e581ca2f22138c2711e1a0c3c796433b82e6360454041b98bae3b441e1402b80561874317839300560a9c21f81b90c2a1874112805d06fd06e601591f700560a04112833300560e4c14082a7021e12f45cf81b90c3a089419d843f07df0fbc749433b80560e4c14082a7021e12f45cf81b90c2a0cea0dcc2a70502185430e8225046e08e40dc449f85020dc4749449b97822f845fd8e11148d125e1ba837d00ad0e4e01591f70886130c1c9843f05ba108c015822509d616021c9c02b044a18741c9416f89d235348ef847d094500ae01582a900e205bc24d8281092d126e015816f055201c411580ab080d125e1ba83e5080f13a46a6840705650d4e90f95a1023e0484083433b8dca17ac342416f82de00aa199c22b015618ac199416f8c560aa4038843f02de0a041bf837507ca01720b7c43f088618ac154807102de2e3c02a8e9286670d4c275407b8aa60cec03d416f87ce18ac154807102de146a031c06306661302064c0c9092d03e62dc80f8892f0f2c2eb8132892b3dac4308f8a86b320541ac448f846e0a02246c5a30a5511be23792e1226d11be61f8f8b08de3e3a1b0c3610b5511ee3fd858088572d3c3fb868b06f10cd60f785b0837f07a40f081be805710ac01582b282230a041bf402b8a9e0a0411580ab08560b94088854f050210ac1bc822b01560cd401544699a9a093a233d0d30ce10e560f3839506810e7e1cf844288c316fc22fc2ef23f9112e4309068889341b489d82711e69027604e8d9a873f0e7c21f4415a4e61a0a1aec32f06620d74193811a880f1d64341440587c20f8c0ed440198c20eb41dd8b1a87230ed41d68cba83b70e445c381da87ff4744916851485631c0429a82b087f7478c1f7ca5d257d0fa681388611fad03e607c8a8b09524a921d9c3ef06810ec606c8550873f099c5c7813e873b469c43090aa87270b7410c438f8e2e1bfa1c0c8610f150dae5c28e8e86cb148426342b7856e149a0afc00b1b3d0296052815e86c335346e682a086bb046c1ce815a86b30e1c1a04191a07606447e5409f8e2a027a1abc3e904950d3e390834ba11e21848c743498b2e16545b8434798fe32cc1d68c8e820304041dd83ad193d01ee2a9807a85d31c2c1744345a422160219dc57d0b2e2e9a190c4b91a31007e2bf8321154e337400f8d12866f06042b54321876215fc64b4311976215fc5d342dd8886)) (q (ReplayFast.packedGroup 6 0x4cf40ee81df01ee2c7c15b94fd0a1a48d405cc323017244da0bcc49f089905a61e181c681eb00d431480290cbe197407a8169085e075c21b828082d351d431b40f58976197432f84a5006a0d0c3148029045609ec055831f095218dc20786a50d5a02c41b985b7047217fc11f843f0d665374283850d082e1c940bc8641038e070c05381fb02d212640c181b3199203d462d41b38abe160c65e41838b1e07b407a8577198505a63ba821f02d23c4c18a8f2082d300e4030816905a60eec62d4169964a329465e8169206101865128a7f19f62aca01cc75b0072018457f8535189d05e654d83230eea1134116821b153601845bd8cba81930b4c56540618eb632ec1698540806b00d440b80c90d121a1c3a2866b02f20182064c0290c5200d440b83850a22018432f865d097612a403186ad085e0c04064935f02860cdc1ba800728be017c1398579087e0d64000877e81930c0440b851109da5684003945f0af22c5c2db80e10d9a15ac11780c881c3001c19181851cd20e0412f406383061a0a01ac6290052018c9af80350d121a1c66287b903921d14335866f002203840c8866126c618f42fe8109a4225312070c7b9260232340c88440817f32d46648c6905c617d4a17403994ce2a145488aad154a50bc39e844728821f2201ac0290c52018c9af837f0e8a19ec24084bb0d5a1804320842f000e517c1ba85b70212118c2ed8035086610b401c81c71686145469f83b280734d7c1ba80290c5219ec356859f0d9e06e405b81b3017e038401c41b9855600741cd8340821317fc1968245087e141c286841707b611940e34063800e018c2d686870cde19ac3448745198a06443309363088618f411991bf162e08140fc856902110646343866b0d121d140bcc65d0c7209cca2e4063800e018a064c1db01de0d3a031c62905621d14014867b090212ec25484a50c0210bc356945f019210cc283850d082e075ca6e817906de0d7c196824503b2085c1ab881500c505e63a286ad027e1acc352837526ba07ec0ee856b00be0c8c9508775048e38340bc81ff0eb61c020bcc44903220e4c51c40c985621d1401486010d5a517c09f86290cf6120425d84a9094a10bc2f786a509da0d0c21f85ff08522c5c1d0836f019214540dc86cd03b605e41a740c98ae616ac36681db08d6084c14f82a70192119c3c0429f971a218414f43a189da19341ba935d03ba0fec1ff80f3142e0e841918185054e39a4785854704bd0fee2d586cd01e50ac631480290d062d3c334818308820dfc1bd935d267a077c31e83fb0681060e335865f0cba0b84304877a81df1be40778b7082f31be438040f381e60ac4256406387c600a40318579048a060c0bc4323864650345d88583174d12a692184a8811f023c52c40f581ea380a224c449294612be134827701d23dfa255cb3d02f502862b684510ad202846ce845c893312642558aa683db15dc0f644ab8b062aca251c4a7096a2a1a1f7d33d088218fc1f7440587ca10146358e80841f0a0411580ab050a083c1bc449f896a0c9224ec0eb06490ae68a5919b23260ae486b42e7ab3a05dc10685c3105e20cc4258771104e333464282e7259d0f3e2bc828081df164460b402f81de00ba06bd49105a6035a107d245041d0a46075829103b61134a1f940c878702fc05b817d004a13641ed40eb87860f3c07544998b1e15dc55642bf82be518c35a419d855650e470f4109833a042409e426f857e169a04fc3e100521ab41638407013e099c2f084c326c5006e22e801b2ab909b61368f5504de3c82212c44f0d610c1e847914b060e45921b0cdfd06c10c8621285e885e7143437682b2803f15fc190801f19790a5617982948927040429d8400819b069406643658cfa1b7c3728364882b10540ed43218aea162c190404d83d6013202dce0d00b50c8e2c883228823005c281435f8c8e1042054c35f01510abe2a582ae86031a7c1804483844e13121d6c2250b690c460f7874c809b077402641f3875a07ca084c84702120c42225cc0f0af630521fcc4d10de9065e2f193fc832b4a842a140a583ce07bc05241938326065c0ca8f5c84bf097c7da43dd82860504012419d833a1eaa0c9d00d22ca064c7cc43cf81e203bc783433d834a0cf21e5c27b08850bfe25a8e8685fb0bfc17e812b25210e9e2eb869d29d10bbe17783dd23f90e6614e947b23ad0e560bb84b52b390e2612a8b6e80c310ec2218061255d0d261a4869286fb001c04841b1836241f219dc5e3074d0cd67dd8fcb1efa16bc783432b87c210cc261833b0c921352191c59b07290c06214852285eb10d424f42dd879647f46d3833485af0cac1ea40c199d647f42ae80c0859b0dc414082c12a550b260f486dd09390b1621c8280852b471c0124037855603046f591c7060100c614a8031006e3de214acfd700663d8a0cec4b9033903ae79a80eb1f2108ee2198d2883b3107c2b5824503b1087e10f913a82434b6409041f783ee12aa10fcf3520da16bc89641bd886613f20a2c3f9049d04860a283d502421b2a0d6c22b01560aacad08141037904a60558e43043e393a08fc02909d2373409480f8807b047c0a0803c82470a9417a83d4806b0b1416482a7037d00ae0d6843b0056048c01a84e91a9a021c01484c30d0e1d640fa816e824700d441b40a38556081405181230a89) (q (ReplayFast.packedGroup 6 0xff40ee81e107d619f433686690a1246fc20c856d06561924020807b01f204f202dc6df0c5616f4316802b0dca016c02a85c905b64efc07a837f0582055c1fe405b8dbe18ac2de837a803f00043158029003e00740148001003e0174040827f06ca016a040c001003e017437286df00fb0a1413f807f0a42093a02ec001003e465c3168029028e017440b861e80bb1b7c372862d0486001c04891970c561bb401b85c9073d00de635905f222e443427d8860803f000437286df0c5618b43768029068600ac40b801f0d4a19fc33c809f066646fc20c80f5038e002c02082871b660a0458b849b0bc2017422d8375028e34a4a09821f034200d62be8b68803f0004316802b0c5600a400f803506f20154040803700b71a143368344806f0004315802900aa205c316821906ca191416280f920d2447418a8ffa806b007c1b6801f00020f84316802b0dca1b7c3158029006a072420c813f0012021467b403580520004316862b07c21b941fe81df03c2077493286ed09da08641b2867d0a0e045c95582c50bd212a407c8035054e067406c8790806b0364301401f86fe00a4000862b06f6172402a83e5000e18b401586e507fa077c00f84190d0a4efc0048328803f0004315862d0052086408b86450b6500762278d2c801f46048b684f522fd0036880910b061a3fca000c001006a0074014800f28f6057c0f280371b9a11fc06e8109050a09fc93c923d240201fc042800d028a03ec14d80950d0e19bc02d830703ee450c044801f00f9025608e826f023a19ec230851303d207bc93c8408806f00040af8035050a02140078109003a00a427482b307d60eb417780df195e130ca7e400f801e000401a801d04fe00dc11e84e905660eb40d64037850a01fc234827e801f00741598035000200dc06e8029003a105c2748d4d0c5e20dc1d681e5050a09fc03f8435049e047c00787b3016e025414a9206816f4074846831322c502560808c390da100de00e82b309da00041288035003a00a42748d4d0c5e20dc1d681e528d60aac142827f014e01bc04286230d321ecc3948037016e065c2a28369070e477465785150a92030c04a8c5708d502562b98101012a0bfc20083910776041204ac10105da10041c8853514dd00de41b862f0f6613a46a683ad0556373401486a71bd600dc04a921506c20e32011c6990679000600e82b300020074011850d082e144c2748d4d08fa0eb406082aa8047001c0af80010cf600746a683ad0b9d000601a801d00021a2434381e50cde0e9c0a381712216417c18591008003001c01a801d09da008c289814d008620dc0f2814704ba000421f4023806a00742748d4d106e0eb40f282ab014e008a0afc01d106d053600e8778821308e413f40f5a37e0aaa011c0070122008a078c4e91a9a0eb429c4023800e051c0e68ae915a62b64509802315c9037621c828481630374213816e806b0074014802b006a0aca02dc493068d00d623f8dcd0a1a144c6a68407083e0f840f581e307c61074078401d803a00d4314802909e61a22013c3030491007601380290c52007420b85070a1a00d427986830cd602845a788170fa20a1421c8435194202c402d8395228502c603f80f5038d016e191916502f24602013c0290c52007420b85070a1a00d427986830cd6028440b80290c5213cc3418669000e024401381c7168602dc1d140278fa20a740038683080a016c0c282e1054e06a200ec0350c5200a40588109010a13cc341866d0cd6007428880a104fe08ac05582e108760004013405b864610548b2401d806a00a4314810909e61a0c3348b4f258e0944058808500fe13b4a90827f045602ac170805b087618a464d814d055600740df8d8119464a24a7e414d854e02dc1e186730266093a02dc6830cda2d3c96380350fa218a401485ab03a6285c254805b03b611540d883990ed104260148035000e02c60bd822b015600f420782e1088500f62ff843e806b00a40588385102e00f43a280f7006a33a4221843b0c7618043738c91184100d601a803d0e8a03dc35280b1102e0e1412886290c9a0424343814902be18e4335845d000635ec2d28655035e1474424821d0299042632e803d0162205c1c280350c5200a42178301079e028e21b827b03ad00fe10d87e7197500f60588817070a00d431480290d121a0c9638b4f0cd20584221843b03060f2c1bc803f02120f9401e83b12512000405141618d0619ac32f865d05c21824a3940f183b60c8c75240b1806a0944314802901e20584356874501620dcc07b8687198a1ee4335866f002205a467493630e463a4c254828105ea01fc042827929fa00340f381df0d6a16941d292ad03b60c8c8c7834b09fe40820b4c6870cd61ee466280f70c52197431c831f064e08ac25482c5054216943b7416181e21a2207acb4302fa02dc098854481e300a407a80f10c0233a2078c03501ea18a434192c70cda060ca7680290c5200d407a8e61167e1a0c963818302c21434336841701422d3c0b480f106462d0c21540f1882e143427686830cda2d3c014837908560d645a181db064a0ae48cc911f086a03c47a541698cda09ec220806b00520de40b48325041e0a420b0c6830cda2d3c963844308760f2c042842b06f20e1c0ef81ef02c2056408492ad078a115494441838cda00a49ae935f0e92) (ReplayFast.packedGroup 6 0x13b412882a900aa01740178499052e016c237402f873a0c94017846e80bb326c937405b85a6007a02ac005001e00041548037054a00541ea827b241e13b412881bb00b60c9414b84b515960b4c02a849480b709ec128804b07d20a5c0209058801f00dc1bc8005002a00a42478281065a08f42078d3d00020aa4152805b078e190c007405b80020aa41ea8c9b0886016c28986fd093a126414b801f08e60b4c7c28f59061e3daa02dc3d51936144c37e849d09320a5c00f82d3018901064309150806f005427680050c52094400082a900520f841e6874907e64cf407b84810c7e2c7c01b808504f6183c0208ca127e62d3c24a804b00ab11c417b404b81264492020c001000a1d2407b83cd002a4cf40148629006e021403f8b1f0902398459c87070cda114405c40378e9203dc1f78280803f2b2c2c78cba802b197432f801506f20f9431b40158cba197c1f086368023128c54b4005800e00dc00f800100220f1c1e983cd000a024400a82a9054a00a42748d4d0566477c220844308fe0bcc20b833701b601040668171035100de00f800100220f4c1e680050122005415482a5005213a46a682b323be03c426181470162092c01b804b02e21a64188833e80973e1c888846d222d01065288a411426290c24c86b719f500de1d585730612073456c8a1315ca37fc571401f800200441e98036802300043778001003e00140488015055200a42748d4d0886477c23f82f3083e004200fc0010dde00dc002800101220054154802909d2353402082b323be03c400f8147102e144473440419a9a13a415480290e8e130c92081dd03c20acc8ef836108fa121c27681bd01c100de00a8836803f03c40a381cd15b22ba45098abb1cfa2b9200ac007000a024400a8629005213cc00083c7079a18a4316800505520eac014926f053a19ac01b81a9003d00de252865f0cba182414e87870d8a434c2c78d1a802b18a4002802909e6000401b8e61000a001c04886290c5a0aa4152802924de1a245a7866d0882005459e86fd082e05fc050812f0352061201bc0010c5218b400280290cbe1974279926f0c6e19a41f081e303ea07c405640278cba197c21285a8802b12ac21e40138a1a101c0f581c0801b13fc2788dc0800b0004377800508fa18bc30c87b70019004619180eb0309003641b8005801a00040148629000a1d1400983cd002a398433080110c76180420c80090496001c58b8496802b000400983cd06ea0f94014800d0c52001422787450d4a18b41a182a907561974219823b04e606d4359866b102e11fc31c875908c61904276850d082e0d7c12281c107b600940fd808b0f1a001c7858015004e00dc145827120ba41948358fcf1e2e088408c8667154500de16c82cf1976163c61b4027804e0a2c138906520d63dac7e780731e2d009e0478027006e3d3c28c8f52806f09a47ee90b11efe01cc850402784d609dc0d54013800a1d1400680010052004c3308601000e18a473080110e8a198431d84190012092c58b8eab0c7a18b415485ad03f20d2409e4013805200343148005089e1d14352862d0002001c15482a5094a1974219881708fe064422b84ed0a1a105ca2f842f0cf604fc0eb801307aa0dd4366839706be0c8c10f8015041606143818701292e1e02009c7450052113c09f84570d4a0f041b783f306a2017c01b80f30c1a159c00380150026009c14582711ed611b48334027895e009a01bd2d503d20b72013cf0b0c1a091c2b3804b004e09ac3cc87931e763c2414c8f52804f3c742368f008027004c2cd85911565005610f849122b9004e51c858f1479003e2d5832309390016316868906fe1d240008005001e0dec31480070052009c99e84810c7a18ec69e84411672004c00a806900ca117417c818c804f00a4314862d00c5007e50987b5149d003e31685ad0a1a00360038443001a00ac3168190801b00ac314862d0002001c1a182a9075600a4276800d0e8a1804227844328be10fc25284bb085e0b842db85ff08521acc58b801f001e0f3438080270e05003e0038b17087e003c1ea86cd00ce0382007c3c1001d007e2db802b0c5218b46fe8421003e0f1c2cf805e803f16ac16b8ee1001f0dbc079400d805600a4314862d000e018c22140018052000431586df0dca007c1f3805b006a003401b86850a12003c07a84190582010413e400f8052016c000862b0dbe1b9400f8035232e00341cc83e7006e1a1428486490cda094431686ed098603e400784e0806f18ac0848218801b00a4000862b0dbe1b9400f800d006b132c22781d4801b001c000805b003e18ac014805d001a015434286490cde05fc90a82c1257e03d421f400d800e0004316801f07ce017402d91970dda00a463586850bae19b433785090c920dac20f8037102e46fc048800d038e04e40448193006900de00086ed0052001c36f86e50c5a007c1f3805d00b6465c63586850bae19b4284864906d6107c3378081049a096c01b8139011215f45248c0d05be2f92044d165210a0c2c8a2400f898603e400740818d0a19bc3368c6b000e002400a814b012200dc09c812d1fb644f4185813b2001017600f83e7000218b40148365022e1814220405b800218b401586df003e18ac2de802900b601741bc82db046e4efc23d405d8002205c00f83e70dca1b7c31686ed24ca)))) (q (q (ReplayFast.packedGroup 6 0x360438c8b3b0ab1007e120829d005e18b4003800501c6043c02b843316761b7c00f856f071d015e59d80ca80ab17cc18c87970ea61e548f785ed04a63bf4741886e809f14640279559058601d2029c03900550136043800480970efc1dd8b62808f0724696402f800a021c00280bd07a61bb4017404187a6001405e80410a1e04d40e784391d21010600280bd07a606fc24694611d9d000600080bd010e00ba01fc25106f900e600b800480630d7415a4025a60e001c0874021804a08540188007007e042c0ae922b019e03442418151024a00843a0898880432ed40108031008200e402b404180620fd40a483e1002e0b1a01fc031000e009410a83e1036e05240c780ff0a26110a018c215007e00f4012821507c200fc0b2814b0062063a01fc071004a085406780d101a60fc4241812507fa1d1c1bd8741176900f60038112807700ec39c94468077304c3998c14806301c40184039800e009410a8141006206dc0864031800e009410a83e1007205041bd83f10e8e042c01883fc804b011c01240398282050c10a83e107e2042c02680b30b1900de1f083e518d500c60db8352805f084474881c480530cb415a4027802e4a52012c0170055008e25e94c2803f42147a1917711b6461200dc44b16dd0056111806b0049004e038833a802309b4382400f87b20572006c2670545001600086ef000a000415482a50052003c006801100260a149f8807f010a49e491e80fb19d237342e3801523fa078407d8029102e047c2ab8323230242ac1899034802b0004002800d00264fc4008800f247a33a46e68285010a03ec03f827f0552353408f824f18e234a462b860280270014007802900020034008801b05520acc00a881703c60f8c009851680373ff467482f50c024d8a008c00d001e001401480dd058a08ac05580150c5218e42178239001e0004006800501ba0dcc162822b015600543a28029033e197409f86b3055210e440b86390a1a13b423f843329ba12ec314864d06e20d0c25284130d4a09441d5801108b6006c1a6809d088a06240b18289023607ec785801f00460a2c28e88431092204c3ce8eef00a5008e0118027049229945594027986e320c6348cb5194a54b40e89302804717042c7803f19761f8c3b9880308f2008c0748827185e309c0f98c4e804729d453381f31549007e23b87fd100a200440387e510ce00fc17186a2802b00a420340118002001400682c5045602ac00780dd06e20dcc1a184330872129435282a9075600a4314819f0e8a12ec32e863929ba11fc09f842f082e1434359823f0e4a017c1e38a9b0646087c19a8039017e018405782d316e90036002800f00020a94006802b09d2353423e8285010a004421d801509c604cc22f81ef15e632bc66240158022003c006862f000a0004015827f050a02146e68d4d04a20aa415280290c4631c4159801509da122c1ef86131b9232dc189835b05fe0fa2008c00f001a18bc0028001005609fc142808500fe37346a682a9054a00a400880150a72093a00acc7100464d640904011801a0004152853900020a94154800504a2003c006802b1a9a373413f862f0c220a1421b82b309da004400a8e63092a0c4c3b640118d4a1b5c00a82ad00221cc401d83d7045100563118c711a52315a008c7950f2e1e9c3a98011022a0a3c0468f9e802343d4879946921ed003600780290c5213cc0008005001e1d1407b8029033e1934352825105520a941d5834306e600347fe8ce9088612041e5843b0c621c8c31d8601010a19bc20d827929fa0afc0f380a524ea11141a683d50d5615cc008801505ee11c424a84ff1eb10056025912509fe3fea008c01501ae004401384a70a76287200ac031002a007c0138785159a0b8c434886b101e1f942448663280a3292013c0610d522aca00fc5d10a76286c5958b0d041a1adc3ad401587d2010484b904b215a17cc2e9400d800a0dcc1a187450c52094400082a9075600a4252865d002a103c21782e10cda0c7418280030bbe11d4869801f001a13c476b8ef0803f0f9c4308a970636310a00ac0a3007a0a02007c8370d1200a400080050c52003c00a8027005e13b47308285010a01fc12882a9054a4b1c93783850a260c2421d845100ba04cc192829701ce11bc1ca82d3003e0e72013c029000200140078015004e3984142808500fe09fc31482a9054a4b1c9378b4f0cda00dc21a86fd08a2016c1ca91d707ee0ce458f805480b719b49638525163e016c0be8c0102621a440a2405b87aa0c8c93a8187059201da01bc4ed050a0214037827f04a200a421d95210ae600dc1e38c9b00ba04cc95f8325052e03dc394805b02ee0e541fb82e70a660b4c1b18b2080b7016c270405d8846328c22c80a480b704cc19282970a4a12d4064403784020f52013cb4f004d00be14283cd0576009e7308de70e924cf40ef863f0d2201f200ac029000a0004007827f0c5208ac013400f8d12003c01b837900020a94002827b005200bc1e88085055218f400a8b3f0c76048c64d8c65034a10aa017c001054a0014007827b006e0de400a8e61167e18a4014805b005e2d3ca6d405b87f24842017c001006e0f5400a8005054a003c13d808506f22cfc1548029005e10d42318c9b085601560f781a509423a3a017cb4f000200dc1ea8015000a0a94007827b241e) (q (ReplayFast.packedGroup 6 0x293a00fc01b000e005c01183c1003630740038b6f003e0efc01640258036001c0128a4f002e008c1e08560804b2b9c00d8c1d000e0e2200dc00716de18b460c80250792009c093802900562fac0178cf300360ee4972402f8c5a009c60c8a4f000e03945b7402b804e293c012862d1832001c5b792a101c900a60ca8a82804f009c2e68beb0c5a3064003854d16dd009e2e6829c804b2f6c316802517d61734527800716de05d401d872a804b001c5b781750c5a00ec60c83af0966164400f8202800f00940178c1d000e009c5f58ae70152066a013c007007230640178c1d006e293c106802700b22f22003c039000e00dc2a18027805e30749508bdb076a1adc0128ae70412163c9e2400798322fac54182d51792001c00c4025804a12d45274025802e12cc60c402398322dbc5f58c1d182a2b9c1de84b306b6055200fcae7026e2dba00ec087097a0092008c0170001003e34c86b8801b00cc00b93f309c9002e02f800d1821000e0d18c170b2a2fe2000c02700560074002800305ca13a4043807300460004154803502ba002c02183c70c163a146b480cf013a01441ee828502e23aac065400b8002000c01583d5000a021c154815d006a0eac01386a5003a353417284e9001201cc01184a5247a49e41428091003e53ec22983a900520c8c0058af3001e10cc21883170a29003e007835b0e05002e76880ed24590006013802b003a00140018d4d05ca13a400480870046000491e8285003e18bc8ef800b0646479473b8403070a076c8ee81e700de44f2005c011001600a48b2816d1e9500ae00e80050006218c41b4027800620da00ec003106e000c018400f843e020c13a90d30a6a009c38182d11869000e00186ef0079000e00e802b086618ac00285cd010e000c37780470cfe01c41bc868b00da0564007401d8dde007401ec071008218ac00280770012021c039815d01ea10fc01e84c70cda018c334852702650106315800500ee00240438073016a02ec8df804b007a131c0318669008204ca00ec0710c5600140438049086618ac00e80470a0e0a0c02b80788093086401ec08700ee1b7c02640238dda00f401185110b5900f601e8023000a12f400480870092013c03886ed1b9a11f42d58d4d0b5a39dc276850d0a0a0a840f48087087e002407182850466098402e82cb0eee00a40b5802c809f1bcc17284e91a9a477c37980230b5616b40278005010e00d4a0a404f8c3218ba024c5cd0ac2085492085ab05ca0aa401a87092452027417885cb009100f6011802b0a1a1a0201ac2a91d21008e0028211010e00bc05e84e91a9a00d4085815d01a201846fe8af3004500d60178836806318bc30c847d009d00a600b805515d22aec041875d15c5009691a87550881007e00492ec801b163c60540038006077c0ee86ef0cde089c37286df00120bf4198800d003e0094081844080071bbc00b866f044e00a437286df001200c403380030662003401a803d003e009407e8440803f016c00f4035865a002411381e90256019401a8e9100da0f6201ac40d000d00a601a80d3005100c6113840b01aa00c203dc087088501e61308bb4809b013421f40778dca197c3174075804a0012039c4bd000901be0b880510539012e8df843e8007000c02540578006015a018c00300610036001800c80d3000c08b40678006072a032c00302b5018e00185ea80b7000c083404f800616da026c00306a9010e0018264807b000c08d4037879a02f42b0800700421682019c251000e2c5a016c005003e000c00280e3010e3c440199017237e3fd47e882690176005c03880fb0a0e407c01690190866045c80e8dcd2a3900b6016804e80673fd47e88269082617b4029807902da4032001c04d015608ac021800308720a04a2f4003806e000c055822b07ce0f8401e80390502021c65b80332385010e055822b008609fc01ec1f503c600f4002404383320134055822b03e21c4438f827f08661ac413140378072000c02680ab045607c438f83e707c200dc14093f3010e14a404d40378072000c02683e707c2051c00391bf0c2900ce02681f107ce0f843968c388007000c6d28dd328b20c3c71a40039ba6010c001805b1aee00cc72b8eef0f2a1d3c01b8e37009a02ac11583e507c2018c1bb93f30251016e0558e57000635dc352805a806f0d0c01b404d80ca013430a800480cb029c001823080c7141ca5f4055802e2b92025c1e703be07bc063832f25220bea020c5dd0081011e11183648013005c00440418bca19ca00fc01700120aaa005c04b17da0ee45b84009810e002401f8285054e3a440ae82a50c3a0894317800b0cfe19f41b2801f006b034c157400b801200fc14281530c3a18bc112804680130a9c748815d0c2a043c30e82250056104459d862f00821b7c3728055083212f421980090016366c175856f00f6160429785b7006a087c16684d680ab19fc1b281108087094433b40378e220f9438f83e11ca5000e02180370006517c74a8ddb0156352c71b8055071500de001945f28d600da021c0070007205c053825100c6000c25b84fb09e2010c70094631de1018e2768513096d0186286868680bf15dc2c18c1680bb017478c908720fe0af4821405d87ae218479f886f219d00c612b803080b700cc12c829280af0ba4291401f80e2069c155862d003e) (ReplayFast.packedGroup 3 0x13946098be70e762b8c0c58189162a0fb43f1880f003e36a422292092a724c0c9768bc48043021c33f800715c61b0425e801f271615b200fc4cf2a15006e5b580158b22162433f8c04801f021c14284430882043c0488045016a0054649800f1769005603585ff002a006c32d84308037088c04380d5097a006c220844300d6011400f920102e6026431393f123c608d41c1401f810e12f422082851919006e2eb8320800f30540108c190966001c5b7801b183a007c9bc8bda8043001c5b7801f17b605d400d8c1d076e1cbc00b8097149d007e00d8007004a009c00b801f0042008a013cae7003630740038b6f04aa))) (q (ReplayFast.packedGroup 2 0x1e00b8031106d000e00380030016005449e8701099e33541808484802b002c00180070ae6163c0c084bf010e005c6098ae3126606045f38015040e00742728bef0c662b2400c8274802b0eac0e7400781de006c00a8573071e165c5fc80050b9a2b8c0fe867f000e0d9c0108023003e053a011cbef002e) (q (ReplayFast.packedGroup 1 0x4e2c220850d017a01a40078285007e353427491e30006004c005800d0519002e00b8dcd02cd001e0438009002e001c377807100a6000407a80690881) (ReplayFast.packedGroup 0 0xa004403d80170002001c0438009264601c42b080f500ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35417 : (runProg 6 (evenMask 217) (s35417,get4 s35417 0) p35417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  intro h26 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,Z7095,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R Z4718 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1659,Z5298,Z1659,Z1659⟩,⟨(R Z2645 u116 116),Z6242,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z179,(R Z3974 u76 76),(R Z7230 u82 82),Z179⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4856,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1978,Z5658,Z1978,Z1978⟩,⟨(R u122 (R Z3012 u114 114) 122),Z6450,(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩⟩,⟨⟨Z386,Z4148,(R Z7489 u88 88),Z386⟩,⟨(R Z1286 u90 90),(R Z4980 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2154,Z5852,Z2154,Z2154⟩,⟨(R u63 Z3239 63),(R Z6714 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4470,Z7669,(R u79 Z648 79)⟩,⟨Z1447,Z5131,Z1447,Z1447⟩,⟨Z2355,Z6058,Z2355,Z2355⟩,⟨Z3452,(R Z6918 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7124,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4745 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),Z5436,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z6310,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4024,(R (R Z7262 u82 82) u116 116),(R u65 Z238 65)⟩,⟨Z1075,Z4891,Z1075,Z1075⟩,⟨Z2028,Z5705,Z2028,Z2028⟩,⟨(R u127 Z3062 127),Z6510,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4196,(R (R Z7519 u88 88) u116 116),(R u65 Z437 65)⟩,⟨Z1357,(R Z5006 u76 76),Z1357,Z1357⟩,⟨Z2230,Z5872,Z2230,Z2230⟩,⟨(R u127 Z3260 127),(R Z6760 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,Z4524,Z7741,Z696⟩,⟨Z1494,Z5178,Z1494,Z1494⟩,⟨Z2384,Z6108,Z2384,Z2384⟩,⟨Z3500,Z6975,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R Z7175 u82 82),(R u65 Z65 65)⟩,⟨Z960,Z4772,Z960,Z960⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5486,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u127 Z2846 127),(R Z6364 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4056 u76 76),(R Z7313 u88 88),(R Z295 u102 102)⟩,⟨Z1168,(R Z4910 u76 76),Z1168,Z1168⟩,⟨(R u100 Z2075 100),Z5745,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3153 127),Z6556,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z492,Z4322,Z7570,Z492⟩,⟨Z1393,(R Z5040 u76 76),Z1393,Z1393⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5972,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3292 127),Z6822,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z719,(R Z4634 u112 112),Z719,Z719⟩,⟨(R u86 Z1528 86),Z5215,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u44 Z2466 44),Z6146,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3569,Z7012,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R (R Z7204 u82 82) u88 88),(R u65 Z118 65)⟩,⟨Z978,Z4830,Z978,Z978⟩,⟨Z1923,Z5508,Z1923,Z1923⟩,⟨(R (R Z2910 u88 88) u116 116),Z6408,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z349,(R (R Z4106 u76 76) u112 112),(R Z7380 u116 116),Z349⟩,⟨(R Z1203 u22 22),(R Z4932 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2128,(R Z5833 u112 112),Z2128,Z2128⟩,⟨(R u118 Z3211 118),Z6615,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4426,Z7634,(R u79 Z557 79)⟩,⟨(R u26 Z1409 26),Z5058,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2338,Z6008,Z2338,Z2338⟩,⟨Z3352,Z6892,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R Z4680 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5261,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6194 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3617,Z7055,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,Z7101,(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4726,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5302,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2670 u36 36),Z6250,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z188 u76 76),Z3982,(R Z7238 u82 82),(R Z188 u76 76)⟩,⟨Z1037,Z4877,Z1037,Z1037⟩,⟨Z2002,(R Z5683 u112 112),Z2002,Z2002⟩,⟨(R u122 (R (R Z3017 u90 90) u114 114) 122),Z6458,(R u122 (R (R Z3017 u90 90) u114 114) 122),(R u122 (R (R Z3017 u90 90) u114 114) 122)⟩⟩,⟨⟨Z397,Z4168,(R (R Z7498 u88 88) u116 116),Z397⟩,⟨(R u26 Z1291 26),(R Z4988 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2171,(R Z5857 u112 112),Z2171,Z2171⟩,⟨(R u127 Z3248 127),(R Z6728 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4486,Z7689,(R u79 Z659 79)⟩,⟨Z1467,(R Z5144 u112 112),Z1467,Z1467⟩,⟨(R u38 Z2359 38),Z6066,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3458,(R Z6948 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7131,(R u1 Z36 1)⟩,⟨(R Z887 u22 22),(R Z4749 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u100 Z1799 100),Z5447,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6320,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨Z249,Z4032,(R (R Z7269 u82 82) u116 116),Z249⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4895,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u38 Z2033 38),Z5730,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u44 Z3088 44),Z6520,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4212,(R (R Z7528 u88 88) u116 116),(R u65 Z447 65)⟩,⟨Z1366,(R Z5010 u76 76),Z1366,Z1366⟩,⟨(R Z2240 u108 108),Z5906,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3264,Z6767,Z3264,Z3264⟩⟩,⟨⟨Z705,Z4534,(R Z7751 u116 116),Z705⟩,⟨Z1499,Z5185,Z1499,Z1499⟩,⟨(R Z2397 u112 112),Z6118,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3519,Z6983,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3800,(R Z7180 u82 82),(R Z87 u82 82)⟩,⟨Z965,Z4779,Z965,Z965⟩,⟨(R u38 Z1874 38),(R Z5495 u112 112),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2852 127),(R Z6372 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4072 u76 76),Z7325,(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),(R Z4916 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2105,(R Z5749 u112 112),Z2105,Z2105⟩,⟨(R u127 Z3164 127),Z6572,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4348,Z7581,(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),(R Z5044 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2300,Z5980,Z2300,Z2300⟩,⟨(R u127 Z3299 127),Z6832,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z723,Z4644,Z723,Z723⟩,⟨(R u86 Z1535 86),Z5220,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2514 49),(R Z6158 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3578,Z7023,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R (R Z7208 u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z982,Z4838,Z982,Z982⟩,⟨(R u38 Z1929 38),(R Z5604 u112 112),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6414,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z365,(R Z4114 u76 76),(R Z7404 u88 88),Z365⟩,⟨Z1235,(R Z4936 u76 76),Z1235,Z1235⟩,⟨Z2134,Z5837,Z2134,Z2134⟩,⟨(R u118 Z3217 118),Z6632,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u44 Z580 44),Z4442,Z7643,(R u44 Z580 44)⟩,⟨Z1413,Z5068,Z1413,Z1413⟩,⟨Z2342,(R Z6020 u116 116),Z2342,Z2342⟩,⟨Z3372,(R Z6901 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z748 79),Z4688,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1606,Z5265,Z1606,Z1606⟩,⟨(R u49 Z2544 49),(R Z6200 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3632,(R Z7065 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,Z7111,(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R Z4733 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5306,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6260,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z4000,(R (R Z7245 u82 82) u116 116),(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),Z4882,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2009,(R Z5694 u112 112),Z2009,Z2009⟩,⟨(R u63 Z3037 63),Z6472,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4176 u112 112),(R Z7504 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1299 26),(R Z4996 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u122 Z2181 122),Z5862,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3252 127),Z6737,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z688,(R Z4500 u112 112),Z7697,Z688⟩,⟨Z1471,Z5166,Z1471,Z1471⟩,⟨(R u38 Z2363 38),Z6078,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3465,(R Z6955 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,Z7148,(R u1 Z40 1)⟩,⟨Z926,Z4757,Z926,Z926⟩,⟨Z1817,Z5456,Z1817,Z1817⟩,⟨Z2806,Z6336,Z2806,Z2806⟩⟩,⟨⟨(R Z268 u22 22),Z4040,(R (R Z7280 u82 82) u116 116),(R Z268 u22 22)⟩,⟨Z1132,(R Z4899 u112 112),Z1132,Z1132⟩,⟨Z2040,Z5736,Z2040,Z2040⟩,⟨(R (R Z3122 u108 108) u116 116),Z6538,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z455,Z4234,(R Z7542 u88 88),Z455⟩,⟨Z1371,(R (R Z5032 u76 76) u112 112),Z1371,Z1371⟩,⟨(R u44 Z2246 44),Z5954,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3268 63),(R Z6795 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z711,Z4542,Z7797,Z711⟩,⟨Z1504,(R Z5189 u112 112),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6128,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3540,Z6993,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R (R Z7185 u82 82) u116 116),(R u1 Z100 1)⟩,⟨Z970,Z4783,Z970,Z970⟩,⟨Z1885,(R Z5499 u112 112),Z1885,Z1885⟩,⟨Z2878,(R Z6380 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z331 79),(R Z4080 u76 76),Z7336,(R u79 Z331 79)⟩,⟨Z1189,(R Z4920 u76 76),Z1189,Z1189⟩,⟨Z2112,(R Z5819 u112 112),Z2112,Z2112⟩,⟨Z3177,Z6586,Z3177,Z3177⟩⟩,⟨⟨Z512,Z4358,Z7590,Z512⟩,⟨Z1401,(R Z5049 u76 76),Z1401,Z1401⟩,⟨Z2312,Z5990,Z2312,Z2312⟩,⟨Z3319,Z6865,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z731 15),Z4650,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1542,(R Z5243 u112 112),Z1542,Z1542⟩,⟨(R u49 Z2522 49),(R Z6174 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3593,(R Z7042 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z158,Z3882,(R Z7217 u82 82),Z158⟩,⟨Z986,(R Z4845 u112 112),Z986,Z986⟩,⟨(R u38 Z1937 38),(R Z5639 u112 112),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2953 113),Z6424,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z372,Z4122,Z7423,Z372⟩,⟨(R u26 Z1242 26),(R Z4958 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u44 Z2138 44),Z5841,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u122 Z3222 122),Z6658,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z618,(R Z4454 u112 112),Z7648,Z618⟩,⟨Z1429,Z5072,Z1429,Z1429⟩,⟨Z2347,(R Z6036 u82 82),Z2347,Z2347⟩,⟨Z3395,(R Z6906 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z752 79),Z4698,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1631,Z5289,Z1631,Z1631⟩,⟨(R u49 Z2597 49),(R Z6210 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3641,(R Z7082 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3704,Z7119,(R u65 Z27 65)⟩,⟨Z811,(R Z4739 u76 76),Z811,Z811⟩,⟨(R (R Z1763 u102 102) u114 114),Z5310,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6278,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z4008,(R Z7251 u82 82),(R u65 Z227 65)⟩,⟨(R u86 Z1057 86),Z4886,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2022,Z5700,Z2022,Z2022⟩,⟨(R u127 Z3051 127),Z6494,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4184,(R (R Z7509 u88 88) u116 116),(R u1 Z414 1)⟩,⟨Z1341,(R Z5000 u76 76),Z1341,Z1341⟩,⟨(R u44 Z2191 44),Z5867,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3256 127),(R Z6752 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,Z4508,Z7714,Z692⟩,⟨Z1483,Z5173,Z1483,Z1483⟩,⟨Z2367,(R Z6092 u116 116),Z2367,Z2367⟩,⟨Z3491,Z6971,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,Z7159,(R u1 Z44 1)⟩,⟨Z950,(R Z4764 u112 112),Z950,Z950⟩,⟨(R u100 Z1857 100),Z5461,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2834 127),(R Z6356 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,Z4048,(R Z7308 u88 88),Z284⟩,⟨Z1153,Z4903,Z1153,Z1153⟩,⟨Z2050,Z5741,Z2050,Z2050⟩,⟨(R u63 Z3138 63),Z6544,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z472,Z4244,(R (R Z7549 u88 88) u116 116),Z472⟩,⟨Z1388,(R Z5036 u76 76),Z1388,Z1388⟩,⟨(R u44 Z2254 44),(R Z5962 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3272 63),Z6811,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z715,Z4550,(R Z7812 u116 116),Z715⟩,⟨(R u26 Z1512 26),Z5209,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3547,Z7001,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R Z7195 u82 82),(R u1 Z104 1)⟩,⟨Z974,Z4807,Z974,Z974⟩,⟨(R Z1918 u102 102),(R Z5504 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2884,(R (R Z6392 u88 88) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z341 79),(R Z4098 u76 76),(R Z7350 u116 116),(R u79 Z341 79)⟩,⟨Z1199,(R Z4926 u76 76),Z1199,Z1199⟩,⟨Z2119,Z5825,Z2119,Z2119⟩,⟨(R Z3201 u54 54),Z6604,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z550 79),Z4366,Z7614,(R u79 Z550 79)⟩,⟨(R u26 Z1405 26),(R (R Z5053 u76 76) u112 112),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2326,Z5998,Z2326,Z2326⟩,⟨Z3325,(R Z6887 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z737 15),Z4668,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5254 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6184 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3613,(R Z7047 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3886,(R Z7221 u82 82),(R Z167 u36 36)⟩,⟨Z990,Z4852,Z990,Z990⟩,⟨(R (R u38 Z1947 38) u54 54),(R Z5649 u112 112),(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,⟨(R u122 Z2992 122),Z6435,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z378,Z4140,Z7437,Z378⟩,⟨Z1280,(R (R Z4962 u76 76) u112 112),Z1280,Z1280⟩,⟨Z2145,(R Z5847 u112 112),Z2145,Z2145⟩,⟨(R u63 Z3234 63),(R Z6664 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4462,Z7660,(R u15 Z634 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5100,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2351,(R Z6048 u88 88),Z2351,Z2351⟩,⟨Z3420,(R Z6910 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z757 79),(R Z4710 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1654 u88 88),(R Z5294 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2633 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3649,(R Z7087 u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,Z7096,(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R Z4720 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5299 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,Z6244,Z2665,Z2665⟩⟩,⟨⟨(R u100 Z180 100),(R Z3976 u76 76),(R Z7231 u82 82),(R u100 Z180 100)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4857,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1983,(R Z5659 u112 112),Z1983,Z1983⟩,⟨(R u122 (R (R Z3013 u90 90) u114 114) 122),Z6452,(R u122 (R (R Z3013 u90 90) u114 114) 122),(R u122 (R (R Z3013 u90 90) u114 114) 122)⟩⟩,⟨⟨Z390,Z4158,(R Z7490 u88 88),Z390⟩,⟨Z1287,(R Z4984 u76 76),Z1287,Z1287⟩,⟨Z2167,(R Z5853 u112 112),Z2167,Z2167⟩,⟨(R u63 Z3241 63),Z6719,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4472,(R Z7670 u116 116),(R u79 Z656 79)⟩,⟨Z1452,(R Z5134 u112 112),Z1452,Z1452⟩,⟨(R u38 Z2356 38),Z6060,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3454,(R Z6929 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7125 u116 116),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4746 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1796 100),(R Z5439 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),Z6312,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4026,(R Z7265 u82 82),(R u65 Z239 65)⟩,⟨(R u86 Z1110 86),Z4892,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2029,Z5707,Z2029,Z2029⟩,⟨(R u127 Z3063 127),Z6512,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4202,(R Z7523 u88 88),(R u65 Z440 65)⟩,⟨Z1362,(R Z5007 u76 76),Z1362,Z1362⟩,⟨(R Z2236 u108 108),Z5883,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3261 127),(R (R Z6761 u82 82) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,Z4528,Z7744,Z697⟩,⟨Z1495,(R Z5179 u112 112),Z1495,Z1495⟩,⟨Z2393,Z6110,Z2393,Z2393⟩,⟨Z3501,Z6976,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R Z7176 u82 82),(R u65 Z66 65)⟩,⟨Z961,Z4773,Z961,Z961⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5490 u112 112),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),(R Z6366 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,(R Z4062 u76 76),(R Z7316 u88 88),Z300⟩,⟨(R Z1176 u88 88),(R Z4913 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5746,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3154 127),(R Z6558 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z503,Z4326,Z7571,Z503⟩,⟨Z1394,(R Z5041 u76 76),Z1394,Z1394⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5974 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3294 127),Z6825,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z720,(R Z4636 u112 112),Z720,Z720⟩,⟨Z1529,Z5216,Z1529,Z1529⟩,⟨Z2478,Z6148,Z2478,Z2478⟩,⟨Z3572,(R Z7013 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R (R Z7205 u82 82) u88 88),(R u65 Z126 65)⟩,⟨Z979,(R Z4834 u112 112),Z979,Z979⟩,⟨(R u38 Z1925 38),Z5591,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2912,Z6410,Z2912,Z2912⟩⟩,⟨⟨Z353,(R (R Z4108 u76 76) u112 112),(R Z7385 u116 116),Z353⟩,⟨(R Z1204 u22 22),(R (R Z4933 u76 76) u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2130,(R Z5834 u112 112),Z2130,Z2130⟩,⟨(R u118 Z3212 118),Z6616,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R Z562 u76 76),Z4428,Z7636,(R Z562 u76 76)⟩,⟨(R u26 Z1410 26),Z5062,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2339,Z6014,Z2339,Z2339⟩,⟨Z3355,Z6894,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),Z4682,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5262,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6195 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3618,Z7057,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R Z7104 u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4728,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5303 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2671 u36 36),Z6252,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z194,Z3990,(R Z7240 u82 82),Z194⟩,⟨(R Z1044 u22 22),(R Z4879 u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2004,(R Z5689 u112 112),Z2004,Z2004⟩,⟨Z3018,Z6460,Z3018,Z3018⟩⟩,⟨⟨(R Z400 u88 88),Z4170,(R Z7501 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1293 26),(R Z4989 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u122 Z2172 122),(R Z5858 u112 112),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3249 127),(R Z6731 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4492,Z7690,(R u79 Z660 79)⟩,⟨Z1468,Z5145,Z1468,Z1468⟩,⟨Z2360,Z6068,Z2360,Z2360⟩,⟨Z3460,(R Z6949 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7137,(R u1 Z37 1)⟩,⟨Z917,(R Z4750 u76 76),Z917,Z917⟩,⟨(R u100 Z1800 100),(R Z5450 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6324,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4034 u112 112),(R Z7274 u82 82),(R u38 Z251 38)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4896,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u38 Z2034 38),Z5732,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u44 Z3091 44),(R Z6524 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4222,(R Z7532 u88 88),(R u65 Z449 65)⟩,⟨Z1367,(R Z5011 u76 76),Z1367,Z1367⟩,⟨Z2241,Z5911,Z2241,Z2241⟩,⟨(R u63 Z3265 63),(R Z6776 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,Z4536,(R Z7756 u116 116),Z706⟩,⟨Z1500,Z5186,Z1500,Z1500⟩,⟨(R (R Z2398 u102 102) u112 112),Z6122,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3524,Z6985,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7181 u82 82),Z88⟩,⟨Z966,(R Z4780 u112 112),Z966,Z966⟩,⟨(R u38 Z1875 38),Z5496,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2855,(R Z6374 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z318 15),(R Z4074 u76 76),(R Z7329 u116 116),(R u15 Z318 15)⟩,⟨Z1181,(R (R Z4917 u76 76) u112 112),Z1181,Z1181⟩,⟨Z2107,Z5750,Z2107,Z2107⟩,⟨(R u127 Z3165 127),Z6576,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4350,Z7584,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),(R Z5045 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2302,Z5982,Z2302,Z2302⟩,⟨(R Z3316 u112 112),Z6835,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z726 15),Z4646,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1536,Z5221,Z1536,Z1536⟩,⟨(R u49 Z2515 49),(R Z6160 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3579,(R Z7031 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R (R Z7209 u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z983,Z4841,Z983,Z983⟩,⟨(R u38 Z1931 38),Z5606,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6416,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z366,(R Z4116 u76 76),Z7412,Z366⟩,⟨(R u26 Z1236 26),(R Z4953 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2135,Z5838,Z2135,Z2135⟩,⟨(R u118 Z3218 118),Z6638,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u44 Z581 44),Z4448,Z7644,(R u44 Z581 44)⟩,⟨Z1414,(R Z5069 u112 112),Z1414,Z1414⟩,⟨Z2343,Z6030,Z2343,Z2343⟩,⟨Z3378,(R (R Z6903 u82 82) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),Z4692,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1627,Z5266,Z1627,Z1627⟩,⟨(R u49 Z2545 49),(R Z6202 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3633,Z7071,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,Z7112,(R u65 Z24 65)⟩,⟨(R u79 Z787 79),(R Z4734 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1712,(R Z5307 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2713 49),Z6264,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4002,(R Z7248 u82 82),(R u65 Z221 65)⟩,⟨(R u86 Z1051 86),Z4883,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2015,Z5696,Z2015,Z2015⟩,⟨(R u127 Z3045 127),Z6478,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4178,(R Z7505 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1302 26),(R Z4997 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u122 Z2182 122),(R Z5863 u112 112),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3253 127),Z6744,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,Z4502,Z7701,Z689⟩,⟨Z1478,(R Z5168 u112 112),Z1478,Z1478⟩,⟨Z2364,Z6080,Z2364,Z2364⟩,⟨Z3467,(R (R Z6956 u88 88) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R Z7149 u116 116),(R u1 Z41 1)⟩,⟨Z940,Z4760,Z940,Z940⟩,⟨(R u100 Z1845 100),Z5457,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2814 63),(R Z6340 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,Z4042,(R (R Z7287 u82 82) u116 116),Z275⟩,⟨Z1135,(R Z4900 u112 112),Z1135,Z1135⟩,⟨(R u38 Z2044 38),Z5737,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3124,Z6539,Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4238 u112 112),(R (R Z7543 u88 88) u116 116),Z459⟩,⟨Z1375,(R Z5033 u76 76),Z1375,Z1375⟩,⟨(R u44 Z2248 44),Z5956,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3269 63),(R Z6799 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z712,Z4544,Z7799,Z712⟩,⟨(R u26 Z1506 26),Z5190,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6130,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3542,Z6994,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3831,(R (R Z7188 u82 82) u88 88),(R u1 Z101 1)⟩,⟨Z971,Z4802,Z971,Z971⟩,⟨Z1911,Z5501,Z1911,Z1911⟩,⟨(R Z2880 u54 54),(R Z6386 u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4092 u76 76),(R Z7340 u116 116),(R u79 Z334 79)⟩,⟨Z1190,(R Z4922 u76 76),Z1190,Z1190⟩,⟨Z2113,Z5820,Z2113,Z2113⟩,⟨(R (R Z3198 u54 54) u58 58),Z6588,(R (R Z3198 u54 54) u58 58),(R (R Z3198 u54 54) u58 58)⟩⟩,⟨⟨(R u15 Z518 15),Z4360,Z7591,(R u15 Z518 15)⟩,⟨Z1402,(R Z5050 u76 76),Z1402,Z1402⟩,⟨Z2316,Z5992,Z2316,Z2316⟩,⟨Z3320,(R Z6871 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),Z4652,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u86 Z1546 86),Z5244,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2524 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3594,(R Z7043 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3883,(R Z7218 u82 82),(R Z163 u36 36)⟩,⟨Z987,Z4847,Z987,Z987⟩,⟨(R u38 Z1939 38),(R Z5643 u112 112),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2955 113),Z6426,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z375,Z4124,Z7424,Z375⟩,⟨Z1273,(R Z4959 u76 76),Z1273,Z1273⟩,⟨(R u44 Z2140 44),Z5842,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u118 Z3223 118),Z6659,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4456 u112 112),(R Z7649 u116 116),(R u15 Z619 15)⟩,⟨Z1438,Z5091,Z1438,Z1438⟩,⟨Z2348,Z6038,Z2348,Z2348⟩,⟨Z3397,(R Z6907 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z753 79),Z4700,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1644,Z5290,Z1644,Z1644⟩,⟨(R u49 Z2598 49),(R Z6212 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3642,(R Z7083 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,Z7120,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4740 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5311,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6280,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4018,(R Z7253 u82 82),(R u65 Z232 65)⟩,⟨(R u86 Z1058 86),Z4887,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2024,(R Z5702 u112 112),Z2024,Z2024⟩,⟨(R u127 Z3056 127),Z6496,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4186,(R Z7512 u88 88),(R u1 Z415 1)⟩,⟨Z1343,(R Z5001 u76 76),Z1343,Z1343⟩,⟨(R u44 Z2193 44),(R Z5869 u112 112),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3257 127),(R Z6755 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,Z4510,Z7719,Z693⟩,⟨Z1491,(R Z5174 u112 112),Z1491,Z1491⟩,⟨(R u38 Z2368 38),(R Z6102 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3495,Z6972,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R Z7167 u116 116),(R u1 Z45 1)⟩,⟨Z951,Z4766,Z951,Z951⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z5462,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u127 Z2837 127),(R Z6359 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4050 u76 76),(R Z7309 u88 88),(R u86 Z285 86)⟩,⟨Z1154,(R Z4904 u76 76),Z1154,Z1154⟩,⟨(R u100 Z2062 100),Z5742,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3140 63),Z6546,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4246,(R (R Z7561 u88 88) u116 116),(R u26 Z475 26)⟩,⟨Z1389,(R Z5037 u76 76),Z1389,Z1389⟩,⟨(R u44 Z2255 44),(R Z5964 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3273 63),(R Z6815 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z716,Z4552,Z7819,Z716⟩,⟨(R u26 Z1513 26),Z5210,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6138,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3563,Z7005,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R (R Z7199 u82 82) u116 116),(R u65 Z115 65)⟩,⟨Z975,(R Z4809 u112 112),Z975,Z975⟩,⟨(R Z1919 u102 102),(R Z5505 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2885 u54 54),Z6402,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4100 u76 76),Z7355,(R u79 Z343 79)⟩,⟨Z1200,(R Z4929 u76 76),Z1200,Z1200⟩,⟨Z2121,Z5826,Z2121,Z2121⟩,⟨(R (R Z3202 u54 54) u58 58),Z6606,(R (R Z3202 u54 54) u58 58),(R (R Z3202 u54 54) u58 58)⟩⟩,⟨⟨(R u79 Z551 79),Z4368,(R Z7615 u116 116),(R u79 Z551 79)⟩,⟨(R u26 Z1406 26),(R Z5054 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2329,Z6000,Z2329,Z2329⟩,⟨Z3327,Z6888,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),Z4672,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5256,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6186 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3614,(R Z7049 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z173,Z3915,(R (R Z7224 u82 82) u116 116),Z173⟩,⟨Z1004,Z4853,Z1004,Z1004⟩,⟨(R (R u38 Z1948 38) u54 54),Z5650,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u122 Z2994 122),Z6436,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z379,Z4142,Z7440,Z379⟩,⟨(R Z1282 u90 90),(R Z4963 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2147 44),(R Z5848 u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3235 63),(R Z6690 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4464,Z7661,(R u79 Z645 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5101,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2352,Z6050,Z2352,Z2352⟩,⟨Z3432,(R Z6911 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z758,(R Z4712 u112 112),Z758,Z758⟩,⟨Z1655,Z5295,Z1655,Z1655⟩,⟨(R u113 Z2634 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3651,(R Z7088 u88 88),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3679,Z7097,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4722,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5300,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2668 u36 36),Z6246,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z183 100),Z3978,(R Z7234 u82 82),(R u100 Z183 100)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4858,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z1998,Z5661,Z1998,Z1998⟩,⟨(R u122 (R (R Z3015 u90 90) u114 114) 122),Z6454,(R u122 (R (R Z3015 u90 90) u114 114) 122),(R u122 (R (R Z3015 u90 90) u114 114) 122)⟩⟩,⟨⟨Z392,Z4160,(R Z7491 u88 88),Z392⟩,⟨(R u26 Z1289 26),(R Z4985 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u122 Z2168 122),Z5855,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3242 63),Z6720,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4482,(R Z7682 u116 116),(R u79 Z657 79)⟩,⟨Z1464,Z5135,Z1464,Z1464⟩,⟨(R u38 Z2357 38),Z6062,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3455,(R Z6946 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,Z7128,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4747 u76 76) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1797 100),Z5441,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),Z6314,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z244,Z4028,(R Z7266 u82 82),Z244⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4893,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2030,(R Z5728 u112 112),Z2030,Z2030⟩,⟨Z3071,Z6518,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),Z4206,(R Z7524 u88 88),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5008 u76 76) u112 112),Z1363,Z1363⟩,⟨(R Z2237 u108 108),(R Z5886 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3262 127),(R Z6765 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z702,Z4530,(R Z7745 u116 116),Z702⟩,⟨Z1496,Z5181,Z1496,Z1496⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6114 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3505,Z6978,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R Z7177 u82 82),(R u65 Z68 65)⟩,⟨Z963,Z4776,Z963,Z963⟩,⟨Z1871,Z5491,Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z6368 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4064 u76 76),(R (R Z7317 u88 88) u116 116),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),(R Z4914 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2083,(R Z5747 u112 112),Z2083,Z2083⟩,⟨(R u127 Z3162 127),(R Z6560 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4328,Z7574,(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1395 26),(R Z5042 u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5976 u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3295 127),(R Z6826 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z721,Z4638,Z721,Z721⟩,⟨Z1530,(R Z5218 u112 112),Z1530,Z1530⟩,⟨(R u49 Z2509 49),Z6155,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3574,Z7018,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R (R Z7206 u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z980,Z4836,Z980,Z980⟩,⟨(R u38 Z1926 38),(R Z5594 u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2929 49),Z6411,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z356,(R Z4110 u76 76),(R Z7392 u116 116),Z356⟩,⟨(R Z1205 u22 22),(R Z4934 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2131,Z5835,Z2131,Z2131⟩,⟨(R u122 (R u118 Z3214 118) 122),(R Z6618 u116 116),(R u122 (R u118 Z3214 118) 122),(R u122 (R u118 Z3214 118) 122)⟩⟩,⟨⟨(R u44 Z569 44),Z4438,Z7639,(R u44 Z569 44)⟩,⟨Z1411,Z5066,Z1411,Z1411⟩,⟨Z2340,Z6016,Z2340,Z2340⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),Z4684,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5263,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6196 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3619,Z7061,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,Z7107,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4730,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5304,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2672 u36 36),Z6254,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3992,(R Z7241 u82 82),(R u1 Z200 1)⟩,⟨(R Z1045 u22 22),Z4880,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2006,Z5691,Z2006,Z2006⟩,⟨(R u63 Z3024 63),Z6466,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z401,Z4172,(R Z7502 u88 88),Z401⟩,⟨(R u26 Z1294 26),(R Z4991 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u122 Z2179 122),(R Z5859 u112 112),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3250 127),(R Z6734 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,Z4496,Z7691,Z669⟩,⟨Z1469,Z5146,Z1469,Z1469⟩,⟨Z2361,Z6072,Z2361,Z2361⟩,⟨Z3462,(R Z6951 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,Z7145,(R u1 Z38 1)⟩,⟨Z922,Z4751,Z922,Z922⟩,⟨(R u100 Z1801 100),Z5452,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6326,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨Z258,(R Z4036 u112 112),(R (R Z7275 u82 82) u116 116),Z258⟩,⟨Z1129,Z4897,Z1129,Z1129⟩,⟨Z2038,(R Z5734 u112 112),Z2038,Z2038⟩,⟨(R u122 Z3101 122),Z6534,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4230,(R Z7535 u88 88),(R u65 Z450 65)⟩,⟨Z1369,(R Z5029 u76 76),Z1369,Z1369⟩,⟨(R u44 Z2243 44),Z5915,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3266 63),(R Z6793 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R Z4538 u112 112),(R Z7763 u116 116),Z708⟩,⟨(R u26 Z1501 26),(R Z5187 u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6123,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3525,Z6986,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R Z7182 u82 82),(R u1 Z91 1)⟩,⟨Z967,Z4781,Z967,Z967⟩,⟨(R u38 Z1879 38),Z5497,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2859,(R Z6376 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),(R Z4076 u76 76),Z7332,(R u15 Z320 15)⟩,⟨Z1187,(R Z4918 u76 76),Z1187,Z1187⟩,⟨Z2108,Z5752,Z2108,Z2108⟩,⟨(R u127 Z3166 127),Z6578,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4354 u112 112),(R Z7585 u116 116),(R Z510 u90 90)⟩,⟨Z1399,(R Z5046 u76 76),Z1399,Z1399⟩,⟨Z2303,Z5986,Z2303,Z2303⟩,⟨Z3317,Z6844,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),Z4648,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u86 Z1540 86),Z5236,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2516 49),(R Z6170 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3589,(R Z7037 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3880,(R (R Z7211 u82 82) u88 88),Z139⟩,⟨Z984,Z4842,Z984,Z984⟩,⟨(R u38 Z1933 38),(R Z5628 u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6418,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z367,(R Z4118 u76 76),Z7416,Z367⟩,⟨(R u26 Z1238 26),(R Z4954 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2136,(R Z5839 u112 112),Z2136,Z2136⟩,⟨(R u122 (R u118 Z3220 118) 122),Z6640,(R u122 (R u118 Z3220 118) 122),(R u122 (R u118 Z3220 118) 122)⟩⟩,⟨⟨(R u44 Z585 44),Z4450,Z7645,(R u44 Z585 44)⟩,⟨Z1425,Z5070,Z1425,Z1425⟩,⟨Z2344,Z6032,Z2344,Z2344⟩,⟨Z3392,(R Z6904 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z750 79),(R Z4694 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,Z5267,Z1629,Z1629⟩,⟨(R u49 Z2551 49),(R Z6204 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3637,Z7078,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R Z7115 u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R Z4736 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1736 u36 36),(R Z5308 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),Z6268,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4004,(R Z7249 u82 82),(R u65 Z225 65)⟩,⟨(R u86 Z1052 86),Z4884,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2016,Z5697,Z2016,Z2016⟩,⟨(R u127 Z3049 127),(R Z6482 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4180,(R Z7506 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1305 26),(R (R Z4998 u76 76) u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2184 u108 108),(R Z5864 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3254 127),(R Z6748 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,Z4504,Z7706,Z690⟩,⟨Z1479,Z5170,Z1479,Z1479⟩,⟨(R u38 Z2365 38),Z6086,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3488,Z6959,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,Z7154,(R u1 Z42 1)⟩,⟨Z941,Z4761,Z941,Z941⟩,⟨(R u100 Z1848 100),Z5458,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2815 63),(R Z6350 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4044,(R Z7293 u88 88),(R u86 Z276 86)⟩,⟨Z1141,Z4901,Z1141,Z1141⟩,⟨(R u38 Z2045 38),(R Z5739 u112 112),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3127 63),Z6540,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4240 u112 112),(R Z7546 u88 88),(R u26 Z465 26)⟩,⟨Z1376,(R Z5034 u76 76),Z1376,Z1376⟩,⟨(R u44 Z2249 44),Z5958,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3270 63),(R Z6802 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z713,Z4546,(R Z7800 u116 116),Z713⟩,⟨(R u26 Z1507 26),Z5191,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3545,Z6997,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R Z7191 u82 82),(R u1 Z102 1)⟩,⟨Z972,Z4805,Z972,Z972⟩,⟨Z1912,Z5502,Z1912,Z1912⟩,⟨(R Z2882 u54 54),(R Z6388 u88 88),(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4094 u76 76),Z7346,(R u79 Z335 79)⟩,⟨Z1191,(R Z4924 u76 76),Z1191,Z1191⟩,⟨Z2115,Z5823,Z2115,Z2115⟩,⟨(R (R Z3199 u54 54) u58 58),(R Z6590 u116 116),(R (R Z3199 u54 54) u58 58),(R (R Z3199 u54 54) u58 58)⟩⟩,⟨⟨(R u15 Z519 15),Z4362,(R Z7594 u116 116),(R u15 Z519 15)⟩,⟨Z1403,(R (R Z5051 u76 76) u112 112),Z1403,Z1403⟩,⟨Z2317,Z5994,Z2317,Z2317⟩,⟨Z3323,(R Z6878 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z734 15),(R Z4658 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1549 u90 90),Z5245,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2530 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3595,(R Z7044 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3884,(R Z7219 u82 82),(R Z164 u36 36)⟩,⟨Z988,Z4848,Z988,Z988⟩,⟨(R u38 Z1942 38),(R Z5647 u112 112),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2956 113),Z6428,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z376,Z4130,Z7425,Z376⟩,⟨Z1274,(R Z4960 u76 76),Z1274,Z1274⟩,⟨Z2141,(R Z5843 u112 112),Z2141,Z2141⟩,⟨(R u63 Z3232 63),Z6660,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4458,Z7652,(R u15 Z621 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5098 u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2349,Z6040,Z2349,Z2349⟩,⟨Z3399,(R Z6908 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z754 79),Z4704,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1645,Z5292,Z1645,Z1645⟩,⟨(R u49 Z2610 49),(R Z6218 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3644,(R Z7084 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3729,Z7121,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u36 36),Z5312,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6284 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4020,(R (R Z7254 u82 82) u116 116),(R u65 Z233 65)⟩,⟨(R u86 Z1059 86),Z4888,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2025,(R Z5703 u112 112),Z2025,Z2025⟩,⟨(R u127 Z3057 127),Z6500,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4188,(R Z7515 u88 88),(R u1 Z426 1)⟩,⟨Z1355,(R Z5004 u76 76),Z1355,Z1355⟩,⟨(R u44 Z2197 44),(R Z5870 u112 112),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3258 127),(R Z6756 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,Z4512,(R Z7727 u116 116),Z694⟩,⟨Z1492,Z5176,Z1492,Z1492⟩,⟨Z2380,(R Z6104 u82 82),Z2380,Z2380⟩,⟨Z3496,Z6973,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R Z7173 u82 82),(R u65 Z62 65)⟩,⟨Z952,Z4767,Z952,Z952⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5484 u112 112),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u127 Z2840 127),(R Z6360 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4052 u76 76),(R Z7310 u88 88),(R u86 Z287 86)⟩,⟨Z1155,(R Z4906 u76 76),Z1155,Z1155⟩,⟨(R u100 Z2063 100),(R Z5743 u112 112),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3151 127),Z6548,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4250,Z7567,(R u26 Z478 26)⟩,⟨Z1390,(R (R Z5038 u76 76) u112 112),Z1390,Z1390⟩,⟨(R u44 Z2258 44),Z5968,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3274 63),Z6818,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z717,Z4628,Z717,Z717⟩,⟨Z1516,Z5211,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6140,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3564,Z7009,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R (R Z7202 u82 82) u88 88),(R u65 Z116 65)⟩,⟨Z976,Z4810,Z976,Z976⟩,⟨(R Z1920 u102 102),Z5506,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 Z2888 118),Z6404,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4102 u76 76),(R Z7359 u116 116),(R u79 Z344 79)⟩,⟨Z1201,(R Z4930 u76 76),Z1201,Z1201⟩,⟨Z2122,(R Z5828 u112 112),Z2122,Z2122⟩,⟨(R (R Z3203 u54 54) u58 58),Z6608,(R (R Z3203 u54 54) u58 58),(R (R Z3203 u54 54) u58 58)⟩⟩,⟨⟨(R u79 Z555 79),Z4422,(R Z7627 u116 116),(R u79 Z555 79)⟩,⟨(R u26 Z1407 26),(R Z5055 u76 76),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2330,Z6004,Z2330,Z2330⟩,⟨Z3335,Z6889,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z742 79),Z4676,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5257,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6190 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3615,(R (R Z7050 u82 82) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3927,(R Z7227 u82 82),(R u100 Z174 100)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4854,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R u38 Z1950 38) u54 54),Z5652,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u122 Z2997 122),(R Z6438 u116 116),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z380,Z4144,(R Z7450 u116 116),Z380⟩,⟨(R Z1283 u90 90),(R Z4964 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2149 44),(R Z5849 u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3237 63),(R Z6692 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4466,Z7663,(R u79 Z646 79)⟩,⟨(R Z1445 u76 76),(R Z5123 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u38 Z2353 38),Z6052,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3434,(R Z6913 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),(R Z4714 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1656 u88 88),Z5296,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2635 113),Z6236,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3671,(R Z7091 u88 88),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3680,Z7098,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z4724,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5301,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,Z6248,Z2669,Z2669⟩⟩,⟨⟨(R u100 Z186 100),Z3980,(R (R Z7235 u82 82) u116 116),(R u100 Z186 100)⟩,⟨Z1023,Z4876,Z1023,Z1023⟩,⟨Z2001,Z5662,Z2001,Z2001⟩,⟨(R u122 (R (R Z3016 u90 90) u114 114) 122),Z6456,(R u122 (R (R Z3016 u90 90) u114 114) 122),(R u122 (R (R Z3016 u90 90) u114 114) 122)⟩⟩,⟨⟨Z394,Z4166,(R Z7494 u88 88),Z394⟩,⟨(R u26 Z1290 26),(R (R Z4987 u76 76) u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u122 Z2170 122),Z5856,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3247 63),Z6727,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4484,Z7688,(R u79 Z658 79)⟩,⟨Z1465,Z5137,Z1465,Z1465⟩,⟨Z2358,Z6064,Z2358,Z2358⟩,⟨Z3456,(R Z6947 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z7130,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4748 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1798 100),Z5442,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),Z6316,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z4030,(R Z7268 u82 82),Z247⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z4894 u112 112),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u38 Z2032 38),Z5729,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u44 Z3079 44),Z6519,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4210,(R Z7527 u88 88),(R u65 Z446 65)⟩,⟨Z1364,(R Z5009 u76 76),Z1364,Z1364⟩,⟨(R Z2238 u108 108),(R Z5898 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3263 127),Z6766,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z703,Z4532,Z7750,Z703⟩,⟨Z1497,(R Z5183 u112 112),Z1497,Z1497⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6116 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3517,Z6982,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z7178 u82 82),(R u65 Z70 65)⟩,⟨Z964,Z4777,Z964,Z964⟩,⟨(R u38 Z1873 38),Z5494,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2850 127),(R Z6370 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4070 u76 76),Z7321,(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),(R Z4915 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2095,(R Z5748 u112 112),Z2095,Z2095⟩,⟨(R u127 Z3163 127),Z6570,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4346,(R Z7575 u116 116),(R Z507 u76 76)⟩,⟨(R u26 Z1396 26),(R (R Z5043 u76 76) u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2295,Z5978,Z2295,Z2295⟩,⟨(R u127 Z3297 127),Z6829,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z722,Z4640,Z722,Z722⟩,⟨(R u86 Z1534 86),Z5219,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2510 49),Z6156,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3575,(R Z7019 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R (R Z7207 u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z981,Z4837,Z981,Z981⟩,⟨(R u38 Z1928 38),Z5601,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2932 49),Z6412,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z359,(R Z4112 u76 76),(R Z7400 u88 88),Z359⟩,⟨(R Z1208 u22 22),(R Z4935 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2133,Z5836,Z2133,Z2133⟩,⟨(R u122 Z3215 122),(R Z6620 u116 116),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u44 Z578 44),Z4440,(R Z7640 u116 116),(R u44 Z578 44)⟩,⟨Z1412,Z5067,Z1412,Z1412⟩,⟨Z2341,(R Z6018 u116 116),Z2341,Z2341⟩,⟨Z3359,(R Z6898 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),Z4686,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5264 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z6198 u82 82),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3620,Z7064,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,Z7109,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),Z4732,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5305,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2673 u36 36),Z6256,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3998,(R Z7244 u82 82),(R u1 Z201 1)⟩,⟨(R Z1046 u22 22),Z4881,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2007,Z5692,Z2007,Z2007⟩,⟨(R u63 Z3025 63),Z6470,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4174 u112 112),(R Z7503 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1296 26),(R Z4995 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2180,Z5860,Z2180,Z2180⟩,⟨(R u127 Z3251 127),Z6736,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R Z4498 u112 112),Z7693,Z671⟩,⟨Z1470,Z5147,Z1470,Z1470⟩,⟨(R u38 Z2362 38),Z6076,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3463,(R Z6952 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,Z7146,(R u1 Z39 1)⟩,⟨Z925,Z4756,Z925,Z925⟩,⟨Z1808,Z5453,Z1808,Z1808⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6328,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u38 Z262 38),Z4038,(R Z7279 u82 82),(R u38 Z262 38)⟩,⟨Z1130,(R Z4898 u112 112),Z1130,Z1130⟩,⟨Z2039,Z5735,Z2039,Z2039⟩,⟨(R u122 Z3110 122),Z6536,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4232,(R Z7539 u88 88),(R u65 Z452 65)⟩,⟨Z1370,(R Z5030 u76 76),Z1370,Z1370⟩,⟨(R u44 Z2245 44),(R Z5942 u116 116),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3267 63),(R Z6794 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z709,(R Z4540 u112 112),Z7772,Z709⟩,⟨Z1503,(R Z5188 u112 112),Z1503,Z1503⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,⟨Z3536,(R Z6989 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R Z7184 u82 82),(R u1 Z92 1)⟩,⟨Z969,Z4782,Z969,Z969⟩,⟨(R u38 Z1880 38),Z5498,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2877,(R Z6378 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u79 Z328 79),(R Z4078 u76 76),Z7333,(R u79 Z328 79)⟩,⟨Z1188,(R Z4919 u76 76),Z1188,Z1188⟩,⟨Z2110,Z5817,Z2110,Z2110⟩,⟨Z3175,Z6580,Z3175,Z3175⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4356 u112 112),Z7588,(R (R Z511 u76 76) u90 90)⟩,⟨Z1400,(R (R Z5047 u76 76) u112 112),Z1400,Z1400⟩,⟨Z2304,Z5988,Z2304,Z2304⟩,⟨Z3318,(R Z6853 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),Z4649,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u86 Z1541 86),Z5240,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2517 49),(R Z6172 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3591,(R (R Z7039 u82 82) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R (R (R Z7212 u82 82) u88 88) u116 116),Z141⟩,⟨Z985,Z4843,Z985,Z985⟩,⟨(R u38 Z1935 38),(R Z5634 u112 112),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6420,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z369,(R Z4120 u76 76),(R Z7420 u116 116),Z369⟩,⟨(R u26 Z1239 26),(R Z4955 u76 76),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u44 Z2137 44),Z5840,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u122 (R u118 Z3221 118) 122),(R Z6644 u116 116),(R u122 (R u118 Z3221 118) 122),(R u122 (R u118 Z3221 118) 122)⟩⟩,⟨⟨Z586,Z4452,Z7646,Z586⟩,⟨Z1427,Z5071,Z1427,Z1427⟩,⟨Z2345,(R Z6034 u82 82),Z2345,Z2345⟩,⟨Z3393,(R Z6905 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z751 79),(R Z4696 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1630,(R Z5288 u112 112),Z1630,Z1630⟩,⟨Z2594,(R Z6206 u82 82),Z2594,Z2594⟩,⟨Z3639,(R Z7079 u116 116),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,Z7118,(R u65 Z26 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4738 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u100 Z1753 100),(R Z5309 u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6272,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z4006,(R Z7250 u82 82),(R u65 Z226 65)⟩,⟨(R u86 Z1053 86),(R Z4885 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2019,(R Z5698 u112 112),Z2019,Z2019⟩,⟨(R u127 Z3050 127),(R Z6484 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,Z4182,(R Z7508 u88 88),Z406⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z4999 u76 76),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2189,(R Z5865 u112 112),Z2189,Z2189⟩,⟨(R u127 Z3255 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,Z4506,Z7708,Z691⟩,⟨Z1480,Z5172,Z1480,Z1480⟩,⟨(R u38 Z2366 38),Z6088,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3489,(R Z6968 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R Z7155 u116 116),(R u1 Z43 1)⟩,⟨Z948,Z4762,Z948,Z948⟩,⟨(R u100 Z1851 100),(R Z5460 u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2826 63),(R Z6354 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4046,(R Z7307 u88 88),(R u86 Z281 86)⟩,⟨Z1142,Z4902,Z1142,Z1142⟩,⟨(R u38 Z2046 38),Z5740,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3128 63),Z6542,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4242,(R Z7548 u88 88),(R u26 Z471 26)⟩,⟨Z1381,(R Z5035 u76 76),Z1381,Z1381⟩,⟨(R u44 Z2252 44),Z5960,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3271 63),(R (R Z6803 u88 88) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z714,Z4548,Z7804,Z714⟩,⟨Z1510,Z5192,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6134,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3546,(R Z6998 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R Z7192 u82 82),(R u1 Z103 1)⟩,⟨Z973,Z4806,Z973,Z973⟩,⟨Z1917,(R Z5503 u112 112),Z1917,Z1917⟩,⟨(R Z2883 u54 54),(R (R Z6390 u88 88) u116 116),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4096 u76 76),Z7349,(R u79 Z340 79)⟩,⟨Z1192,(R Z4925 u76 76),Z1192,Z1192⟩,⟨Z2116,(R Z5824 u112 112),Z2116,Z2116⟩,⟨(R Z3200 u58 58),(R Z6592 u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4364,(R Z7609 u116 116),(R u15 Z531 15)⟩,⟨Z1404,(R (R Z5052 u76 76) u112 112),Z1404,Z1404⟩,⟨Z2319,Z5996,Z2319,Z2319⟩,⟨Z3324,(R Z6884 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),(R Z4660 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨(R u113 Z2531 113),(R Z6182 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3596,(R Z7046 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3885,(R Z7220 u82 82),(R Z165 u36 36)⟩,⟨Z989,Z4851,Z989,Z989⟩,⟨(R (R u38 Z1945 38) u54 54),(R Z5648 u112 112),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u113 Z2958 113),Z6434,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z377,Z4138,(R Z7431 u116 116),Z377⟩,⟨Z1277,(R Z4961 u76 76),Z1277,Z1277⟩,⟨Z2143,Z5846,Z2143,Z2143⟩,⟨(R u63 Z3233 63),(R Z6662 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4460,Z7656,(R u15 Z622 15)⟩,⟨(R Z1442 u90 90),Z5099,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u38 Z2350 38),(R Z6046 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3417,(R Z6909 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z755 79),Z4708,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1653 u88 88),Z5293,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2632 113),(R Z6220 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3647,(R Z7085 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,Z7122,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4744 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),Z5432,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),Z6302,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4022,(R Z7257 u82 82),(R u65 Z237 65)⟩,⟨Z1065,(R Z4890 u112 112),Z1065,Z1065⟩,⟨Z2027,(R Z5704 u112 112),Z2027,Z2027⟩,⟨(R u127 Z3061 127),Z6504,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4194,(R Z7518 u88 88),(R u65 Z434 65)⟩,⟨Z1356,(R Z5005 u76 76),Z1356,Z1356⟩,⟨Z2229,(R Z5871 u112 112),Z2229,Z2229⟩,⟨(R u127 Z3259 127),(R Z6758 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,Z4522,(R Z7738 u116 116),Z695⟩,⟨Z1493,Z5177,Z1493,Z1493⟩,⟨Z2381,Z6106,Z2381,Z2381⟩,⟨Z3498,Z6974,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R (R Z7174 u82 82) u88 88),(R u65 Z63 65)⟩,⟨Z953,Z4769,Z953,Z953⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5485,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2841 127),(R Z6362 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4054 u76 76),(R Z7312 u88 88),(R u86 Z290 86)⟩,⟨Z1167,(R Z4909 u76 76),Z1167,Z1167⟩,⟨Z2066,Z5744,Z2066,Z2066⟩,⟨(R u127 Z3152 127),Z6555,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z481,Z4318,Z7568,Z481⟩,⟨Z1392,(R Z5039 u76 76),Z1392,Z1392⟩,⟨(R u44 Z2261 44),Z5970,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3291 127),Z6819,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z718,Z4630,Z718,Z718⟩,⟨(R u26 Z1519 26),Z5214,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u44 Z2465 44),Z6144,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3566,Z7010,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R (R Z7203 u82 82) u88 88),(R u65 Z117 65)⟩,⟨Z977,Z4811,Z977,Z977⟩,⟨(R Z1922 u102 102),Z5507,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 Z2899 118),Z6406,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4104 u76 76),(R Z7374 u116 116),(R u79 Z346 79)⟩,⟨Z1202,(R Z4931 u76 76),Z1202,Z1202⟩,⟨Z2125,(R Z5832 u112 112),Z2125,Z2125⟩,⟨(R u122 (R u118 Z3208 118) 122),Z6614,(R u122 (R u118 Z3208 118) 122),(R u122 (R u118 Z3208 118) 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4424,Z7633,(R u79 Z556 79)⟩,⟨(R u26 Z1408 26),(R Z5056 u76 76),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2331,Z6006,Z2331,Z2331⟩,⟨Z3351,Z6891,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),(R Z4678 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5260,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6192 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3616,(R Z7054 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3930,(R Z7228 u82 82),(R u100 Z177 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4855 u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1977,Z5656,Z1977,Z1977⟩,⟨(R u122 Z3003 122),(R Z6440 u116 116),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z383,Z4146,Z7464,Z383⟩,⟨(R Z1285 u90 90),(R Z4965 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2151 44),Z5850,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3238 63),Z6713,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4468,Z7667,(R u79 Z647 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5127,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2354,Z6054,Z2354,Z2354⟩,⟨Z3451,(R (R Z6914 u82 82) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),(R Z4716 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),Z5297,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),(R Z6240 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3672,(R (R Z7092 u88 88) u116 116),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35417 ok35417)
