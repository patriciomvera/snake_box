import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s27239 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 1319069) (lf 1671208) (lf 1319069) (lf 1319069)) (node (lf 14765629642) (lf 1004413778718703654) (lf 14765629642) (lf 14765629642)) (node (lf 16040714415) (lf 828753598149492774) (lf 16040714415) (lf 16040714415))) (node (node (lf 684626317392527492) (lf 927831143100301328) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466419) (lf 14362968150) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 107759388057668) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 990895279363031100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 1117012562409111624) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353229) (lf 8560036922513145774088) (lf 16980353229) (lf 16980353229)) (lf 115457138689183988937637950)) (node (node (lf 6107389979) (lf 1117004867975446552) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 882780300131205128) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 990893079265738764) (lf 6912794663) (lf 6912794663)) (lf 3473693))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 113254932742184) (lf 1368103) (lf 1368103)) (node (lf 7583948873) (lf 1044957720505810986) (lf 7583948873) (lf 7583948873)) (node (lf 7718199347) (lf 9002812842170206535722) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 1597512) (lf 11476885643) (lf 11476885643)) (node (lf 4094074931) (lf 138553498501216) (lf 4094074931) (lf 4094074931)) (node (lf 16711950551) (lf 1004423676739420234) (lf 16711950551) (lf 16711950551)) (lf 16712016057)) (node (node (lf 10268876933) (lf 7896134284241535614992) (lf 10268876933) (lf 10268876933)) (node (lf 33539064487979) (lf 1135024767532761174) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321697) (lf 6936804508817045258248) (lf 6510321697) (lf 6510321697)) (lf 8658034785)) (node (node (lf 51129505521685) (lf 963856087935942684) (lf 51129505521685) (lf 51129505521685)) (node (lf 47834058006599) (lf 81370235961356) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 6936741465019331723284) (lf 66528037642281) (lf 66528037642281)) (lf 3244331))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 11677532206) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618214931) (lf 1004410481391730744) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114419) (lf 9002893911361545863218) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956871) (lf 1008919579315667022) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460787) (lf 1135019268364009524) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608357357895706) (lf 122610311331932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9298289549712696230074)) (node (node (lf 14429659287) (lf 10200875032) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450842) (lf 9298167932724164952142) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876131) (lf 7305793433487435923464) (lf 1876131) (lf 1876131)) (lf 3293443)) (node (node (lf 121508719730837) (lf 837755297430192156) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489704943750) (lf 134148203995148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 9002839851673342902292) (lf 1925227) (lf 1925227)) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810447) (lf 123157516910646) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443482323) (lf 990895278490615868) (lf 16443482323) (lf 16443482323)) (node (lf 7986798679) (lf 8560181064089500958776) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715081) (lf 112159850037264) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 119860458373192) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567305453124927516) (lf 6124985639985762959368) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 141304224719037)) (node (node (lf 10268893321) (lf 810731500642664472) (lf 10268893321) (lf 10268893321)) (node (lf 12685058205) (lf 122606687084582) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 1098953083654602760) (lf 7315693637) (lf 7315693637)) (lf 3326221)) (node (node (lf 1826977) (lf 8265069172313467502620) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 1004418175557320724) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441600868458) (lf 990873289130475540) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3260747)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 1319057) (lf 15033172008) (lf 1319057) (lf 1319057)) (node (lf 5302214727) (lf 1044957720237375526) (lf 5302214727) (lf 5302214727)) (node (lf 70926084186217) (lf 8560136018197622521894) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 83572548509830) (lf 13087473688) (lf 83572548509830) (lf 83572548509830)) (node (lf 11289920813158069854226) (lf 16644669560) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12617996332616565440534) (lf 1004413780866187334) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710125199416) (lf 8560181070686570725444) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 29139004497941) (lf 8855247882485865283600) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279021593) (lf 1135030259721961544) (lf 66524279021593) (lf 66524279021593)) (node (lf 9298167940976811278492) (lf 6936741458422261956616) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 2105567)) (node (node (lf 14698127515) (lf 9298122867041077215256) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 945830694914506760) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 103361341259788) (lf 15638257863) (lf 15638257863)) (lf 3440927))) (node (node (node (lf 73733) (lf 3309923) (lf 73733) (lf 73733)) (node (lf 56628003266567) (lf 113263388508200) (lf 56628003266567) (lf 56628003266567)) (node (lf 7583948817) (lf 1004406082942500914) (lf 7583948817) (lf 7583948817)) (node (lf 16443662515) (lf 7748461266753439596586) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 14362632278) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094107701) (lf 1135002771931070510) (lf 4094107701) (lf 4094107701)) (node (lf 1843353) (lf 1099000918181838922) (lf 1843353) (lf 1843353)) (lf 8389615675)) (node (node (lf 12147925125) (lf 9150512881256066826256) (lf 12147925125) (lf 12147925125)) (node (lf 103916399648939) (lf 1135026966556016730) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 7748461248061741924360) (lf 843877) (lf 843877)) (lf 17249050849)) (node (node (lf 51129237020685) (lf 98966515908636) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 122607894986764) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807456308923179341512744) (lf 6936777493816350752788) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440943))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999369) (lf 100067638165556) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512451469747699730) (lf 1004418177973239864) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028069) (lf 9003056040948131495986) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706443) (lf 1080987066810892384) (lf 13892706443) (lf 13892706443)) (node (lf 846777897163571348) (lf 8855446060660679245876) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 138003407790235) (lf 127558314983528) (lf 138003407790235) (lf 138003407790235)) (lf 70926889558077)) (node (node (lf 14429642887) (lf 112160386908184) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 9298140915524447191126) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 7453376393276635529224) (lf 1892515) (lf 1892515)) (lf 3457287)) (node (node (lf 990895282853224602) (lf 1008892084880998428) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 7047028807) (lf 1004400583371014164) (lf 7047028807) (lf 7047028807)) (node (lf 7315742763) (lf 7748479269057321205780) (lf 7315742763) (lf 7315742763)) (lf 3178821))) (node (node (node (lf 22541129293831) (lf 3441021) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745452175) (lf 12482838586) (lf 11745452175) (lf 11745452175)) (node (lf 16443400341) (lf 103361341546556) (lf 16443400341) (lf 16443400341)) (node (lf 16712130791) (lf 990893080339775544) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 1116971880478474256) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 963883575726948424) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977997) (lf 6936642379230459625480) (lf 123709890977997) (lf 123709890977997)) (lf 1153060609606975676)) (node (node (lf 101715094446217) (lf 8264961083723387158552) (lf 101715094446217) (lf 101715094446217)) (node (lf 1135011022429913244) (lf 122609640030271) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 827461) (lf 882786895388639244) (lf 827461) (lf 827461)) (lf 3227925)) (node (node (lf 1237135) (lf 8265105201110486532124) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 1044957719029415956) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 6789167522324991524902) (lf 7584211023) (lf 7584211023)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 819754091852234792) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 1004403883382341674) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952553) (lf 882796793678037030) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033271307) (lf 10939334696) (lf 5033271307) (lf 5033271307)) (node (lf 6863008549520194945170) (lf 123159664394326) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577650887) (lf 1004423676470984774) (lf 16577650887) (lf 16577650887)) (node (lf 16712130745) (lf 9003056050843736145988) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182836931263069331474) (lf 981863889644355600) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12416639129) (lf 981897982155374670) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 8560054936911655288840) (lf 778327) (lf 778327)) (lf 2023663)) (node (node (lf 14698111115) (lf 8855446045267516456984) (lf 14698111115) (lf 14698111115)) (node (lf 1459205866317692932) (lf 1004423672310235144) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577781959) (lf 120953527566348) (lf 16577781959) (lf 16577781959)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652258) (lf 1008919572671741992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7584096273) (lf 1004413779524010034) (lf 7584096273) (lf 7584096273)) (node (lf 2007157) (lf 9003056036550084984874) (lf 2007157) (lf 2007157))) (node (node (lf 1206980094371930116) (lf 16644333688) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4094074901) (lf 927840484519903284) (lf 4094074901) (lf 4094074901)) (node (lf 1794139) (lf 1044957723190165586) (lf 1794139) (lf 1794139)) (lf 16980599019)) (node (node (lf 5838675991) (lf 8855446040869469945872) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393259) (lf 1135039061183922288) (lf 138001394393259) (lf 138001394393259)) (node (lf 843843) (lf 9002839845076273135624) (lf 843843) (lf 843843)) (lf 17248952545)) (node (node (lf 85837127663781805736280084) (lf 123155772080156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 115455096930316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 9002812830075578630164) (lf 136905372803303) (lf 136905372803303)) (lf 3424567))) (node (node (node (lf 79187223900077411688054791) (lf 3309941) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1342130966160039946) (lf 113261777895476) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16309248211) (lf 101162318291000) (lf 16309248211) (lf 16309248211)) (node (lf 16712114357) (lf 846777892263657528) (lf 16712114357) (lf 16712114357))) (node (node (lf 7600842263877932630150) (lf 85771570872336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520925844) (lf 8265123229802647207990) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9224371956933029609626) (lf 134155384815724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727329235005)) (node (node (lf 13745439023113) (lf 100065759117336) (lf 13745439023113) (lf 13745439023113)) (node (lf 1423171021246464028) (lf 9298167939321234718810) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1597603) (lf 9002902895471056437256) (lf 1597603) (lf 1597603)) (lf 3260681)) (node (node (lf 221207) (lf 927853683893977116) (lf 221207) (lf 221207)) (node (lf 4899512329) (lf 846758100181942292) (lf 4899512329) (lf 4899512329)) (node (lf 16040943819) (lf 9002857866071852417044) (lf 16040943819) (lf 16040943819)) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218744414351) (lf 1671240) (lf 96218744414351) (lf 96218744414351)) (node (lf 2007237) (lf 909834883244310596) (lf 2007237) (lf 2007237)) (node (lf 16577880247) (lf 1098979471933669432) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 9664266256) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685179542) (lf 1117005965339246664) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832853149) (lf 8559955857719852957704) (lf 14832853149) (lf 14832853149)) (lf 1153060609204125884)) (node (node (lf 10805780617) (lf 1008889885857742872) (lf 10805780617) (lf 10805780617)) (node (lf 1548473) (lf 122604673400840) (lf 1548473) (lf 1548473)) (node (lf 134155989721284) (lf 828753594659684364) (lf 134155989721284) (lf 134155989721284)) (lf 3375385)) (node (node (lf 2214830105) (lf 9298167905236374257692) (lf 2214830105) (lf 2214830105)) (node (lf 8043708269824413548682) (lf 1099000914557960212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194347) (lf 6789203551122010554406) (lf 16175194347) (lf 16175194347)) (lf 3162451)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 160535408967720) (lf 1008905279020367912) (lf 160535408967720) (lf 160535408967720)) (node (lf 1071978770998050958) (lf 1004411579963850794) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 9003001991155533185062) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 12080930868) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 136354072559706) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 122608834936902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 9003056064037875679324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268876947) (lf 1134986279256653840) (lf 10268876947) (lf 10268876947)) (node (lf 16711622837) (lf 1135020369486250062) (lf 16711622837) (lf 16711622837)) (node (lf 1827031) (lf 6936777487219280986120) (lf 1827031) (lf 1827031)) (lf 8658067577)) (node (node (lf 15944730714125) (lf 9298275989428408090648) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609413) (lf 122604674187272) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755017) (lf 7231871355800711905300) (lf 66527500755017) (lf 66527500755017)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3195245) (lf 10000343173) (lf 10000343173)) (node (lf 3825541159) (lf 1117015860944044072) (lf 3825541159) (lf 3825541159)) (node (lf 1513271053890732048) (lf 122607492759602) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 13724918087124272316468) (lf 8560118010396182773810) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301723147) (lf 123158993854560) (lf 5301723147) (lf 5301723147)) (node (lf 103916265447603) (lf 927853685504589876) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133398212635) (lf 1099000918718709842) (lf 51133398212635) (lf 51133398212635)) (lf 16846315707)) (node (node (lf 5838921751) (lf 8043483061248158040088) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 8265123242996786741326) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 8117414143935113560072) (lf 1892581) (lf 1892581)) (lf 3187075)) (node (node (lf 121508719730843) (lf 918833290499489820) (lf 121508719730843) (lf 121508719730843)) (node (lf 1035945575865442498) (lf 127550328922124) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033582820) (lf 7453313349478921994260) (lf 131957033582820) (lf 131957033582820)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981793255562) (lf 138550545711156) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728709) (lf 882808887433527356) (lf 1728709) (lf 1728709)) (node (lf 9298276040563618513076) (lf 8560172056890246201400) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 18143082815497) (lf 8264843985735028801552) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 8265069188806141919290) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 846751500762972168) (lf 53332555816989) (lf 53332555816989)) (lf 139105067245789)) (node (node (lf 10330428900450345598996) (lf 131951596797976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685107357) (lf 9298240000213807661152) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 990866692060708872) (lf 7852597349) (lf 7852597349)) (lf 3178765)) (node (node (lf 86441664369572614215221262) (lf 1080976071224852508) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 891794096455729172) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 9002902902068126203924) (lf 15772246187) (lf 15772246187)) (lf 3260743))) (node (node (node (lf 79791760605869319544422404) (lf 3539327) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1974447) (lf 16107044936) (lf 1974447) (lf 1974447)) (node (lf 14832672917) (lf 990899676537126980) (lf 14832672917) (lf 14832672917)) (node (lf 9150697582724241866934) (lf 8560181066288524214332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 119856431841296) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 1080981565829988424) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305037) (lf 6789149491433807593480) (lf 15101305037) (lf 15101305037)) (lf 1007735)) (node (node (lf 3959660571) (lf 927853683625541656) (lf 3959660571) (lf 3959660571)) (node (lf 2105529) (lf 1004393985495842824) (lf 2105529) (lf 2105529)) (node (lf 7047274567) (lf 1098976173398310924) (lf 7047274567) (lf 7047274567)) (lf 3522841)) (node (node (lf 6509830169) (lf 12080021544) (lf 6509830169) (lf 6509830169)) (node (lf 121509793849541) (lf 1004406082137194534) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 7231952430489609371686) (lf 16040943823) (lf 16040943823)) (lf 3293523))))) (node (node (node (node (node (lf 155653) (lf 3539287) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 13825065000) (lf 15100813469) (lf 15100813469)) (node (lf 120960038027460) (lf 1004418176765280294) (lf 120960038027460) (lf 120960038027460)) (node (lf 8855513644349823500462) (lf 9002839861568947552294) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 684626317392527492) (lf 1008895936393117712) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 32439284441139) (lf 14631403610) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 122608700719172) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 9003002003250161090620) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161240211) (lf 810727102596153360) (lf 14161240211) (lf 14161240211)) (node (lf 31339638497305) (lf 1135026961187029064) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832738461) (lf 747672312182259720) (lf 14832738461) (lf 14832738461)) (lf 2105595)) (node (node (lf 10537361555) (lf 8265069170114444247064) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 1004410478170505224) (lf 680003) (lf 680003)) (node (lf 108203214782563847118569510) (lf 1044936275599491084) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 123151745351720) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302198289) (lf 122606955888682) (lf 5302198289) (lf 5302198289)) (node (lf 16577896691) (lf 6936804527508742930474) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 1671331) (lf 13624369291) (lf 13624369291)) (node (lf 3557187605) (lf 136355548954736) (lf 3557187605) (lf 3557187605)) (node (lf 15101255833) (lf 1044946171204460618) (lf 15101255833) (lf 15101255833)) (lf 9445854497302812360888)) (node (node (lf 12147957909) (lf 8043708236831480463376) (lf 12147957909) (lf 12147957909)) (node (lf 67624059232299) (lf 1008926176989413466) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450695200) (lf 7231952413996934955016) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8657969249)) (node (node (lf 33537319477261) (lf 981870486713860124) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630687899719) (lf 122605478772748) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129453998121) (lf 8560054943508725055508) (lf 62129453998121) (lf 62129453998121)) (lf 3309867))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 3825541129) (lf 13691633710) (lf 3825541129) (lf 3825541129)) (node (lf 63227757748243) (lf 1004411580903374904) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905641320629) (lf 9002902918560800620594) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745239183) (lf 1080977171206242382) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573461) (lf 8265069185507607035956) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439179) (lf 1098999263142862940) (lf 121510733439179) (lf 121510733439179)) (lf 2072701)) (node (node (lf 12282159251) (lf 810731499300388888) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486385306) (lf 9150666037728258162766) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1925351) (lf 8560172030501967134728) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 846764701413228692) (lf 112160655605788) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4899528773) (lf 134155384815628) (lf 4899528773) (lf 4899528773)) (node (lf 7449976939) (lf 7231970434992514236436) (lf 7449976939) (lf 7449976939)) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852390) (lf 131953610063926) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832787605) (lf 1004423675799896124) (lf 14832787605) (lf 14832787605)) (node (lf 7986798647) (lf 891813888537444408) (lf 7986798647) (lf 7986798647))) (node (node (lf 87970662170760) (lf 927820693310341136) (lf 87970662170760) (lf 87970662170760)) (node (lf 135802102669479) (lf 123158993305672) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492374438441861148) (lf 6272559592575707807752) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224522429)) (node (node (lf 12416393367) (lf 918833290231054360) (lf 12416393367) (lf 12416393367)) (node (lf 16980091061) (lf 122607895044152) (lf 16980091061) (lf 16980091061)) (node (lf 893029) (lf 747678904554258444) (lf 893029) (lf 893029)) (lf 3424531)) (node (node (lf 1269911) (lf 8855364982673246896156) (lf 1269911) (lf 1269911)) (node (lf 120410416455883) (lf 990873288258060308) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441399517284) (lf 9003001981259928535060) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293515)))) (node (node (node (node (lf 9518817189505810874372) (lf 3539291) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 15100813457) (lf 16107044904) (lf 15100813457) (lf 15100813457)) (node (lf 61028197556295) (lf 122606687453222) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194665) (lf 846767996659007526) (lf 7584194665) (lf 7584194665))) (node (node (lf 83572548509828) (lf 10940022812) (lf 83572548509828) (lf 83572548509828)) (node (lf 11289920815357093109778) (lf 16913105020) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12618104422856248672278) (lf 945864779774967878) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554793) (lf 9002902928456405270596) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29138736029701) (lf 112159850299408) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416639157) (lf 1117024657037197384) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 7231889363602151653384) (lf 1826911) (lf 1826911)) (lf 2056439)) (node (node (lf 12550627475) (lf 8265123213309972791320) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 1004418174752014344) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 990899676335603724) (lf 15638257831) (lf 15638257831)) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794660253702) (lf 123158993305640) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7584096329) (lf 882803389875388466) (lf 7584096329) (lf 7584096329)) (node (lf 16577880243) (lf 8560118005998136262698) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206973497100812292) (lf 14631067738) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3825639445) (lf 819754093060210740) (lf 3825639445) (lf 3825639445)) (node (lf 2039961) (lf 990907373118521426) (lf 2039961) (lf 2039961)) (lf 8255266907)) (node (node (lf 6641530511650192507012) (lf 9298086833846011674640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916399648923) (lf 1080987069562355808) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 8117396129536604045320) (lf 876645) (lf 876645)) (lf 2105597)) (node (node (lf 51131384569877) (lf 10469572636) (lf 51131384569877) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 107758515421196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 7231925398996240449556) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457327))) (node (node (node (lf 4764852231) (lf 3178869) (lf 4764852231) (lf 4764852231)) (node (lf 10920940896786378440712) (lf 102266661453876) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12470512453668770955282) (lf 990893079467360312) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980582645) (lf 1098976173398786098) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222791) (lf 83572547584016) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675520925874) (lf 1135007169977581622) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675210) (lf 1099005860212703327) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 70926889492573)) (node (node (lf 14429905047) (lf 1080947480969150488) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860085) (lf 8855446079352376918102) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 8117459179931387346952) (lf 1990891) (lf 1990891)) (lf 3178761)) (node (node (lf 990895282651873428) (lf 1080949679992668188) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4899528713) (lf 828743699524943892) (lf 4899528713) (lf 4899528713)) (node (lf 7449960523) (lf 8117414150532183326740) (lf 7449960523) (lf 7449960523)) (lf 3195205))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040452267) (lf 13691732026) (lf 16040452267) (lf 16040452267)) (node (lf 1810629) (lf 1099000917242314812) (lf 1810629) (lf 1810629)) (node (lf 16712130775) (lf 9003002001051137835064) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 98965710602256) (lf 3422724115) (lf 3422724115)) (node (lf 828762948696850582) (lf 981897974504865864) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123709890977949) (lf 7305577260705321746440) (lf 123709890977949) (lf 123709890977949)) (lf 9445872513900345000124)) (node (node (lf 10268876937) (lf 9150404799263056248856) (lf 10268876937) (lf 10268876937)) (node (lf 516155) (lf 122610311200831) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 1044916484389896204) (lf 16443580645) (lf 16443580645)) (lf 3277077)) (node (node (lf 1826967) (lf 9150566931048665137180) (lf 1826967) (lf 1826967)) (node (lf 120410282221707) (lf 81371108990996) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 6936741474914936373286) (lf 7584210991) (lf 7584210991)) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3293533) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 98960878764072) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 1004406082405629994) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541480) (lf 8560181054193896308774) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 2885804043) (lf 13691543592) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273753084066) (lf 131955757547606) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14430036119) (lf 1044943972181205062) (lf 14430036119) (lf 14430036119)) (node (lf 141303956283625) (lf 1098986069003436100) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182836929063844724740) (lf 1008885487811231760) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622839) (lf 1008919579919646798) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 765686710691774472) (lf 778319) (lf 778319)) (lf 2023647)) (node (node (lf 14698373275) (lf 9150593950447406153752) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 1044909887320743944) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 1098999263142838284) (lf 16577781927) (lf 16577781927)) (lf 3227941))) (node (node (node (lf 172037) (lf 3309929) (lf 172037) (lf 172037)) (node (lf 1035923583015338118) (lf 1080977167783411752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513271053890732104) (lf 1004418177570586674) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 68727329415221) (lf 6936804531906789441586) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 7852236853) (lf 1008905279020531764) (lf 7852236853) (lf 7852236853)) (node (lf 51133398278219) (lf 115455969452114) (lf 51133398278219) (lf 51133398278219)) (lf 16980599003)) (node (node (lf 3691175955) (lf 9150593946049359642640) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393243) (lf 8043744299713359953998) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 7231970428395444469768) (lf 942187) (lf 942187)) (lf 2105585)) (node (node (lf 85837127663781805736280076) (lf 131951865233436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 122609640030220) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 6936804515414115024916) (lf 136905372803301) (lf 136905372803301)) (lf 3473719))) (node (node (node (lf 9597689991) (lf 3342709) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966965346314) (lf 123157382692916) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 14698569875) (lf 122607895412792) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 9002857885863061717048) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 702640711539064848) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 8855446061760190873654) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 666607512983797768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68726792364093)) (node (node (lf 18143619751945) (lf 10201137176) (lf 18143619751945) (lf 18143619751945)) (node (lf 1423205656064114740) (lf 9298239996915272777818) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 8929278100447367282850) (lf 8117477194329896861704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293449)) (node (node (lf 778267) (lf 963882480913006620) (lf 778267) (lf 778267)) (node (lf 57729259970569) (lf 1004406080929234964) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 8117450179329202356244) (lf 16040943787) (lf 16040943787)) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131403384971407) (lf 13825065032) (lf 131403384971407) (lf 131403384971407)) (node (lf 1613973) (lf 1004413780731969604) (lf 1613973) (lf 1613973)) (node (lf 16577781975) (lf 7305793462074738245692) (lf 16577781975) (lf 16577781975))) (node (node (lf 82814444134824463330082835) (lf 13691387920) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107986125593821334) (lf 1135020364117164104) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766861) (lf 666607518889443336) (lf 139103053766861) (lf 139103053766861)) (lf 1056891)) (node (node (lf 12416458905) (lf 1080947480969412632) (lf 12416458905) (lf 12416458905)) (node (lf 1548449) (lf 666607515869544456) (lf 1548449) (lf 1548449)) (node (lf 1892455) (lf 846767993437601804) (lf 1892455) (lf 1892455)) (lf 3408153)) (node (node (lf 2214830097) (lf 9150666010240467468316) (lf 2214830097) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 1004396186532397094) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 6936777503711955402790) (lf 16175194343) (lf 16175194343)) (lf 3195219)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 160535408869380) (lf 100060390408232) (lf 160535408869380) (lf 160535408869380)) (node (lf 1071978770998018190) (lf 1004418177033715754) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896979) (lf 1044926380263669798) (lf 7986896979) (lf 7986896979))) (node (node (lf 80396297311661228071944203) (lf 12215148598) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1482805) (lf 138553095848026) (lf 1482805) (lf 1482805)) (node (lf 1843415) (lf 1098987168514957382) (lf 1843415) (lf 1843415)) (node (lf 16712114361) (lf 1099005860212736104) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537312403) (lf 927853683088670736) (lf 10537312403) (lf 10537312403)) (node (lf 16711622809) (lf 981902380201885782) (lf 16711622809) (lf 16711622809)) (node (lf 1827023) (lf 7453286321284087955464) (lf 1827023) (lf 1827023)) (lf 8658067569)) (node (node (lf 51129237069845) (lf 10469310492) (lf 51129237069845) (lf 51129237069845)) (node (lf 13758931077) (lf 1098953083654234120) (lf 13758931077) (lf 13758931077)) (node (lf 66527500754985) (lf 8560036929110215540756) (lf 66527500754985) (lf 66527500754985)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 1117024657037197352) (lf 2751782921) (lf 2751782921)) (node (lf 1513271053890682896) (lf 1099000916571226162) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 13724936101522781798452) (lf 9002839868166017318962) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3154239495) (lf 123158994116704) (lf 3154239495) (lf 3154239495)) (node (lf 101716973740181) (lf 963882482523619380) (lf 101716973740181) (lf 101716973740181)) (node (lf 67626072694859) (lf 1044956066809110620) (lf 67626072694859) (lf 67626072694859)) (lf 16846250203)) (node (node (lf 10268893331) (lf 8264843990133075312664) (lf 10268893331) (lf 10268893331)) (node (lf 138001260044443) (lf 9298140911126400680014) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 8560136001704948105224) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 103914654638229) (lf 8043591149838238384156) (lf 103914654638229) (lf 103914654638229)) (node (lf 963883583311200390) (lf 127558314950668) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093924) (lf 8117396136133673811988) (lf 136355080093924) (lf 136355080093924)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 12214403126) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2007251) (lf 1004410481660166204) (lf 2007251) (lf 2007251)) (node (lf 8121147495) (lf 882806689282687032) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 9664004112) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 9150666026733141884986) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 882780298318807048) (lf 68725718605853) (lf 68725718605853)) (lf 139105067245757)) (node (node (lf 10330428900450345598984) (lf 136349643374616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091067) (lf 9298276029010826690656) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 9003001974662858768392) (lf 7047258181) (lf 7047258181)) (lf 3244301)) (node (node (lf 1319067) (lf 1135019266753396764) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 1004411578487455764) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930667) (lf 9002920916466635718676) (lf 68727060930667) (lf 68727060930667)) (lf 3162443))) (node (node (node (lf 79791760605869320014209028) (lf 1335363) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 16174669969) (lf 16643981384) (lf 16174669969) (lf 16174669969)) (node (lf 16443482261) (lf 1004423676336767044) (lf 16443482261) (lf 16443482261)) (node (lf 2039929) (lf 8560199080687033729084) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 123154966773776) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 1135024762163740744) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 6936723444023752441864) (lf 16980386013) (lf 16980386013)) (lf 1007711)) (node (node (lf 6107144219) (lf 981896879154085912) (lf 6107144219) (lf 6107144219)) (node (lf 140750106329248) (lf 1004396184519131144) (lf 140750106329248) (lf 140750106329248)) (node (lf 7047274535) (lf 846777889042399244) (lf 7047274535) (lf 7047274535)) (lf 3375389)) (node (node (lf 6509830161) (lf 12214255656) (lf 6509830161) (lf 6509830161)) (node (lf 120960038027460) (lf 882796792805621798) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943791) (lf 7305739406784581795878) (lf 16040943791) (lf 16040943791)) (lf 3342675))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 10805780625) (lf 14362001448) (lf 10805780625) (lf 10805780625)) (node (lf 14765629636) (lf 1004423674323501094) (lf 14765629636) (lf 14765629636)) (node (lf 1974385) (lf 7231970444888118886438) (lf 1974385) (lf 1974385))) (node (node (lf 79174032212100) (lf 1080953530431176720) (lf 79174032212100) (lf 79174032212100)) (node (lf 32439150206995) (lf 15034056800) (lf 32439150206995) (lf 32439150206995)) (node (lf 47834326425623) (lf 1098986069003329604) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164280) (lf 1044938474891575356) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161436819) (lf 7600869285471334072336) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119913) (lf 1080987063388209224) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353181) (lf 9002758780282980319240) (lf 16980353181) (lf 16980353181)) (lf 2105591)) (node (node (lf 10537361547) (lf 8855364980474223640600) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 1004411577682149384) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1098979471933243404) (lf 16040927463) (lf 16040927463)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 131948912115752) (lf 56628003282983) (lf 56628003282983)) (node (lf 7584096335) (lf 1099000916034355242) (lf 7584096335) (lf 7584096335)) (node (lf 16846332147) (lf 7231952432688632627242) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 1671235) (lf 13624500363) (lf 13624500363)) (node (lf 7852171315) (lf 138554572243056) (lf 7852171315) (lf 7852171315)) (node (lf 16711868569) (lf 1044957722653294666) (lf 16711868569) (lf 16711868569)) (lf 2056315)) (node (node (lf 10537312389) (lf 8265069165716397735952) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 1080983771027472474) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 7305739390291907379208) (lf 15101304993) (lf 15101304993)) (lf 17249050873)) (node (node (lf 51129505521677) (lf 1080949679992406044) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834057990151) (lf 122606686879756) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500509225) (lf 9002776801278559600660) (lf 66527500509225) (lf 66527500509225)) (lf 3326251))) (node (node (node (lf 2617319431) (lf 3408241) (lf 2617319431) (lf 2617319431)) (node (lf 7046897705) (lf 123156980039726) (lf 7046897705) (lf 7046897705)) (node (lf 12470512453668972421186) (lf 1004413779926663224) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 9002920932959310135346) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892722831) (lf 1008926174237950042) (lf 13892722831) (lf 13892722831)) (node (lf 134702859493557) (lf 8855364995867386429492) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003542139083) (lf 1099000919389798492) (lf 138003542139083) (lf 138003542139083)) (lf 68727732084845)) (node (node (lf 14429642899) (lf 819738698689347608) (lf 14429642899) (lf 14429642899)) (node (lf 1126002723126591642) (lf 9298239990318203011150) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990887) (lf 882780301003620360) (lf 1990887) (lf 1990887)) (lf 3326211)) (node (node (lf 990879889489084564) (lf 927827290380369948) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259987013) (lf 1004393986301149204) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255283307) (lf 7305757411287486660628) (lf 8255283307) (lf 8255283307)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 136351656640566) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400389) (lf 1044938474623066172) (lf 16443400389) (lf 16443400389)) (node (lf 7986667575) (lf 9002902921859335503928) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 1008885487810969616) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 131955086458952) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067548) (lf 6567707497755597504520) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 139104664395965)) (node (node (lf 88520954912905) (lf 8264952076524132401176) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980091037) (lf 122608834625599) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 828743699054886924) (lf 7852564549) (lf 7852564549)) (lf 3490067)) (node (node (lf 1269903) (lf 9298086840443081441308) (lf 1269903) (lf 1269903)) (node (lf 129206509478091) (lf 1004423673115541524) (lf 129206509478091) (lf 129206509478091)) (node (lf 1639378441600868452) (lf 9003056024455457079316) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 1106053) (lf 1106053)) (node (lf 1843361) (lf 16643981352) (lf 1843361) (lf 1843361)) (node (lf 61028197556239) (lf 1099000915765919782) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132323242088) (lf 9002857875967457067046) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1138699) (lf 1335336) (lf 1138699) (lf 1138699)) (node (lf 102816619602099) (lf 123159127523406) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104422856248573974) (lf 1004418178912763974) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 8560280149878373056580) (lf 16712130793) (lf 16712130793))) (node (node (lf 29139004465157) (lf 927820693310603280) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107974297) (lf 1135043453861691464) (lf 101717107974297) (lf 101717107974297)) (node (lf 794719) (lf 7453250292487068925960) (lf 794719) (lf 794719)) (lf 2056431)) (node (node (lf 14698111123) (lf 9150566928849641881624) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 990866690986729480) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1044942872669356044) (lf 16040911047) (lf 16040911047)) (lf 3522847))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192706764806) (lf 131955086458920) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6510157841) (lf 1004410480989077554) (lf 6510157841) (lf 6510157841)) (node (lf 16846315699) (lf 8560136020396645777450) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094371930122) (lf 15033720928) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7852204085) (lf 837768491569725492) (lf 7852204085) (lf 7852204085)) (node (lf 16711950489) (lf 1004423677276291154) (lf 16711950489) (lf 16711950489)) (lf 8255135803)) (node (node (lf 1237015) (lf 8265105194513416765456) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 1117015866581385312) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 8560117987306438590472) (lf 876647) (lf 876647)) (lf 17249018097)) (node (node (lf 51131384569869) (lf 13691486236) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217785703672605851654) (lf 122608700391436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487591464) (lf 7305712375291212873748) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3162419))) (node (node (node (lf 4764917767) (lf 3228021) (lf 4764917767) (lf 4764917767)) (node (lf 58827831894059) (lf 12080185396) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222074355730) (lf 1004423675531460664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114405) (lf 8117414170323392626744) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706439) (lf 6641512492847125954576) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319124) (lf 8265069186607118663734) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8191345281055680184474) (lf 1099005867393450088) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68727329366109)) (node (node (lf 7896026202252887867526) (lf 1116976278524985368) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570860061) (lf 8855446081551400173658) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 8560181037701221892104) (lf 1925283) (lf 1925283)) (lf 3211529)) (node (node (lf 990895282853224596) (lf 1116978477548503068) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 57729259986953) (lf 828743701672427540) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266891) (lf 8560136008302017871892) (lf 8255266891) (lf 8255266891)) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 123157785346106) (lf 11745419407) (lf 11745419407)) (node (lf 2007261) (lf 891820484734795844) (lf 2007261) (lf 2007261)) (node (lf 16712130743) (lf 1044936275868319800) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 100065222246416) (lf 5570207763) (lf 5570207763)) (node (lf 1107986675685277862) (lf 1008919572671742024) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832853197) (lf 7453151213295266594824) (lf 14832853197) (lf 14832853197)) (lf 1153060609606779068)) (node (node (lf 12416393365) (lf 112160387170328) (lf 12416393365) (lf 12416393365)) (node (lf 516151) (lf 127558314950719) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 81371108376588) (lf 15638241477) (lf 15638241477)) (lf 3293461)) (node (node (lf 1826959) (lf 8855446047466539712540) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 122605479493652) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 7231889380094826070054) (lf 7449960527) (lf 7449960527)) (lf 3293521)))) (node (node (node (node (lf 1138823) (lf 3342685) (lf 1138823) (lf 1138823)) (node (lf 3557105669) (lf 112162266054696) (lf 3557105669) (lf 3557105669)) (node (lf 1071978770998051014) (lf 882798991828877354) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 8560199068592405823526) (lf 1990771) (lf 1990771))) (node (node (lf 5033287691) (lf 117653516083240) (lf 5033287691) (lf 5033287691)) (node (lf 8929043885775664726162) (lf 123159932829786) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577650839) (lf 1044957722384859206) (lf 16577650839) (lf 16577650839)) (node (lf 17249018101) (lf 9003056051943247773766) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182836931262867980292) (lf 1080943082922901520) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136901614297241) (lf 1080977173957705806) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843423) (lf 9002776794681489833992) (lf 1843423) (lf 1843423)) (lf 1958111)) (node (node (lf 8043618171440365453450) (lf 9298167903037351002136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940559313576148996) (lf 1044957718224109576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 6789149498030877360148) (lf 15503777959) (lf 15503777959)) (lf 3260709))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1008926169741606952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513262256589701136) (lf 1004423675128807474) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 68727597867061) (lf 7231952437086679138354) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140973575) (lf 13691543624) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299797) (lf 1080962874132201524) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278171) (lf 122609640243282) (lf 51133398278171) (lf 51133398278171)) (lf 16980598971)) (node (node (lf 5838659603) (lf 9298167898639304491024) (lf 5838659603) (lf 5838659603)) (node (lf 102816351084699) (lf 8265105228598277226574) (lf 102816351084699) (lf 102816351084699)) (node (lf 876611) (lf 7305757404690416893960) (lf 876611) (lf 876611)) (lf 2105569)) (node (node (lf 103914386186389) (lf 138548935098396) (lf 103914386186389) (lf 103914386186389)) (node (lf 118211393151111) (lf 120952655151116) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465828) (lf 7231952420594004721684) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 837765199679471754) (lf 131953475846196) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 1098979471933562936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549813) (lf 7305793459875714990136) (lf 16980549813) (lf 16980549813))) (node (node (lf 9346855575561) (lf 918820095554453520) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 112162668871738) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 747672307484426248) (lf 1810525) (lf 1810525)) (lf 114852675792889672658288700)) (node (node (lf 31337759285257) (lf 13691453464) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423205656064065564) (lf 9298276025712291807322) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1876069) (lf 9002920909869565952008) (lf 1876069) (lf 1876069)) (lf 3326217)) (node (node (lf 778263) (lf 981896879422521372) (lf 778263) (lf 778263)) (node (lf 7047028745) (lf 882786897200971796) (lf 7047028745) (lf 7047028745)) (node (lf 16846250187) (lf 8560172037099036901396) (lf 16846250187) (lf 16846250187)) (lf 3162439))) (node (node (node (lf 79791760533807327459983364) (lf 3473791) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1071952929991475342) (lf 14630469704) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2007189) (lf 945863680263340100) (lf 2007189) (lf 2007189)) (node (lf 16577781943) (lf 8117450201319434911804) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 113259361976336) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 981902372551442504) (lf 1515577) (lf 1515577)) (node (lf 121510733389981) (lf 9002677715489687502856) (lf 121510733389981) (lf 121510733389981)) (lf 1056887)) (node (node (lf 12416393353) (lf 1116976278525247512) (lf 12416393353) (lf 12416393353)) (node (lf 2105533) (lf 666607518017028104) (lf 2105533) (lf 2105533)) (node (lf 7449944167) (lf 882796790993436684) (lf 7449944167) (lf 7449944167)) (lf 3424537)) (node (node (lf 6509830173) (lf 9298239962830412316700) (lf 6509830173) (lf 6509830173)) (node (lf 8634058123378647646346) (lf 1004400584578973734) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194319) (lf 9002812839971183280166) (lf 16175194319) (lf 16175194319)) (lf 3227987)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 1315106070263562244) (lf 1116992771199516712) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8781650092016033906830) (lf 1004423674591936554) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 9003056034351061729318) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476787339) (lf 12483584058) (lf 11476787339) (lf 11476787339)) (node (lf 3825639475) (lf 131956428636256) (lf 3825639475) (lf 3825639475)) (node (lf 2040023) (lf 1099000917913403462) (lf 2040023) (lf 2040023)) (lf 17249018089)) (node (node (lf 12147925139) (lf 1008918476381487120) (lf 12147925139) (lf 12147925139)) (node (lf 1116994424628740248) (lf 1008923977966157910) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1843297) (lf 8560090965708674318344) (lf 1843297) (lf 1843297)) (lf 8658067553)) (node (node (lf 51129237069837) (lf 85766739132444) (lf 51129237069837) (lf 51129237069837)) (node (lf 15369543813) (lf 1098953083654496264) (lf 15369543813) (lf 15369543813)) (node (lf 57731273269289) (lf 9002758786880050085908) (lf 57731273269289) (lf 57731273269289)) (lf 3424553))) (node (node (node (lf 13221666949) (lf 3260781) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 1135039055815114792) (lf 7046766631) (lf 7046766631)) (node (lf 1728595) (lf 1004406083345154104) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566708) (lf 8560136024794692288562) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301723143) (lf 131955086876784) (lf 5301723143) (lf 5301723143)) (node (lf 134702591025331) (lf 981896881033134132) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033349713947) (lf 1044957723861254236) (lf 50033349713947) (lf 50033349713947)) (lf 16846250171)) (node (node (lf 10268893319) (lf 9150287705672744402968) (lf 10268893319) (lf 10268893319)) (node (lf 846779546229620890) (lf 8855446074954330406990) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990885) (lf 846751503984590856) (lf 1990885) (lf 1990885)) (lf 3227907)) (node (node (lf 121506840682645) (lf 8264952078723155656732) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 7248535564) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 8560117993903508357140) (lf 136355549880550) (lf 136355549880550)) (lf 3440955))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 13691699254) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728661) (lf 1004411581171810364) (lf 1728661) (lf 1728661)) (node (lf 8121147479) (lf 9002893914660080746552) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 810727101253877776) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 113263388508232) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 990866690986311688) (lf 68725987057693) (lf 68725987057693)) (lf 139105067049149)) (node (node (lf 84122774184073) (lf 138548666662936) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399665309) (lf 122604673818632) (lf 103916399665309) (lf 103916399665309)) (node (lf 860261) (lf 1044909887589253128) (lf 860261) (lf 860261)) (lf 3260685)) (node (node (lf 1319063) (lf 7896134290838605381660) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 1004413777510744084) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 9002956945263654748180) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195211))) (node (node (node (lf 84122371432583) (lf 10939924496) (lf 84122371432583) (lf 84122371432583)) (node (lf 1974417) (lf 16912449608) (lf 1974417) (lf 1974417)) (node (lf 16443285653) (lf 1044942872669577284) (lf 16443285653) (lf 16443285653)) (node (lf 66528440393833) (lf 8560235109484052758588) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013723795) (lf 131951059927056) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 1008926169741606984) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101304989) (lf 7231871349203642138632) (lf 15101304989) (lf 15101304989)) (lf 974943)) (node (node (lf 3959644179) (lf 1008918476918358040) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 1004400582565707784) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 882806686598234124) (lf 7986798663) (lf 7986798663)) (lf 3391773)) (node (node (lf 10805813401) (lf 12482723880) (lf 10805813401) (lf 10805813401)) (node (lf 120960038027460) (lf 1004410480183771174) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911055) (lf 8117396146029278461990) (lf 16040911055) (lf 16040911055)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 1319065) (lf 14630469672) (lf 1319065) (lf 1319065)) (node (lf 1695823) (lf 1044926379995160614) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 8117414160427787976742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83572078723204) (lf 10939990040) (lf 83572078723204) (lf 83572078723204)) (node (lf 63225878454323) (lf 16107798640) (lf 63225878454323) (lf 63225878454323)) (node (lf 12618104422856248672326) (lf 1099000917779185732) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710259417144) (lf 9003056046445689634876) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1220629) (lf 8264952072126085890064) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 1117015860944044104) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053652125) (lf 6789167505832317108232) (lf 139103053652125) (lf 139103053652125)) (lf 2105583)) (node (node (lf 12550643867) (lf 9298086838244058185752) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 1004413776705437704) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1044938474622779404) (lf 16577798375) (lf 16577798375)) (lf 3408159))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 56627600613383) (lf 136347495497768) (lf 56627600613383) (lf 56627600613383)) (node (lf 6510206993) (lf 1004403883919212594) (lf 6510206993) (lf 6510206993)) (node (lf 16443662547) (lf 7305739408983605051434) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887580933094851559428) (lf 1671363) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64324987412501) (lf 138555109113976) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040033) (lf 111057922941002) (lf 2040033) (lf 2040033)) (lf 8389615707)) (node (node (lf 12147990677) (lf 8855364976076177129488) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558541550600218) (lf 1117012568046501978) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 7453313342881852227592) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050865)) (node (node (lf 33537050976269) (lf 1116978477548240924) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687883271) (lf 122607492284428) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751488355205487820872) (lf 6789203541226405904404) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359023))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 7046766601) (lf 131953073193006) (lf 7046766601) (lf 7046766601)) (node (lf 12470404365078690807826) (lf 945857083193573432) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662517) (lf 9003001997752602951730) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 1008926176385433690) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 8265123228703135580212) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407855819) (lf 127550597431391) (lf 138003407855819) (lf 138003407855819)) (lf 70926889558125)) (node (node (lf 12282159239) (lf 83567715876888) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 8265123247394833252438) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 9002893888271801679880) (lf 1892547) (lf 1892547)) (lf 3408135)) (node (node (lf 8117414157133615939732) (lf 981870486714122268) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 40136939708425) (lf 1004396185324437524) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 7453331363877431509012) (lf 7315742795) (lf 7315742795)) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745452199) (lf 138550679928886) (lf 11745452199) (lf 11745452199)) (node (lf 14161584277) (lf 1044957721713770556) (lf 14161584277) (lf 14161584277)) (node (lf 16712130803) (lf 8560280143281303289912) (lf 16712130803) (lf 16712130803))) (node (node (lf 1543675923) (lf 1080943082922639376) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 138552156323912) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305051) (lf 6789068426640514777096) (lf 15101305051) (lf 15101305051)) (lf 1153060609606975708)) (node (node (lf 10805780629) (lf 819738699897421848) (lf 10805780629) (lf 10805780629)) (node (lf 139100905971869) (lf 122609103093823) (lf 139100905971869) (lf 139100905971869)) (node (lf 958565) (lf 846758097832804364) (lf 958565) (lf 958565)) (lf 3178773)) (node (node (lf 1826971) (lf 8043744272225569259548) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 1044916484390510612) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 1098959680724369428) (lf 1957999) (lf 1957999)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 16912449576) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 1004400584847409194) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194345) (lf 8560172046994641551398) (lf 16175194345) (lf 16175194345))) (node (node (lf 2885787659) (lf 548904) (lf 2885787659) (lf 2885787659)) (node (lf 133602945179827) (lf 131955220676686) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430134471) (lf 990900776048754758) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 1044942872938086468) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182728842672787832836) (lf 963849490866438160) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614297269) (lf 963883583645859918) (lf 136901614297269) (lf 136901614297269)) (node (lf 778331) (lf 8117333079141820743688) (lf 778331) (lf 778331)) (lf 2056415)) (node (node (lf 12550627467) (lf 9298140881439586730008) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259681833026) (lf 990866691188293640) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040911015) (lf 1044956066809085964) (lf 16040911015) (lf 16040911015)) (lf 3178789))) (node (node (node (lf 106501) (lf 3506535) (lf 106501) (lf 106501)) (node (lf 819750800901554310) (lf 136353133035560) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583899665) (lf 1004411580500721714) (lf 7583899665) (lf 7583899665)) (node (lf 16309182643) (lf 8560172049193664806954) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206980094170578948) (lf 16107462768) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325255864341) (lf 112162266218548) (lf 64325255864341) (lf 64325255864341)) (node (lf 136354475983000) (lf 1044950569250971730) (lf 136354475983000) (lf 136354475983000)) (lf 16980599027)) (node (node (lf 3691192343) (lf 8265123208911926280208) (lf 3691192343) (lf 3691192343)) (node (lf 103916399583387) (lf 1135030265090900064) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 828737105475076104) (lf 942183) (lf 942183)) (lf 2105593)) (node (node (lf 85835946946058649289785356) (lf 119857237147676) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821732469624815622) (lf 122608834625548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 8560090972305744085012) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 1342130966965370923) (lf 13691682868) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14698602707) (lf 1044957721445335096) (lf 14698602707) (lf 14698602707)) (node (lf 136905641205941) (lf 8560136028093227171896) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892968591) (lf 918817896531165200) (lf 13892968591) (lf 13892968591)) (node (lf 1098981675319574676) (lf 8855364996966898057270) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956933029675162) (lf 134148204101727) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329366077)) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 9150593986731289870426) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 891787500258377736) (lf 1990819) (lf 1990819)) (lf 3227913)) (node (node (lf 778273) (lf 1134992876326420508) (lf 778273) (lf 778273)) (node (lf 7047028805) (lf 1004403881905946644) (lf 7047028805) (lf 7047028805)) (node (lf 7181262891) (lf 846758101054357524) (lf 7181262891) (lf 7181262891)) (lf 3260741))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452263) (lf 131953878499386) (lf 16040452263) (lf 16040452263)) (node (lf 1810581) (lf 1004411581708681284) (lf 1810581) (lf 1810581)) (node (lf 16577880279) (lf 9003056044246666379320) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570256915) (lf 102264245534736) (lf 5570256915) (lf 5570256915)) (node (lf 1107986675685277846) (lf 1080977167783411784) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16980353243) (lf 8117233999950018412552) (lf 16980353243) (lf 16980353243)) (lf 1139548161054572732)) (node (node (lf 101715631349897) (lf 927825091357114392) (lf 101715631349897) (lf 101715631349897)) (node (lf 516143) (lf 74773166129160) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 1098959680723648524) (lf 16443547845) (lf 16443547845)) (lf 3326229)) (node (node (lf 999887088542466190) (lf 9150593952646429409308) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8634058124478226456770) (lf 1098959680724262932) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449927727) (lf 8560054953404329705510) (lf 7449927727) (lf 7449927727)) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 6778429481) (lf 927840484519739432) (lf 6778429481) (lf 6778429481)) (node (lf 999912930287337614) (lf 1004410480452206634) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 8560280133385698639910) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885902347) (lf 11678277678) (lf 2885902347) (lf 2885902347)) (node (lf 8929061900174174208146) (lf 131956025983066) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116066455) (lf 108858899685446) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114409) (lf 9003056054142271029322) (lf 16712114409) (lf 16712114409))) (node (node (lf 10182836931263069331460) (lf 1116971880478736400) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416622745) (lf 1117005970976735310) (lf 12416622745) (lf 12416622745)) (node (lf 1827035) (lf 6789203534629336137736) (lf 1827035) (lf 1827035)) (lf 1153058960071049438)) (node (node (lf 1286173) (lf 9150666008041444212760) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 74774039224328) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 6936723450620822208532) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 565253) (lf 3178861) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 1080987063388209192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271052682723344) (lf 1044957721042681906) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 13724936103172250681444) (lf 8117396152626348228658) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 113263389204558) (lf 3154255887) (lf 3154255887)) (node (lf 7852171285) (lf 1135006070465953844) (lf 7852171285) (lf 7852171285)) (node (lf 67626206978123) (lf 1098993765584724050) (lf 67626206978123) (lf 67626206978123)) (lf 16846315739)) (node (node (lf 5838659591) (lf 918820096091324440) (lf 5838659591) (lf 5838659591)) (node (lf 138001260109995) (lf 8855401038958056620110) (lf 138001260109995) (lf 138001260109995)) (node (lf 13060808272824844976194) (lf 7453331357280361742344) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3162371)) (node (node (lf 121506572230805) (lf 810733699665920028) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007486173319) (lf 122610311200780) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621465828) (lf 7305739396888977145876) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064422562) (lf 136351522422836) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1810643) (lf 1099000916973879352) (lf 1810643) (lf 1810643)) (node (lf 16443547829) (lf 7748515317645549535288) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973581) (lf 7600761199080276983824) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 1135009369000837178) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 828737101985054728) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672121417788)) (node (node (lf 10330320810210796666888) (lf 123155503644696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12685107381) (lf 9150666047623862812768) (lf 12685107381) (lf 12685107381)) (node (lf 7315726437) (lf 8560280116893024223240) (lf 7315726437) (lf 7315726437)) (lf 3440907)) (node (node (lf 778255) (lf 1008918477186793500) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 1004410478975811604) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 9002893894868871446548) (lf 16846250155) (lf 16846250155)) (lf 3227975))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433745) (lf 15033172040) (lf 1433745) (lf 1433745)) (node (lf 16443482309) (lf 1004418178778546244) (lf 16443482309) (lf 16443482309)) (node (lf 16577650871) (lf 8560172059089269456956) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 117657408552976) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 1008923970718318664) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766813) (lf 6272640657369000624136) (lf 139103053766813) (lf 139103053766813)) (lf 1056863)) (node (node (lf 6789122479188201341064) (lf 1134990677303164952) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515681) (lf 1004384089891045384) (lf 1515681) (lf 1515681)) (node (lf 7986815079) (lf 1044926379994693644) (lf 7986815079) (lf 7986815079)) (lf 3490073)) (node (node (lf 2214797329) (lf 9298275991627431346204) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 1004403883113906214) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 6936804525309719674918) (lf 16175194287) (lf 16175194287)) (lf 3277139)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 160535408967684) (lf 13690798120) (lf 160535408967684) (lf 160535408967684)) (node (lf 6510207049) (lf 1044928579018416170) (lf 6510207049) (lf 6510207049)) (node (lf 8255332403) (lf 6789203553321033809962) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624270987) (lf 1335368) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 136354475212896) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761433) (lf 1004418179181199434) (lf 1761433) (lf 1761433)) (lf 141303956185273)) (node (node (lf 10537345173) (lf 1080976070419546128) (lf 10537345173) (lf 10537345173)) (node (lf 1531963) (lf 1080981572004216918) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 9002812823478508863496) (lf 8657838173) (lf 8657838173)) (lf 8658034801)) (node (node (lf 18143888187405) (lf 927827290380107804) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 1099000913752653832) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 6789167512429386874900) (lf 66528037642313) (lf 66528037642313)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 1135043453861691432) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026216531) (lf 882806688410271800) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 9002857882564526833714) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 1008919577168183374) (lf 9731956875) (lf 9731956875)) (node (lf 103915996995733) (lf 1008918478797406260) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608357357961242) (lf 120953527591004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846119099)) (node (node (lf 12282175639) (lf 9297861658262689251352) (lf 12282175639) (lf 12282175639)) (node (lf 1126003273486450858) (lf 9150593980134220103758) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876163) (lf 9002857859474782650376) (lf 1876163) (lf 1876163)) (lf 3285391)) (node (node (lf 121508719763613) (lf 9297969746852769595420) (lf 121508719763613) (lf 121508719763613)) (node (lf 1035945575395639430) (lf 14966161420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880548) (lf 828743702544842772) (lf 136355549880548) (lf 136355549880548)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 14832787653) (lf 1004418178241675324) (lf 14832787653) (lf 14832787653)) (node (lf 8121147447) (lf 8117459206319666413624) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956873) (lf 79169669365776) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 117661435084872) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846489067610) (lf 1044909887320064008) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 141304224719069)) (node (node (lf 10268893333) (lf 6715425574329711493144) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021021) (lf 122605479125012) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 9003056017858387312648) (lf 7852630117) (lf 7852630117)) (lf 3293453)) (node (node (lf 1319055) (lf 8043708243428550230044) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 945837291984273428) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639371844329750628) (lf 8560280123490093989908) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3244363))) (node (node (node (lf 84122371432581) (lf 112161125957648) (lf 84122371432581) (lf 84122371432581)) (node (lf 16107552912) (lf 13826097230) (lf 16107552912) (lf 16107552912)) (node (lf 1098999269451923604) (lf 1044957722250641476) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 70926621122665) (lf 8560280145480326545468) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161207443) (lf 136349106503696) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 1080983764853276744) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218701) (lf 8117315064743311228936) (lf 139103322218701) (lf 139103322218701)) (lf 909407)) (node (node (lf 6107127819) (lf 1080976070956417048) (lf 6107127819) (lf 6107127819)) (node (lf 581699) (lf 1004403881100640264) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 891813885987192844) (lf 7986798631) (lf 7986798631)) (lf 3440925)) (node (node (lf 10805813393) (lf 589864) (lf 10805813393) (lf 10805813393)) (node (lf 13758972100) (lf 1004411579695415334) (lf 13758972100) (lf 13758972100)) (node (lf 16040911023) (lf 8560118003799113007142) (lf 16040911023) (lf 16040911023)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p27239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5e3c481d88e931e140ec40f38eca03ca3a3c76301e5026e3ab809a80a31d1c02847458e920142005c74500151d063a0800a8e7b1cf400547378e6e002a7dfc40507e93ef62af8f10864b0dac192432786d60c9a25fc50f097d121e28884868917144424544898a221222246c51109190f761c083dc87c30e041f043db87020f6a225c3830895148e28685229f5708447d5408b8a2e022a7c2c70d1f093e0e1078f829f1f08447c74f73862e3dca799c5951e653d762e78f5c9e6f18bc79b4edd86fa3b727ddc5631df13b6e1098eda9e4f0dac7934f1986fe3c62790c3851e413ca628b8f289d6313dc758441d8a36107212ac21104a90966108825884af084412b439f870a0e7a265c51709950fde1c483f687e30e241f843ef87120fba755c2131d55105e28d8416882b146c20a441b8a36106a11ac20f046908c61078230846f083c11b425b8422096a148c21305210a56109829488ab0e2c22a422f841e08ba1dfc387077d126628c84988533084c14c429384260a4a14bc213052d0976108825c87830e1c1e043bd870e0ef21dcc38707710eee1c383ba87e70e241f943f587120fd27b7c5f51d59134e28b84d2899f145c26744cd8a2e1332268c51709a1149e28a852681970e1c065455184223dba00dc5510035073610981cc8bc3083c2f04f8780723e1c0954fb98ad619627dbc81d0eeb216c3ba47878f0e07627dac5450cb11eb63d6885f109618e23cec85b0f393ece3da8801904220023d8c85b0f613ec60c381c29f5f18e41ca8fad8fa221427d5c269013a09627d4c76d10a1032e03185950781031e06580c700410e561be83949f4f04fc1774fa58d6613dc3754fa3832202fc0f74fa1840a05da7cfc6b5067d3e762c585ba9f3717cc2f885529f3304fc1754f95903a216642d885899bb34ec66f81a719e1334e7ca8cdd035606b46694cdd99de069c66e4f978b1616da7cacce919b206a469c4f9380ae00e40404f9186fa00d40898f5507293e3e1c485d90aa5006e2a3801b04693e360ed81e302ed1e963e287a49f1733ec67081a719a93e260f081eb02ed3e1e00b80809f0b1c1c3764f8380ae08d27c0c5930b1e1c5a7bfc1fd02ed3c963938f249efb1cac1bd4f7b90661d4e40b87529ef300e40b580869eef0bc409f8147010d3dd6107858b04613dce103836306f53dc60c381c89edf1764052825a9edb1c6431a86d49ed73d8c7b445ff8ab616aa2fdc5ff0bf6154a7b4c08f04a53d9e1e9855b07293d962e4808f1e9a094c7b1ceb50eb12cc65928b3109ae2caa7b0c71b0da93d7e01883969ebb026412943978ac20e5a39cc5610b920df404780310e711f4640b87d09eb703b401982b71dae3d6676881128edb205c3b64f578c22183c38b4f558fa61dbe3e2876e9ea7150c2a286c09d5f165475744198a2a031420c4f518e6a08341bd4f4f8e6a149a422c86510ce21121c9c37d0ac20e4a7a6c08f1e093d2e2af86cf0bc53d262b185c9011e3be41288eb50f1d3d1e35787250e2d3d161c3851b0a320f027a1c68f0d3e1c5a7a0c09904a13cfe42f87ac9e7b081479dc0c501c53ce6121823b1bf13a4e2b385631d253cde082845485af0db416b474d8e9a1f2a79ac02b07253cce16d8eae9e6310c4212891a8f4f21bc3d34f2f90361df6433877c8d5f1ac435785528467083c1194eaf841e3aba796c56b0d3216da795c17b09811bc628d80cf0de13ca635b8451099d207e410881e9e4f1ab40c083249e4b17c438b4f238a2e1afc38b4f21807a0e7a78fc64b0dd5073631781050529072e0e581db03993bf629b8efd0bc53c7615380eb02293c6e2ae821c9e33160402783ae9e2f086c78ac0771e271e443a6c8610e993c46159821e9e1f053c03c4f0d8e4e1b9a785c83b0f253c26123821a9e0f1b342f14f05804a3c0e06d80aa9e031f543e4438f86fa0e3a77fc5371dfb20dc42f88249df71b3431d4ef9805e087a77bc5c70bbd3bd61be83969de717242ef4ef18d9e14aa777c3931ddb178c775c7cd1077215441d4ee98c0a09fa773c2b31dc71b3c31d479f9dc61e7a39fc73f109e18ea39cc2530f3e1ce43e483969dcb19dc0a582ee8fb71f6c771c85f0f913b860d480ae9dbf05940ae81ee9dbb159401a83969db718b435f82969db303b408a4ed78ace0adc10f4ed583ea0764291878510de2062769c1151da31e543b5c8430ed53b3e3ed885f0eb13b3634586930e2d3b2e0d480b09d9304c432e8ec782b63b163438ec38eee208442e4ec186da04bc32f82d90d0e1ebc437885681171acc26740898116003404445e58d1a1a7438b45e18b160b8402f82348a57179429585e09d7f171c2f14ebd8a5a16a207ac0f701ea07ba378c60108311bbe37787030de13aa610982c31d513aee28d84189d73099c13f4eb790be1f6a3eac7390fa93ad642f879e906305040f747f78e7e1fda39dc73b10613ace2f187e38fb6217c41b47438e861f8a3cdc85f0f351e8642a87a0828b1a1c31b413d828a0524010413b827a04ec0104eb18d6606242674eaf80c608d2756c51707c61062755c2bb01f20a52754c0f90c520a52753c1dd03c60722752c5590d0218da751c1df03ca0722750cea31d420ab414e8e3e9d470aa47514ea19d423a8e15982a11c753a8671982a51ca53a7e02d805f03dd0e461be83909d3b00a4019802f19a5) (q (ReplayFast.packedGroup 6 0x29412e50a59002209a851c5c90f1142862e783dea13f03b430b84489ff315747fc8f1a9da303ac1518ed0a13b1fe43cb509b80660aac0aa8ed0a1331e3c3cb87931d6e1d7c41d83df015610a42ef50978f2e1d7c05750958af20ea2849c48f212301641df508f80760e7a846d0890155422e04780aea1131d6c3c94fb39f66418a768c1131da23c6a843c033210b044c768821ca10711c43515081806e0e4283fc589077d41e683c821ca0fb20b431c507b843e41e631c8aef905a1e5255bcfb309192ab602b822e922b0dac354878c92272454486c90d15da10a4489490d886210944864915922a2bbc2138b04936f26dc55b834d155941de01b9075871e24b67f4821a924324b4216841f124124b64968423166918ae316862aa0e71aa436b45fb8c8a194c2fd50718052090c2b382ad1e2701e4789821ca0df011401580790e9a0e42836c1930d7e133a36ac71d0da941ae05f80c10041060e0c2818320d301fc03e802089ff1ca427f506782f21aa41925065841a213a831c66502720b62830c1310cba122a82fc7b10f792c2e3dd882890470a0431882ce8f6f1edc411484388b612623c0c8430f012bc6585842b084a2bc24f1c42b083e278a82ec42513952d4e581842b16a5416e3dc8ff2a0b30c04097865f05b1415e73f8d870352373282ad053153613644da505389ae13744d74a3f8b3e28fa828c14b093140fe26b893ea05f07e40ad4a5f8cba1a0a081c12f0262297a07fc10301fe07ba803c18703dd3fbe03690069687140c7f7903f00412c2e585841f1685405612c85f920293eb630080cf083524ce7d68636925304e48174917922e24cc59f8423160d245e8288929083e245a828c42d084e2bc22dec5bd0a7216fa827c3f70805413609c866503b21ed416b504b8232048401050498fee112a823c045045941162eb825aa08704240f881b0a0831a9c36b47838f0606c281fc1830236071281ec2831e4d40ee14183249e3f03e414846d58a463c7c36a50398f6e20aa81bc44f0e16133a81ac38b07121332819c187038d40c628181e31e6940be33282d6a05b005c095502787c6409a3b9c773035d40ae09c86651dad40a60c681eea04f1c0c38384d189a240960f28eba8f071e0c3df50238eea1d5a810c7c50f7d407e055901d8ec21f4a80dc73b0f953dbe1018f6ea03301647bc50179a7208ec70350158bb23aea809c591077d3f0e10687351f8513ae0c484eb03913d063948f4089ff13fc2935011841a3f0a807c1cb0dde11f42024fd384061cc47e9500d8a021012805cfe907290c9e0bc8326a013060c0c28020864f0d341935007825e056a802c7050e161bb2801c5e320031d844204fa59f4a11a40e34fff895202227fec66f0e2d18ae31587169ff708047b84ff98b563fde39d87909feb1cdc3c7821e83670d340d94ff382f20c9e35483269edf1cc429348318a3220c2229cf6f07c6033406484cd08a600827f8c8250ffe12327e5c1891f953fbe09281c49fdb07940454feb843a3fa63cc87d29fcf07a40bb4fe58d7e134a331c665027212320d9c6a902f20dac26e871d03ea143440c881b0f721df44178327064a06c40d986d70daa21cc04785c90c3203ac2ef88371d6a3cfc3c482510512198c2f7878c9fc719143734fe1827e0bc27efc58b1fb53f761f183fa9fb7015c1194fd98b1608ca7ebc17501113f56098815a9fa713f42934fd18b2a0efa7e7c1e501c53f360bd84db0d4e13027e5c3e309a13f262b18fc79f763c2c2f14fc584163f0e27c852690eb21d44354fc18ca61b9a7d1c47108093d9e2b585ba9e9f082c2934f4189f6149a3b9c77d0ee53cd60fe811f03893cae77780849e4b1fdc3e74f1f905e206a78ec7d10ec93c1e3d287849df71d2440c4eef80a601540f74ee78e821d9276bc1d9104d3b5600a80809d9715947d74ec18bea184a43cc71d10ef13742914875903e148a082c1050c5e0a5a439c6d50abe1b5a438c50d1da921be1be8eee90db00b476548678abe3bea432c5671dcd21862af8f0690bf0c04760485b8a2e3e8a42ac02b1ecd1ac63588f24909f14547a7439786fa0e5a424c37d1e69211e2e78f409043143c795481780663b5a404c0351e391f1e3928f1e87530dfc1d443af86fe0eba16cc36d05b109961b7826487bf0e041ef426386de098a224c38308910eae1bf83aa875b0dfc1d643b186fe0ec2222c383088911361c1844c888f0e0c22344c18a1e13023b1c7c70ec51f063e387c08f6f1f1c3db47798f8e1de20ecc82103b103ce41080f28f0720843c147c5904220223bbc8210eed002e3e2800a8f331f143cc47618f8a1d823aac7c50ea91d0640b87409027205c40947ed902e1fb23afc8170ebd1fe640b87f88e8b21243a248439092211a3d5c8490f55160e42d85828e8f216c3a347ff90b61ffa417c86710c91eee43387ba8f1b21bc3c6474990de1d22402c86f10091ff643787fc8f7321bc3dc47af90de1eba416c843109d204642188108f87210c3e1480f90aa203a3f4c8550fd11f7e42a87de8eb721543ad47e790c21f9a3c4c85f0f111cde42f87368fe3217c3f8470190ea1c02415c8790e0120a64388700904f21dc380482590e61c023c6c86d0e01160e41685828f1720bc2c14537904e14da3c4c8250a6d1e1641585368ecb20a429b41d98f1607623b1c78d03b1) (ReplayFast.packedGroup 6 0xb7c16d85cf19c2338c11e833719e216147a187170c2216fa077c6170962112c3fd87f10f4a212c0778cf2874712ec01d803d004603b41d1878f0ace087c1568ce705660dc467443a3801e00f401d805101da03c4672800709760e6c0088eb50f363adc3f883a305360acc1568ce919ce33cc87b85450cc20fd467685c70cb5198630b839d007600f4008800d087a12c42228481077e33ac2358cef20da1b34148884d05a60b6c6788ce10af208f411643a38c2e159c011803d007603b410f8795105a159c31d8cf30d9a14da077c86521ee33a2028c4bb073a00ec01e802300221704077805101e203b46728ced07461e3c75b865b817614de2358cee8747159c5bb854b0a860e8c14d82b3055a0a5c14a8ce919ce0cb416d8ce10436089e11e8cf10b7616e43078f4280a312ec077854b0b82185c01d803d00460044006838300a233b42b380910a6e1e3c1d1829b0bd20acc1568297052a33a4673831f06520b6c6718ce11ed2086c2e787a3044e1d0229bc5430b820e0c3f887890e6e112424083a722290e8e7dd8cf280a312ec02882a70b82185c01183830ace443c1d18fbb22363d643c78795033e3cfc3f88789105a0a2c144844b089218ec31c86ad02720c0428786c702b6198482d87708747008c25d803b221211ac6ac405186d6159c15b803b00a2150c2e08617073a0e0c3fd88530f0a112431c867b074615e42dd8d5c874700342a18481077e00ec6a7436b8f32205a114c267046502ee04890ce80a3157c2e08617070602ec3c480510046157c77180ef0a86185c1cd803b001a0e0c3f8844b089212041df822906d61cdc1d38d49056e1d9c2358d4a86d7024468d8d371a1a352419483a315a908a62878eb706d63c9c35681810f7e1f1411487370122130415b81a9223508a609b83a71a920adc88d90f9033e02f40ec40518046157c77185c10c2e0e0c05d80510f1102ee3c7881680a3023c75a8f6904a20e0c3f887370896112409b80bb04520e9c79387bb00a103be3a282810022008c01e803b073a14dc2ec85c10c2e0e0c2b38701043e03b4077878f0f2a2dd45b98cf319c63ad43c4882d10ca3d247b4863b0c7217bc35487190cb620a641487bb06491d1601d803d0e0203c40768ce48e03159c0068011004600f401d839d0a6e185c2ec821f0f2a20b431c863b0e321e4c41d85c107061e3c3c487f10a86112c224850f09021a9c1df886310c219842358d0e8cc319840478f490e6e0dbc2f78137017608a41d387450e01218e6898d4f011e0e9c39b45378a6e17a615282b719c914de14d854b0c2e0e0c14b8295063e17642ea85d10a86170415b8567055a2ddc6798ce319ce43d416d87a119c214dc2bd8b9b19e112ee1cd839d007600f40118011001e003467a8b9f01da12ec6aa8d610ac6443c69f88630f1e3eec877829b05460aac6af8d1f1a6217a468a85430ba217545cd4d15973e0fcc1fa85f51db63d0c2dd85450b0e0a5c3088f2290c700ec011803d19ea03b46b08563221e34fc25d8d55073600440078eb50fe2218c14d82a31a3e34541fa84b1089618548904d158a96176414b8d15063e43d2431c03b004600f467a80ed1ac2218c88d44bb807612ec6b04b9b9e8616ea25dc091007600f467a80ed073a008c008800d0ac6443c25d80af10c706a42358d5a8bd316e42df85450b0a0a5c1968f428977171c2b1809117362e741c187590ec21d7c75b88410f2e43e41f085df0bc643bc25984bb0c0a1c6c2f48f611abe16e443185730f1a186c3b250998122171c84c5121852e0c7c1949120a24716241de5121a1ea345288fc54b04b544761948550a2373b4c7dd47678c2e03b40d484b31db2112c3f88766a233109c270486d90c21b340d4855f0c2e03b441b883f107a1fc43b6875f102620b42248ed9021e21b42728637055e037428f8ec8909b159c2dd867b0c6e213441d852b0c0a16e288bc70d099544561df8ceaa2271c4430951118892001c1d74eff9dfe43f284bc5670566425c10f50ef8aba087c10d82a3055608f468f8d311a0a0b6c87785450469443e15881a71da6087a886c267221709642a18232a2130adc0d48ed90ed61e5440b51078bb20fd2882c557218e3fdc10d510381b602c2880c091015505ce0b9816303dd43fe2e390fd8c16177a87dc329052d43e604885c707bd43de15c8297063e0ca487a8ce29dc70ad477181a710a21db476c50f58b923da2879c2db046943c635a86e8a08f15ec82350ef85360aac14a82db1a6143b63b781129eb33d647dd50eb8cee4142874c037043d3ace04885c71d660f7a873c02f0052336a872c5670c3208741448f3f0f1d438e078862108954386416883c8093024c024800aa1bf12cc22550dd82d6022286cc15521b1436e3cd822aa1b30f4c7c850d79dea3bac2ef4ee38c2e3b8a86ac6810c71434e1e78394a1a3172443050cf89660f82866c21921973c2c2ef50c78af2182c86350c9815e136c75f50c7879216a27bdc0771ef616a2862c40907bd430e047879721831d7c78250bf8af216a285ec4af0c2e19ec31c50bb855a0872783c02b072a1d3403b45cf8b9e3c1c7ae50b98f3e0e5285bc7b10ead42d60988a5f21673b0c0ac50b1808e01e2857c03302aa090c78950ad8a961962805c03720160872855c2930522151400b8236a153023c05550a78bb2))) (q (q (ReplayFast.packedGroup 6 0x2eea086c7670f923adc66483a7194a171c1f0846f17d211840868cb0932b146428d83bb007e002a230c9b918fe00d43b387d30ede146428b838b1e6e118461b8995199924ce02c8f448ecf33244dc8c7f072e00d4499410d999226e463f810d0ece110421f89e3172a2af43e48397006a05ac5f44abd999226e463f8561074e32942e383811d6e0f7c2048c9500b23d142b9878893c733244dc8c7f0ac20e9c65285c70702146428d802b07a221243e48eb707be102464a80cb1812011439b49b988e2333422c8cb10c2e0e9c652846b08e626e465e8be90fc212cc0769048937311646588471199a0e9c6528cc90e1e1c2428a851708d632f437384b30d9a26e4581841f16a126e62e384b307b526d628c851b0cb5266655f89b909b22af24cac0eb054e044a4c7c0ed021d1da677a8fe921d10e9e4b48c210ed232c43ae83a717d2119c231846918fe32f46668565177600c477a87cd10764344664475d8a32145c28d83f107de00742a58454874f33245dd802d12d2308404785190a2e0e243b48cb11e6e30dc07583a718fe0fe465e81a9015e1d743b5810e874f2eec01685190a2e0e243b48cb11e6e30dc075851b06fa0e9c1fb801d08aa189c6668f5f054e25fe87687d2874f15841be8969184217245dd802d011e146428b83890ed232c479b8c3701d61d9c2a1854b08aa005c7af87391e8a1f243e98c950e6e1dbc1d38113050e1e223b4c769177524fe18f8368926711bc5f44769821a1da45f4893318ce332438787090246047c49f847b197a1bb436981ad136924fe6338cc90e1e1c2466686e905661b3c52c49338ed22fa46648969184224fc3ac875f1d6a1e5c87a8fbb063e24ca4b4c5170a3602942ec83f6927f00bc3b48be9215224fc06d8b94927f05ac086493385360dc462782ad053a333461b80f9121f18a414b4769999200b40768107121e24cc63f8471021e1da4407846b199a1c5438481e103ce146c65e81c50d9a139449dc613074524ce01680ed0706218c7af490f835232f4487846d1999243e0d48cbd032e00b40768933035232f449d890f08d631fa49dc1a718ce06a465e810d07f231fc5b98edd055e0a9c3e98c4f186e1d840ba8b951e9a44746104933821a1c5438485150a2e146c361850907f231fc3098edd09561f4c59b876f192a044c1e1863515e22c1a086c7670a2a2c2c26a810d0d8611bc235845708da24fc5f48c7f1962333407680350c2e3b743e487d30fe21dbc22581130d4e0a6c15782a7189e24cc4108807100a33245dd87b110321b1c0cf89290a4625a4189893a92672c2c235893307ae0ffa49fc46f08d6115c2368be918fe32c466680351dba03b4431410d821a24ce38a87090a2a184c499897d084a25fa499c51b12f10436585846d021902f605c80bd0e6d043628a8b0b0a022654281893f03ea145c4c78b9b17d233243b38ccd0abe266433d846b08ae278c63f8cb1021a0e5c21f8932933314544ca8b0b09aa1d9c4cc865d0e42148c4f1881d055e21643434b9b88de2c2a4f1c46b08ae31fc65880350aca03b430b89e296e7146428b80350aca3b743e987cf0ede20b4089863b01ca03b430a845519612c2e28a81e103ce145c65e8b0b044e071423a8cbd199a2dcc5c6c6cd19912dce4ae8b0b8e1e1c243738b0b17d232f40f081e7177607140d48fa3126d2d2e28c85170e012cde28c85170a360ee41dd8543002a0fda585c4750e1e1c24373497b89b225ea57cc037125b24b477a4ad5847641ba4f1c11312cb3ea431d493b932a259431a8992844f089c49d898b09ba263a49dc4d909b6265249cc47517d12486387870906ca1bb2487c5170a360fbc1f88bbb0b82150c00a8cc91e8a32541bf85611dda3d7a435c70f0e1221a632a86e690cb146428b84d709ba279a431cf55021d213628a851b0a3224844878af7084e2ba23b3c7670f091d3e3ad874e8f4b1ab4585903c8f0b146428d87850f4a2cdc20f8af88f4b146428d842508562ba23c2c5150a32146c59a8b4b08422bda3b3c7150e12184a3a2c5190a2e039407680eb17662e9c31784548e030e2c79b46d7856e0872364c5190a3642c48378661975e032c5d2465b80b20eea30fc6bf03260d0a2e7c5c70b7f158486b45378c3e1aa414544bb80c63f421d1c9e320ba2712113c939207e24ea0d1d01b0b5102d60ed8fce80a3014425d83a3016a068c15b85670c2e0e6c01d8023001e3eec88d878f03521fc422584b107ea11ac84c8d528347008c1d184bb0ace02d488782b70c2e00ec1c188171eb61e3c3cb87950fe21db4416844b08923b6431d86390a1e04c40cf819903521c64353865d0dae21a443587ff0f8a123426080910e82012c0ec846b171904de18f825a81df013c11540b5874612ec2b380510c2e0e6c01d803d0046003c05a85e901dd02d61d184bb0ace014430b839b007600f4011800f016a339c15680ef81de087a05ac00f007a00ec02883a30976159c30b839b073a008c0098011001a0e1405a821b01df1e3c3f8844b09620fd467684b30a6d02d65bb80b50aa618b4879822719c102d65b98b750ace185c1c185450ae603bc1fa8ced012216fc14d82b9043e33a43c787970f2a1fc439b87890ebe20b422584490b96173431d8639097a04dc364865d212e02ac41381a3016a07622dfc5730a8a2ddc14b8295063e) (ReplayFast.packedGroup 6 0xf841ef80d9096e091c1d78c8d0196300c2bd8045208e08ac83785ab0b52197c2f5812f0cfe12e21d7c579008e102c1fe83ae817700c405d87db1de9120e024855b08ba2e2c4da8ef5191a1f2475b90c4834b11740d28c9f0b8e32d21fec5ab00f219f433f90a520c103561e9855b008203541238f06834b1e340bf874300921d942418b8707a60ff206cc031034a036405443fd83da078406d83fd01c6242a241c17f0eca32a45b3878d0e8600c4024855b1dea1f3c41687c90fe21f54299852d06fa142c4b286ab096a26d464483c5132a17b44d784410906121405e83fd1056135c31b867f104e14840ec482b8a2a2b8a3bcc779105526be299852d222126564da8c8902d601945b385150a16146c1d483ad090a012c1fe8b1312f21484811815692cb00c42ad8ef50f9e204441687d30ec21f243f885170a36438c2258c31001203944b283fd162125960b580390a2a145c4b28681188a0aec1fe812b1646065c21380a88ecb05fc2e3876519a1235e2ad83d3048e16aa3b2c53302fe1e343a180310092156c77a87c90fe212cc22580e51d6e02441ee87cf102220b43e987610eca00e40b588d712cb18e414d812b032e446405448d782d6145428c83a68ecb05fc3c68743009212cc2e3851717320f4c2018ae08e8711740248c73190e31dc2ac86171272235c1c080bb0e861d9249cc5190a3615ec2bc88d997fa032c63748d78b8e320a25cc4b9096e3b5a436c03902d2202e02b80868f8b302c0658c988f83146428d8c0d019632723c6c17f009233143c6847318f6156477a87cb0e761f0433d8c7b07fa12fc28a851b079e169c56e842515c51f060bf8049198a1e342398c7b0ab23bd43e5873b0a2a14643e08681189a05b425747c1809231ec3e084bf0ab216ac3e2824717211f1628a851902d612ba3e0c5150a320f4c257816b17211e36018847318f512fe28c851b0af615e425ecc05019632420bfc47517ca2f740bf8bec887b157477c417f812201242ab85c7087a2f842328bd700623bd43e487d30f9a3adc3b0883b02fe0f8221ec5c7070202ec75b87c91ebe11c45eb42c38c5203e4161829682ff02448644049809211b421e84bd02fe07840f38517038a26ba25ec475009110f60248939177601240d4843c88c315a4874443d88da32f20bfc17f18fe2eec018804908b611b423a8cb1197a2fa425981a9194a25a46108cc9081b422c80e839682ff11c4024410d809e16041d640958c2e259476c4049809231fc6668095136a32545dd851903c2079c28b851b08d611642398cbd19622fa40e281a9021a329425989df13ce0e844e3410d88e62fa422c8cb108d632f4032802d12d2308466485c910d902560248c7f172a11ac65e8bbb03da14540f081e70a3611cc5f481c50352038c06d88d711b2107c4694049806e33342b2838d021a3bd43e7882d08c2012421e8617097e041c076840d0c6e18e4157810908fe02543638cc8812b3bd43e487f108921f4c26a86a70ec20df40bf8503097a1e346528bbb021a04c43b08b6d0a2a142c28d80950122278439b83a5132a325225ec4bd030232944b48c2119921ce45dd417f89aa1a9c08681310ec22db42858bbb0f8202540bf80ae8f83145428d8b1315c60e8464a8b37132a0244652409583f2148c40e88190eea20143a4815b0982025406a80a8881b043466680490c2e159477a87c90fe212fc07684490262041c21e84610fa61d841c6837d16da145432e847f09aa1034157863502121e3465284bd0f821f140fc87210a463e5434347c5965e14144eb47c189aa1454285851b0a02140c4f889e503f21c8429180bd1df51e364b48c2121162eea206c4d5021a185c2b28ef50f921fc407684490cba04c43e7882d0fa61e643b78eb716da142c76c863b03e21a9c38c840d0d0e0c2410e440d82f6217442b87c503b21e344108095081a172c1ef44bf897e19ec0868767829e14de28a8519095d12fe5f48ccd0092185c2b28ef50f9e20b431b8b8d0ecd01262308ccd0aca3bd43e7882d0f923cfc3e9810d16da1464285851719620e2c79b8c37009211745f440498c321dbc2b2837d054e2024075863b0c7207c40bd853705160a2426d84bf069a04bc403880b0f621f043b1905900923fca230cccd0aca3bd43e7882d0fa61dbc3e48f3f06fa04345b685190a2e1184658838b1e6e30dc30c8457197a11745f482a7101203ac31c81f103360a244dc84dd0c7526e628a85190a16145c28d8b47167204e483080bd0fff1ffc3ab4461999a159477a87c90fe2185c22580ed17d211843b3c46f197911860868ccd0aca3bd43e7882d0c2e33242b2814f0a2a14643668637074f19ec257410d874e329466485c7137231fc0868cbd08c232c425987df0ece333430b844b0012000c1f087db072d1d9e2308cb1021a32f41d38ca5096626e463f8cc90fbe438c61b876717d20b0c4f147df8b8e1fd43fb87df0f9e0f84000839693c71d9c5f489b918fe043465e846119620e9c65284b3199215842e38037072e1f243e68eb70fe220ec1f090e3013230dc610862901f20a5c1948c670da6178a3b3c9b918fe043465e846119620e9c6528cc90b8e00d41cb87c91d6e02ec5dd4461821a32f466489b918fe146428b838b1e6e30dc22e8be9006a03ac1cb87d30ede043c0d48bba821b0e9c652810d0122)) (q (ReplayFast.packedGroup 6 0x3e44144815105b21ed422d8801104e123422449b985a60b6c61780eb051116662ce80350b3126be28c851b16ca032c5b045998a5214bc2cc459d8af215ec294852f0b2e148423a80370f8216662cc8faf072a166c7f545998a5214bc2cc859d20f12656577821c92cb2ffc486c05721e51e3601981128ef331740658bf88ecb30bc0658bf48d5715ec2bc86610eca2d2c3bc87430d56009c41380ed0f19209e28c851b1806032c64646ab8d561f162cb85fe8d5715ec2bc86610e121c4c2cb87c10d461a0452b87c50a42048c35547c58e121c4c2cb86a30ef2145428c81071f1212ba3bcc7090a2a146438985970f8a19f43b28779081611c449c8b4b0af226d44138c8c9057145428d8ac308da136425f4827806603b42bd857908da12fc4138115035218da413c5290ed61f3c77a47c58eca2d2c2bc89b5191a1de4205803301da15ec3308529029e044c3b5876d0f9e21443e287c108e2434c49c47c58a5214bc86a477982d61aaa3b2c57b0af215cc0f5871305de1d94205877917fe1f140138f8317091f162bd85790ef22ffc0f5871305de15cc7c18765081615e42bd86610ef230bc07587430f1b05542bc857b0a5214bc86c811312721db4238885121aa1f023bcc5730eb91d960f5871305de15ec2bc86610a5215cc12286ab029e05ac3a18029043a1e5c3a9875d17fe0f5403c803f04691d7628c851b07711d0e28c851b170a032c5bc46ab88ea165c38485150a321c4c33ec6a3095d198628c851b1886032c5fb46378a32146c33045ff88ea14822f6c0451e25172e2378ba28b57155c851452181762e8a25ccc1901962fca21fc6cd0c6d0f8623a87c087b30df48688eeb1ebd05fe30b90d481b311bc20240bb81760124290817f17da036428c851b0af615e43e240d987b200bc21f8b9907c2091c24187970ea6036221fc51b0aba0f640178515087e086c3cb87910ebe1cec85485a901a6243221fc245047a314c4368c0a87b32cdc64c83c508e6320a0bfc521009215742e483d9081605fc5f080490e2a1c24309843e82ff0f6429080bb00920e2438a87090a3207840f385171e6e1d745e4817f17ae0fe45f281c50c16184c25c89b282ff102c017855d06fa16ac1ca817f078a2f6a2d5c5c90f921f4c75a87890f3243d41438fba887f0e0c28c85170c163bfc549843f152d0f6629080bb07b2145c28d83ef0a860fc400e8015001e01242e4855d0b561e4c41d90fc8b571724017855d04363eec2418245047a0a6c87e808f106e20fc75a875f04a2422c12f8197046604ac5bc816917ed0f6629085c9005e01242ae83d9032e16aa1ecc5210b9200bc024855d07b216ae8458761108243f21ecc0bb0a4216ac2e4802f009215742e5846f0b92157487e85c9011e00bc2ae870f03d61c24389883710823ad43cc90f504a2086c7dd8483063e097c122823d05360da41b886e717ee2dfc161805707b1172e38787090a2a145c2f686ed18c6172c55084d9153517b61fc8c5b0b9b43f477590d28b97145428b84db20a62a522d5c0490e2a1c2430985ab0c1626ca2d5c5c90aba43f441b88411d6a1e6487a83491f75148605d896900921c54387870903ce2f1c61185ab0a420d0c60986130c1626cc537834d069214ac7858fba8a4325a40178c23009211bc60e85210aba1c5438486130c16172c29588410f32086c2418245047a2dec608886d17e5172e28a851709b613745a64521805e15744b485170a3614822d5c02f0aba25a428b851b032e16ac290c37118220914290821a8b57065c017855d12d21c3c0f081e703920d0c60985ab0f2e3eec7de82a1184a0b0c60745ab92d21d7c3e885ab07f2434c60b45ab8a2e146c1f8808d015d14863cb87930ebe20ec057808d07ee170487e44b98a2a145c54e84d9152d12de159843c8917102408644879dea4074057413387a6212205dc0bb08de04ca241c55d1e110ff62ae821a87c3146428d8047008a1f121ecc2ef045d04ce05d804917ba04cc2358bd70ab600c41e283950f923adc20490f917d906960ba84ae826704cc05d417f8a32146c1e983bb00b22dda099c0490a3614645ed80cb178a26d45bb846b17ae04cc2368bf0826715640228241004a0f4c1ca87d30eaa036606d80768177012428c81e103ce142c28d817f01762f945ee8b5f038a2fc41c080910ab206945eb80311dea1f243e987cb0f363adc3aa87610e76102c1ec83e10b9617341fe8bdb019626d45e28b77008a0f4c06c82410e6e17fc03c822d026619f4340867f0ef205621fecbf117ca2f5c2ac80311dea1f2475b809103c2079c0e283d908120f721ecc40b0ab200c477a87cf105a1f243ea838116be14642858517096612dc5f0838b1e6e2f2430c83fd0cfa19fc3c485cb07b2209c4008483090e122c1e2804d0759120e28a85190a362cd426c89dc8817146428d857b0af22f140658bda87fb186431b86cd17d906960d28048875f273426c8b06834b11645f084b303da078428b83af17b626d45bb80e307aa06921d7c5170a360f242048aea817711cc05d41a581b6244205dc78d02fe012422e874306fa156c01881a50176327c65486171dea1f243c480d58a32146c2bd85791802032c64440bb806201242ad837d08ba1464285851b012202ec5b48cb909060f4c42a80d50f921f4c3e587d50f363adc3aa87610e76) (ReplayFast.packedGroup 6 0x3b4c10e41518b2e17fc0cf84710aba006c1c590c7106a1e640a98033074e3c6c62082a302a230b21c5c19f0f8a0e2c238824506e231021c5c19f0aba00cc22d847118ee316c5d680ed221d067e2cb85ff0716067c00d83c50ab600d41ca87d30f320e9a1c5c245033f067c1b88597033e11d4290803500360f142ad83950fa61e640a98151071643a20cfc597175202ec016801b078a156c1ca87cd10761f4c3cc87610f923ad41f080ed16c6100c0a9837f004e142c123910f16fe30f46298fbb0546309c2448c110b56172404787392152422c30d861d0bbe094439b8179033e182430380b7009a3b5a244c26706523f6c2a18256880700dc00d83c50ab641d21f0c01b078a156c22d8597176602ec01683950fa61e641f084031891102e3fe88568807165c05d855b08b60dc462f82b121d10f862cb80bb005a006c1e2855b072a1f4c3cc8245005a0e9e155821c82a30af40a8438b85460ac461441518e1e079c31482db052a0a4c1b8801702a1054e2cb815301762e920a9cc0b02a6300c00d838b17fa0f1401b855b072a1f241d38c0508da303430b83e118020dfc01385c70f110fc6194836887c3006c1bf802712d22fcc2d58c0a874f006c1c58bfd078a00dc2ad83950fa61d840a98c030a2e146c1d383e118020fc40468ee117490f8628b84b315c10e9e1c58bfd006e006c1e2855b072a1f4c3b084d5174a06a45d2840312d2422c5f9438b88d63014083801b03c2079c2cb83c9174a07140d487150e12145428d893b1391054e00d845917fa156c01b83c508b22ff428c851707163cdc5fa81530a2a116c60682a70c323e447d7814f074d054e28c851701da03ac601870117e9054611782670685006e2cb801b02a503561af86ea8127146428d88d8803712e404987430052091c2ae85190a360f8410e878f0f2e1e5479f87f10eda1f44416909b210a0454297866102a2032c00d80d50816209c298848921ca116c3e045318a32225442a845918dd12267d9848888171884144844920c6199455b401b8a36146406580930e862d2c16d882700360e0c42a8c6f08e21f04205863b0896136c2358c90897303b407584b9104e18bc06a452f97fe0e1c0498743048e00a42ae821d0f2a20b428a851921364214330814f095e19ec34d87c1081618e21f0c2b1055619841b885190a361de2049c637136a024c62e85310e2a1c242cb80bb07c2184c52a82ab06e219821f0c9b507c22ffc0498c5d00ae07ac389829b058a0b04177822f04be099c60c8f491931024e31b80930a8a165c2ae852e8a6326d43058c988a5f02ec25c84bf8066443a25cc5190a2e03940768455104d0f8604985470f82102c4da83e08817146428b86170c32209c79b80d487c3165c0a987c10ab200cc15b83e10cc21a04122907887c32ffc3e0855907c215d463743e180663bd4145cfe9102d05fe2d286388127024c06a84bf0cc224cc5ff859702fe102c15683e10a4105fe31b8933051631bc04980d5097e1984122855d1696209c017821d0f2a20b4238817f0f810a2e04980d5097e1984122855d1696209c1c18933006e08743cb87d10c6e3d7c64c409392662ffc02b81eb0e260a0404982ef046904de79f87890516170409b409392662ffc7c18fdb012600cc151855d04be2ffc31b82671832023c10f878f1d6a3cfc12885331371024e2cb8152804f165c2b9857b0af2009c0498743126612e4290852f01aa0a941f0452f8b2e15cc2bd857901261d0c49984b90a4212fc33086ab07c112fe4998964897315ec2bc80930e86009c2b98bff08170a8c15580d5121a1982049c5790af6165c0498153817618da049c5790af6024c2cc87c081ab146428d8764812715e42bd86a712720f4c01589af0aee14a429785310a32142c28d8475081611b422d8395097e209c3e480ed0fe2112422584b3096a03544b4859b02a6054424688030ec6010439b80930971166e3ff857b0af2116c413846d097e14bc3648475081603b4353893907a600ac29483950f921fc422584b508921f4c3aa876f0d3626bc2bb85150a16043c26c875d0b36264a3ffc57b0af2116c413846d097e14bc3648475081603b4353893907a600ac29483950f921fc422584b508921f4c3aa876f0d3626bc2bb85150a16053c08781970eba166c1d7475d80f601e40f9804300821ffc24646c98af215ec2cb86610d561f042ff85790af6198435587c104921a9c49c83d3005614a40aa846d08b60e5425f88270fa603b43b78755021e06a436446ab855a009a353c5970cfe15e42bd859908e21f022ccc2b7004f15e42bd85730b2e1aac2cc89390eba2ffc2ba8743004e19fe23985208aeb05d401d880a804f15e42bd882b0f82166449c89af0aee15d4294852f0a16009c2ce878f0f2e1e543f8876d105a19fc22c88268cff03b42248113089618e431d81310cfe1a9c7f8482b8b3211c449c459d848e08722ccc59d006a15e42bd86ab05ea26bc2bb85290a5e14c42b985190a16146c2cc87c1079e0e543e487d30fe21dbc4ef80cb1e8a26d401f874313ba2fd45a582bd104e03b422584491f22045439b817b026212340a9882b01721ffa4efc59d006a14a435585790af616643e083cf072a1f2479f82f50aee14bc2b98bff13723e0c3a189dd185e18a415e8295002e08d24eec035072a1f243f88f3f01d6)))) (q (q (ReplayFast.packedGroup 6 0x39da7e5c0451e2b00a478a821c80f72124015807a9ee7084c7b94ecb806a3b2a7e0c5c9011e400c0554e898caa3a226adcd5b095d2d5e1e783c91ca9228638388a08b3705ec26c859a8f5715a483b426385b21eac1314b0787c6105a578c1dd03d2038a38ac71505310b5e5788b57167e108458341d185ae07441924fb389de1b9a7d7c1891e693ea6482841f12053e8e08290ea9f23013c1164877824e34523d9c71910ed1eae3d587b29f0736cc1518e329ee71c540104f6d9a620f1c72e4f618ffe242a76dc28d1db60d02495c41f125527061a589c099e71c343838fe28393072423781c292e30f1485f496f99e625bc4b84cf3885610844c1487589ba21d238ac71501fa33ca789c0a11e250f062c683c08ddb1ba423686ec9ebf18a414a4f59818a105a7aac76502553c5e0148f169e8b0c1c37c4f3783523222789c5d304b93c262c683b89dff194c30e4efb8ac23c1a471c8e5083e238a77cc05d07793b8e2e982589dc30a0c4944871814207ba09cc13910e13b6e0f182ee9db313b4265487189b205ec4384ed78cba04c4859868692df10944b748a18caa1ba244fc8a1113e154a76ac5850b713b4e21688f49da300641de45e98bd20f2c3bc4ec58a8a152c3014eb185de0bb40a3823296c70cfc5b1834098bb1c7408484dd18b9313e62787569d13140437346f98e3207d437c445188a20f8c2654e6b8212355268ac50303951be61a786f898bb07c4291881d10361dd43be8c5d02b11be626e86350df2148a3c1c4eb069a05e43c1488980523c5424146378bfa18da427c4f9109d1bd637a8d148ffb221c44485528deb19743fe88570d0d1a262cf85a514151a1634486f50d0936b60c481c491eb23d420f88f08df3207440d8859105e1a0c37c8f6c9ac3027412c4ae795ce107c58c48d9825e236243ac87520e535666ac84ae9ab7116424c47c58f8a3a441e48e8a9ab3113c8754d55a1661a0a6a9c32904ad1e9628787a49aa3108c53f40d1803a005c0684d4f82960bca27fc20d09fd1e961b687a49a9b0c4c3514d4b80b2105a6a4c35b06c60a5a332c36d0cca40e48314ced825e0c0467680ac9a8f108453f4d15826234526a0c1e305e5346e09782d69a2b0e84246c65d09191dce0f8877302b1344e01b8ef49a1f197c18086869a1b408c0ac4cf3820207ba677c42108562a32676cec302b533ae36986cf1cd5338e0148483079a011c78a4ccd82b63b0c3414cc982960bc265ec42b11f532c601b821c9953436c3c74ca5850623ba077c58101dd327e217842111e9303e0808c0e993310945044c95805e31fc8544c89805e000463fd08904352fce3508bf298cf1a842de45e98bd233d41518d1e98bb07440d84c5b856e18ba627c7b105ad30f65628909084e2b2261bc4af08ae1262618c4d5080930a602f8234984b0b0487d44f389e61b9a3a6c063046501ee3a6807a93cf197c76289e6984701147834c219aa2357c1e28d469833064c0c483689827018424983be981f0cac14b4c098e9601da600c7190c6a1a0a5fbc00f002a021a5f9c69b0ae12fa618389f897773bac1cb4baf821226aa5cdc00f1da92e56180830913f52e3607c829496f327ec5068301128102c607a812a815b197c3434001816200040564b7380b2448a5b6c0fd05292da602c83bc8347068c1ca4b67822a0024057457981d615e25b2c01504b12d8e050825896c3158c8664b5f8a2241325a8c507201d2cf62e88fbe90df15844374b378ab24352585c02f220910fe2af843e95d70a948724abd804a440a55bc55721f92a6e0198ed093e30aac85749e783ee3fba355c1f50d5516762ae859c93cb00bc10d43a780660e9a4f1c0311de9277e2ab90fe93bb14047e046c98cee1b22241c0290905274e01b90e689d70d348334203840613aa4dcc4f51f9526be1be8f5e909f082442749658e563dca49dc5171d6124e60a98c088267156c099462f8ad218ba128c08f0b920942499c3e70192105a498c56b0d2e3e72493c5850b0e1c5a114c58b045124962b6908e922313c448842d78cbe0b5a488c44f124524364868afd1222109c57549139056244a491c189099d2436486842d08462ce2486c92f083e248a46cc07105fa40ba44ac0610775216e0f181dd038920ae415885b084610bc59e485b90562494210893090ab17441fb482b885a10ac20f8926904f16341de480380ba07ba3ffc7ff123a108c58947ff885a107c48d47f58fea10b4215891e8feb24742178b2a8ecb07fc06081ee8ec71d943fa87630792350a3fac7f50ecb0f443b247f58ec635023e2c3c3079e3a52115c57b04551de63bc82a5054637623bccdad056e390a3b4c7691c920adc6d74769854a0a8c6f2476587aa0f2c7444763879e0f0c6a6475d8c560a5a3a1c51b018a07ba364c45b20a11aae26c85228d4f203c3fa46378bf2154a317c0370ed11876383870d0dcd1826102885b0c1241a230dc17906921c840fa84d90a46207440c881b10b21ee43be86891e4e0a9c0d846098a2e40a2303c1ff1e7516ae100837a8b3707d40d8409580660adc04a4599995225a461245798c320a222bbc5150a2e2bf44e384dd1605151e28c851709b22c6a298c51913a514be07690de89730af414a4489884a29ca201c0ed01d630ca0cfc5190a2e189c22a415188e2067c0a88c8287c318a432c438b8066) (q (ReplayFast.packedGroup 6 0x15545d5802f0c2e143c28884450ff61fc43cc884b02fe40645ea417f856e05fc78d46a788de2f521d8c6170a1e1444222436b978232042aa836b18da0f2c5c086a70f1e1e5c3c987d50ebe20ec5d583cb1702144c288802f17b242a40558c15000a0ec42c08bfb00ae08a25ecc5130a2210bc2ef8ef30a5a30541d8803f009e08a45fd46a7990214f42858bab102e00bc7dd8bd51f7a0a6c152816b0072321462c8c2b210a022402a8c0f1ea9113628785110c2e111c3538444888f143c2868c5486d72f045ec8c75089a2f54223836b0ff511365e08bd918ea32046618b81089a2eaa65bc6170a1e144465b444d8052185c287851101b6332c3c787970fe21d7c22680090155332e7dd8cc9055a0a9411d8c3f18563ccc5fd4cc3990201645d586170a1e1444642878f196f1fc42224bd997822f646404c9b885e3bca642c0391f760ab461f8169010d2f662aa85390a1e143422e848f17aa424425d82b700662e045fd823b08ae087463c87970d9a204c26f4bc187a20f0c5ec8bc097df082c0414bd98a1e14345ec8037173a2e2422e8b751dba1f3c408845718aa2e3a5cec50f0a222e725ecc50f0a222fbc01b8bd919162e7630b8b9d072d2f6631782b708ba2f6262ac6cd09bd2fbe5f780370a7242442478059072e1f4c3cc88171ef22f7a5f7c5550a1e144430b84450fee1f3c6894bc18aaa14e42878511192e2e5c8488037091e32cc30b8ef5173b3c9422243db8a26143c2e383da82fb05f45e08c848753144c288909482fb05f45f78035173a144c28683a90aaa0e543e987cb0f321f9c21986051936332c6338c550556118264dcb9d0a1a144c0be8bef006a0ea42aa912d07292bde12283a6875305f45f78b9d198632dc01a85130a1a0e443e487cb0faa1f9c21986050752333c66543a98a2214341d48c9b0b12123c2da84a715ed0ea62898511075215cc2dc513581220f72661c03507223c942234b9d82fa2fbc5e08c85006a0f441e783c3173a332c64d85892122123c65b84470fee1f3c2b48ef49783330c5e051338a2614343f5843901a60212661c17d17de143c286846b08b2330c65b81a9088e188635384e0888f143c28880ed088d05f6310817ca26310e406990c8a25f1cc4760512b8a2614348984621a25e2e7431085130a1a42043e587e7225610d2897d12f0072144c28690810f921f2c3ea87e7086a034c0b580810a26144401f80590756326a898d08121fa10d2881c5130a1a440a897c3c32032326a896c7cb0fce10cc667c60b199d44ae06d8bc08c430f440bec4731909025e75a809704a605f439b42898c420a22894c02500ed313e21884291585039e07480e701d6313a893cf6115c6109c56e5125a14e3aea891c66d0e2d441e05291068b2b018c2ca436786ce1bba890c5b30b62154a88dc66b0d453a7e39885f50a4e077c20d42379d3e08da6d5c2b7054a36aa88cc8dd00da250a88ac96100d6240a2cac59507792336038806f1199444653e8a4d0c6a29ea822c3312089443e2a1853b0b7544263158292a0f7159c83d510596060e8459d5103a10243f4219496d92da242c0358a1ea1ff10ec87ec7e90f99188e31286230e2d114635b84508cd3046c09280c68ccf19a43338552a1ef1cbc18c90eca1e719743434315862a3f82877c1e908353b3e8808ecf21f11236098848ca1db0d842d550e9893a16ea873c52b20020002872c3b91e12438e2c88716a1bf249c2da4f6d9eda399286dc3f7080143661078274a1af01741dd50d5827e05da407c7d12101139640784e49da3152476850d3823e071a867c08500a6016420d50cd877e017475d50c980b2021242fc5a510bd431e1b083170b55431632586a2a1671c343818612a15f1414852c6550ddd1abe2d985b10d5d045e0a880488223045c0018110a06b16242dc413b827618225abcb571cb20f0c73040958ace025268dc3011a351676014859c9993158c4f24b058cee33223a6c5950e99114e81a845295ff16842d28b0515fe13644e550a38e42148a850ceeb071d426e11e8e02a12f37f411e8e66a10b004400b808694ff29fc5428425150d41d60098019010d209e02c8826a0e70f0c1e78e78a01716342078b689b33015c807480f901e1f326bacd75034e366274cc56920153816702823d1ced37560d48115001202a26cccd99047a37526bacd75047a363270cce99047a386266eccd3048e3372833c20b1e7533767f58cdd208e069c11d8d9a99ff33fc123823b1c2d163e2c78230891329e42448a769e2b15741e680471e29340e83382430472340a833cd2f0476380264cca0b1932280a7b1cf4d1ec60942450c363114141868308e1b04763572830c247047a340a82ec0c301c5416e10280e282b701c40ad505192de25ca74ac3d3078e3a524cbc5a50b46265a826c49d0771412604c90a099ff33fc11e8d56a08f08ec6bb503f84120d8c7be5029848608ec7014ee7809e3b9a66accd5047a337a811c4611fd242027f9c55d1d3534068118ff3048a08e46804ff39fe634b2811c243048e08ec6ff501b8aba158c2b48e8ea01f163c11950038b1e09bc1194ff3847a33e27e5c23b1f953fc630c863a9fdf185c31d4feb9fd634ec11e8cfa9fd708ec1238e089fc7108451848a18e1a22827e8c8b9085622f2514c42114513f3e7e78d3b079e34ca7e7c3d507a2) (ReplayFast.packedGroup 6 0x3f5c5c740ff80d2182c0be85130a1a03fc1ea81d681ff05f42ac80690c161b3422680fb0a261434223880d1022204c3f3883d10a210e42ee80d30a663a9425b803b00b2020c22c8175188d023607d817d00d203cc30585590b2e14442868c79089a1b3463a839d091e31c407f83d51702402c0468b21163a2c7c394861281ff05f4127806881f705f403480f30c16144c28680ff028a31b41d480fb0865051607f80690c1605f4289850d08b205141ee40ff81fe05f403480f3079231b4647844d09bd03fe0be806901e603fc1e481ae81ff05f403480f301fe06be2358c6c81ff01a40be80f307521f643fb845708d61112079c559079e074a034c17d00d2156464083cf071e1f243ea87f101fe0ec464b8cb3091e06bc22b80f281ff0f241d4408d80b2143c28585110a1a123c849865b0a8a0f8c2088b4708aa03fc254801117dd01a6046817d0a1e14345de843500d2329c1fc8cbf08e611645f58cb3035218841d8443582fa1f843fb8434828b1f543f883a90762322a07dc7e90fad023607d800b02fa023423187fb0f323c840a28bea88c710d40be40fb88c605f42ac850f0a2232045de803109c22f641ca8ca719661f2407d87d5197e0ea42618c97091e2c6a07dc55909aa03ec1c744e1806201a43ed8394895b1fe4428446380160f3c1ea808d190105fe1578b36811b0e7c8478b6f00a212da005c17d0a72002c2b6808d02fe331c1e483d5192e2e5c01d805908c505fe0bf856d08b232bc226846b19750e762e383db0fc617720bfc60b07aa0f2429c817f073a12dc25684df88b2322a256c059212211ac2568447102244ca25bc459171112b62478caa82ff1554235861707621fec3f88799109611340bf847317c505fe019817e81371f9c3ee408d811a05f404d800a88cf0164043443587621164659409b81362ef42878511073210d43f883b117622b7c2278ae0886b182c289850d07bb1f94219409b8aaa0d7c289850d01361e3c3cb87d50fda0ea421a8c9701a6036c5cb83ab8076432204dc55506be00bc25b809b07b90dae2088ef886bf144c286860b08661fbc3f387ed0f3220e44198fbb0bbe14ac29686350b4d0236005856d0a7615540be8cc717720e64046835f19761134657846717ce06a44e1435f8a1e143457184e715c102360178cc7032e0d7c65d836b0f2e42643af8ca3015e023427883f486d700bc40b8fbd17ce0704632435f832e00bc289850f0a1a1b3475984e3194620543b0879921163ef460f8c650aa20d7c545409b848a42ea005c00b013605f45d583ab06d60ffa231d091093e021a1b5c36b0a26143429f83e309d22a321d5c00b190205f41b5853d0a2614341d584350fde1d843cc802f1f76205c8548fbd05360a945ea8c1518b230ac07c90fa888b0ec463a43ab801605f406d8b8101a60dac288850d15be2b8c25180888137002c0be8c79075631f46408bab080a1114640836b0d9a144c286852b0c0a118c04d843488c7143406980db170216f457184ad0111111641f8813088d0eae005817d18f20dac640824f8a26143430581d78866026e3f58811088d002e0be836b0aaa002c04d838f0f9232dc07d41d3888a074a07dc7c90f961f543f383a903a632cc64b848f035e03ce07983fb07c603ea0e9c5130a1a182c21941af8a1e144457a4145856e167207dc5130a222ba2079c51115bd026e005817d06d61554289850d013600c45ec80f30729026e005817d06d6026a079c7cb0fce10cc30584571965026e2aa85130a1a2ef43058445086501a6289850f2269002e0be836b01f6137c3e981af0f32002c5cb8037173a2e24231881716e9002e3e587e70a26143427084350866036c2aa802b17b2002c0348e99056e2ec42318ba080171f4c3cc88170f92155401587cf105a1f4c3aa85830bb641c403c823b0f32002c152846080171ea40eb86ff04ca1ef428887d50a260eac3cc8fbd1d6e0f6c2aa8bd91d6a0df437d81d303aa0c940a280f30016026c2e4824e828b1bfc37e885d0f1605122edc06b20ed160e0e781d50eea160c0358e99055a05622c1c8590a221f5428983ab00561e643aa86ff0dfa41c403c823b0b0605162aa837d08c218cc3c485db0dfa1bdc0a246338a6618cc43744e1a256036c5de44df8aaa21245cb8037072506be3e78811035e2e5c2238b8e835f15543e788110dfe143c0e981cf0dee14345e88bb5197e44ac88184df09c2036c36881af0f0218325dac7cf1022111c5e080db17692f4601587cf10221f4c3cc8bd1088e3ef415b8c611d32090c1b88c4a97a3143c2868cbf056e137c74c86d104860f76634837118a103ee0be836b01f61554289851117a200fc02c838f0f921f3c3ea87f110220eac1d884471916323c23183dc97a32fec1ee8bcd807205ac040453f8a1e29d21eec0fb006e42043e987991f7a42043e9879908c2205c1568bd106e22f3207dcbfb0aaa00dc5ec90810f921f4c75b87990faa32cc62a80fb102e2faa07dc5410a7e144c287850b007203ec010808d07ba329c051809f1dbe020262ac5130a2200fc02c83ab192d2fee069855517812f661ca8f2507612f06289850d086a111687e838e86d7155429c850f0a220dac5e083d1079e0f0c5c98c932122123c6578617088a1fdc3e78ef500622ee25e0c36b18fa0f2463683d5170214e4848848f18ea))) (q (q (ReplayFast.packedGroup 6 0x5163d787b903a104de26e81f50da903ce32686410aa5002e288850f0a26051400580f31665002e005813709d241920c8c2c11dc906362c483b8826f002c24d813682ff06440c6400b8752093c288850d0a26051459a800b0c621bf40e781d50dee2bb42ca83870922127c24e8983167e0ec40bf8065199a0bd41808b0515990ec6289850f0a1a2ce446088bf0a16162407f8f570b690ea628681450a26144459a849f0a1a05142898aed0a222cd400586310dfa073c0ea86f713060ea459f84710d92111c2228acc875314340a285130a22127459a438788e2002a127c00b0ad615bc29c81450a26143457683a916d205fa0a2c3dd028a002c127846d204d093e00581450d2a0f6c1ee83b10e0e1c0c38286fd039e075437b85110a1a2c7445c88bb0c62116c24f8911049e06bc1c383ed0766195c2a943dd87b6143c2868a9487b71cd40a243b1828a1cd41d8814500161a5439984710a1e143457e8511168e002c29e85450dfa073c0ea86f70b6a05fc032849f169e18c44c58ccd0c8e0c1c56343b18016189c0a287070e06093c1f184d312461cd4288850d163a002c32086470c621bf40e781d50dee143424f838793ae25f455f8b2d060e39aa127c41507623aea0d7c1af08350516269800b07ba0e1c1d9824f07b614342878145118a1bdc28586fd081e188c57e88c70c62073c0ea8471093e12744c58b4f16460f942a9856b0cae05fc5638065060e33321c3c50f0a1a0f6c0a283dd001618c437e81cf03aa1bdc3648ad1070e191c320849f158e2d3c57e898b05f611c42238ccc870f0f6c1ee81450a1e14341c3824f118a231c0058637083607a459183e50aa619cc42143878016143c286856f0ad60ea457e424f87b61434287814500162c8c23883fa828b0f74127844f0289093e1ee83db07c6093c0f28413206e0e1a127c3e307da0f741ed800b0a1a10d426f870d0c4a22e41c4800b0a1a154c2b7856b089a2b8c59586570c9a05fc55f8b2d093e01942cf897d060e093a26fc3dd0a16113c26781e303ae1c5c248841a87bb0f741ed850d0a22143c5a3800b09be04de1ed813689c30c4c2d544df87c6116c0a243dd87b61434288850f07ba2d1a269c46d0015130e1858f50896f064c35f8340891f0c6c103837a88c71624848444d8ad6184a223c3d1079631b20bfc44702fe31f21c3c0c503d2142c38b844d070e0ecc005850d117203fc2b586130fea2b8a226c499098e1052223c3cf07aa2e02222c301199910d62fe83b308350ea61d483cf079231b20c6c18d00410fa61f48ed8886717d476a43b183ca1044269435f8602279a0d7c1e9093105f60f284d2828b132c266870d2049023684c8fba80d3064c7f2400b87b601a4287850d0866002c57e849f093a262c1af8b4e80170f6c21980690a2614340058aed093e12744c181af167d002e005808d07b610cc286817d1d7610540f28387091e051426684ed117105f6005808d086601a40be850f0a161c1c38685f5093a113c86f84cb194632bc23583b118fa1f7c66344338a2214341ed8a9087bb13b458e43db89364194273850f0a2213e458d4145882a3aec24783b303ca134c07fc6b70d76154a046c08d0936023407f850d00d2127c24e897d165a2b8c0a28a2a811b1434288808d01fe2c72046c08d20c903fe07f83e307b6023428885130a1a419459a43db89360f6c07f83e30a26143424e8b3e87b703fc24d80690a1a0f8c2898aed093e260c0d7c145146103fe04680ff093606ba1d4cc93078631f21cec56513c506be287850d035e023407f8069093e262c286850f169e2bf41afca35028b01c40a241d3818a106a0d7c08d093a03fe28785110a1a41945a3408d8a1e1444286808d01fe06bc27c8b46835f144c288850d09d20f8c59a41458612093a09bc5110a1a2c7207fc08d0a1e14442868b1d09ce2c6a046c0690016143c285850d011a04dc0d7839d01fe0fbc1fa800f013e0e7c63e81450836074c2928b22828b143c285850d0e0e1c342fa90df09422c8a07fc3f9035e01a463e81370016144c287850d01fe126c59c8b4d15fa10bc49780c506bd03fe0d783f9026e02341c4849b00d231f400585130a1e14344628b39028a17d41d485890b62127c07f43a98a1a143c46285530a1e142c2868a350b76129434e86a1131618ac61f8ee505fa2b421cec1af026e0234034800b03ca028c1fa83f707f231f41af85f508360ecc874435fa06a3b5420d424f8dfa073c0ea86f71d8d075e388840f093106be22b846f035d074e249841103dd06be0be8565035e0ec43fb87cf1dba3bd40188ba0835f05f462d8bde81e7144c287850d01e505fe1e88b92826f13b424d8136828b161c3378552826f143454240ffa1de30da046c08d07d20fb4289850d09362c4a079c49b16710236289850f0a1a126c59c83e5164501a607f817d00d203cc5d580ff02fa01a4079808d18e20f6c75b883713bd02360be80690ab202341af40fb84ce1d32046c0ff011a03ec0be806901e61a9c07983d5170204dc30585130a1a205c3cb87ed226104de079860b0ab2003c01c8bd5056e205c3c7879310762adc779852b0a5a14cc29a8c150d9e31642a88329185603ac09b40ff88d6023604680690c1605f4289850d01fe11cc22c8be31956185c1d887f30fe21f9c4258433087205fc1ea80d31896) (ReplayFast.packedGroup 6 0x64c40a44d187c613423dfc03921911cf60f884eb09ba1efc40f87f28d071c2c38283570e7a0d02056c7210159123632f812f0eea1ec442c81591a361a0c0838822881743cc205848c908b2c244e484db15f9210e25d86ad8d5a3f8241ec43111e520e601a80ed10c60e52414c03b0109209e1c286b90d7a448240ac21304221afc1a24813829619dc61b4811902234cc1e68e7690230f1c1e28d3a901b0f3472a477987861de2403cd25078a34b23fdc3c707a639821c2c385114d1fe638686ea8fef14043e347f58cda0bc23f9c71d0a451fbe1ac85aa8fbb1c7c3ee46fb8692136437d46ab8e421aaa3f5cfb721451fa627d9064830f0d640c347e586b208047d847e386060c2452b440d806210323f0c3711fd51f7e1ae90328fbb167c1af47db853618ba3eccd491ef91f5e091831705911eee18b8f508f6f07cc3c147ad83ce1c5a3d4c56919611e2e2b286190f5a03c2176c66d05d9061e0c3833c8f0f00bc0488ff48f0b15a457c4781852a0b4c11647498052158c865821a8e8f16047c845358e161ba2292c5350a491d0612390468e7b076c1bd47298546391a37fc20106ca3df21c4c3191ea10e161c2838907fd1bf62fa8414828f0c4c33682ef05da07ac0a390030e2d1bee0bc81f50e421aac40e8819103621643dc877d1e4e06c414f82a714bd071e1008361038d1bde0fc87b30f6e346a36ac1fd1b591b2615985248d8f43f421b46c598320ccc7a946b785e21ab62c8867721211a9e1888f988d2b1094510413b80fe04ea343c7252189195e2c8866b2121192620f8ac88c7f17d44134633825e0c0481746278a7642b2312c63f0c92154a310c66b0cee0c72306c72b21e1095612c82550bae0d022f7c0310729176e4d78031203d173e018855b0af6068a1e0c5f5078116d62c5857c8b072114306457d827e30a22b7c56f0afa236c03888ca8afb01bc03689408adf27fc478806b12a5156633b8d4e8aab0a0c81e905f125114fe05285d904b114d615282b3056e36a2292c52505460ac471f45259ba20a846d843158cda0c52289c12f216e346a247c72f091d138e7d18ee489c3091c67144df8a8a14f42dd44d38a323ff2260c62b053112fe136823286570cac14c44bd8ace3c4209cc7210271124611f82410d0d1196118822f0a862d920a2c34b0289113639784e086cf141c1b3444784aa027443844458e32110a046c5630119110e111885e888317f484844358a86152c14b8eb08827104c52b83091429104e1818307145d0a2627e906481e303c414443fb8e22366417840a980620e5480e80a8876336ac72082a31bad0ea62b4855d1cb10e962b0855b0aca3a6a053c02f043e4224053408d805e02321c0c5430a7616da129c5490a8216da127c21121b107b633682ee83b315b42c485ba838740240e141d5847a2a6a0ccc563219633220a9c6971ecd04d62e485e2819740048454097811e1cda026c5190a360632025cbb7012e2e440268c7b005e012c0a980cb01a604d40cc85b90ad6330466289af0c5e1f4c14d82b7054a0ab43b08be5186a3134000803902d203e40cb812a83332edc017804b02a6013463d80cb026a162c602823918ce313209ac0d3176e181466089af0b9e1f4c650876112d242a460e40cb98f6145428d83b1080a449a026c09717222edc017804b02a62494200809717222edc017804b02a600ec28d8b7319220dfc28a851707ae25a460e8cc1011e158c2e4804d1f76032c3028ef3106e20fc75a875f04a602ac05780d302f22134042890d007e1ab439b84c103aa0a1409a84410e8e201a065c969183a33042e48563176e023c04b8b91005e012c0a9856d0a362dcc648837f0a2a146428b85b91226150c2a285730b16034c1fb8c0501560074027875908aa1e1439b8789088632b2026c08f0a2a146c3cb87930ebe20ec0558ef301a61814489404b976e012c6508cc119921e4c41d8969183a17242b185150a36177c64a8429086228c2025c0cb18f6012c2b384711989012e5db80971722032c63d89b519220134238804b198901362398be48097093c017821b0f2a20b43cb876d0f1e1fc475a809106fe2dac28a850b0a36075415b8741097e421c08a863b20f6013c026804b18c607c40cc87490f0e076440c87bb0f6a1ecc82c8aeb186a13ac5a58f5d195a30742248329074a2b62065cbb7005e15a410d87970fa226bc6604097976e0e04662856703da328404b802f04361e5c3af89691e9a307204bc969183a023c1278567075200bc5b585190a16146c11d8c05019632441bf80db07f602ac66087590b923f048618f651ec6025c3c486cf0d8e1b147dd82850bde15f441443db84be3d8a0f6c3d700ca2edc06d81ed0a2a078428d80e308023d821c0c3810753146428d8045008e12f21c0cbb7070232844b48c1d011e0f6c63d8465195a0e0c1d44381976e0e0404883db18f60ea61fd81d507510fee017873d0eb63c0a1edc02f0ad20f6c1eec8490fa61d8478143db8a32146c1e983c70092063464843b18a360f3c1e183d1009232445b98b90875311f45f243878ace26547f741d581da03ac0ea415380920914123823d189a2e4408b8153198a093c1c382b720f61694811857518f50e1e05d8bb6849f186430b81d5986a2d2c65641d18c2e112a0e7cca90435051617d82830cbe1aa40a288571801)) (q (ReplayFast.packedGroup 6 0x1de41d848038032224a220c0611005106606290670832110420b48258e5621a23d9c7b3038920561108f810b16045a27bc2010e560d940c4893b09ee3e923ffc0cd004113c628086ee83fb13c40c481fc8ffb1d3437885948b5f1acc37445ad8e221c1c35145298b5e14a42d6458d8b1a438a1c2c5031fb904ee1c2813a8c4b0e1431240f3870a03ca07fc38501fd05fe1c2817e83870e140e14669870a19a23d9c38520111abe1c286ae8ccf0e1433346c9870a448231bc3851ee518261c286368bf70e143044553870a17ea2a7c38520d1060e1c281828a9b0e14835440b870a412a1a2c38516850a1e1c28f9a85070e147a3413d870a04f2010c3850041094e1c2855284271b3429542038c7614cc4304081a1a2438421f40198406007c00c820f00260d14109887d06e2094c45884ab110e020417e882484a7084c43e801f00260dc41a282030032083c17f8d7101b6021467c4213868a153c2a0854d0a92084c17e82ff0ffa12ac458424f87c6098a109c20304261ecc44e8345049e007c1b1827d116622bc12986a90bd61c6c143849d1151084e1a2889905ee080c00f8213041e08441b88df105460a0c1528d95113a380c40a818706b622ac44588b308f6136c6fe43458406084c00c820f0026226c1a288990d923e6417688870606094c13e887d010220921a2c20f1136080c00f801900260d143ff840b11620c24129827d10fa02041b8882580d633e2129c8b10406007c10788af04a616841b88dfe8f670d5c00f43458a9e15042a6854911361ffc3fe42038406093c11185410a922094101824f04460d143d948258b76226c205c213041e0c3c17643458ffe226a126c3cf0bdd089611e8dbc8407093c11182130032150410785490026226c44c86c91f320bb444387e3040609f404085bb1a01080e127822311360d1444e820f04260bb44588f99110e1564454887b044a084445782530b421c7c7158e391b06102c126808f04051ffe109820f061a3e623f0c49f0cf10d16127825f0426083c2a4821106891ece00f83710032083c00980871a011b261b8801e868b0bac75881e30e160d12353cde9047a38aa352cd71047a360a229c1f508a519961a386c8828f1cbc0a345138d663eca286c7ff224d0cae080832a897b00bc25e44c38aba2bda228c4ed08a1031e1c2825f049e031a246c02d1ba9114e38e8874867b13b42294323869e3172190c24711110a1e288866484f70db45af4217848e3c5210ac1f10f65080e10b8215050e0a14773401f9146007c5a8820284c7031475d426185ea1bfa00fc01f040613fc451401f84c622b400f850d111607d4109821104063e7c44e8179049e0dbc44183210646259413d888711621c8419e82f50616226c32f848d0a260984412433d8406084c352401f915a222c0fa82130422080c7cf889d04c6093c126801f049e130c19e889a8987084c107855911521a9c3f0888d110e22c411c823b047a1c84764401f8026084c10882031f3e2274361801f041e37cc6b98e0b0ac63f1c14d82830546226c6cb86a70255098e13188ad04fa130a131c88d042608441018f9f049e097c107827f115e08242f58f7d04c6220c6f588710446226a131c2f50406093c4b2827b0616221c458889b044604bc32f82628d4b1954165465d88e234fa0fec1fd21a5160e38d85828a1f13a41f9433d84462232101c24f0426007c10782110026080c13e886f067a223445982230e3622040c3833f11161a94381865d0a1e22640a7834f021204ac6cb488190de080c459871b049e0cf4446822304fa084c107889d0d5219744408899050637ca32ec24f111a088c2f5836f041e09ec44282531162221c2d0865f20b2301c81c433d8cba0cf444d465d9136093c43785eb06de084c10785590d4e22344598887113a22a438d86a90a221f84458865d104a21642d0830921e51f86109820f0fc121c62a0820f0a9208446f5823d047238b445b8e2290df080c13e88ae867b084c1078211067e0cf43858d4090bf07741bd45838b0641023f0c31305d91a9e109820f0d4d143e127854f042615042a6820f0a9222cc3fe8207091e22141bd88b10cb2226418886351136088c6fa82a11c19080e10188ad0987153c2a0854d0a9221f4216889e840722cc101886f09861f8444644c39ea215042a486a10b75080e10184c3111a093c7a88213041e084444e888b067e0cf41a7870b03c62264179827b062e226c458888704461c6442f887089870d344454203911a093c39a836f0426006410782110026061c44082030986431c13d8081113a21f4455889b110e22c405b850f0302088c03581f70a260c8467b48b7862616da45ac25f1dd1225e1038f7c8fc3083c3f08d00910b084c3eb427b84260c6413d4883913222741a4888a91032264459834b1139093e44b8279049d09ee32882ca849f22d4442827b112e093c45b8881110522de13d8897049e10c421488be910b225c45a827b049e22144618427119122062128880916b09dc44b48a79c0208f4736487f880211ac1ff48718a9e15042a68549113d09ee39a901104f513a627483f690df006400980848e831d0466a48639ae208ec66b427b912e093c45b886304f622f421088b490c7225c43f824f116e108c45a424f819e180412748578426213609182cc9047383411d8d3e902b) (ReplayFast.packedGroup 6 0x444076885e81732e7c3668b9880f3162c2dc401b80f20e1426a801b0aea101200dc079017a012405c80e708e601e4110801b09aa07840f381c502a30f2426a870f0e120682073c079044202f4024801b0172135407381510ab607545cf827b020e066c23f8b4b16f909ee03c80bd0092088400d80e702a2075405d8b7083ab02f4024855b071e1f2c39d802700f202e428a851903aa14840b684af0cf6235a0eac4d50e1e1c240f081e7020e07140d0c6e70aed066e1c787cf105a1f4c3b782a70c32202431d81970d8615da0a8c0bd009201e4110801b01ce02e46438b83008e01240a882b701762eb20a8c2470052009c28a85191e363fe43cb867b0ea63c3c25740e7879a0f145c140bd80f202e41c284d50a32145c28d86a111163e7426f910f0ada21ac23f40b984421c3c384881502a6045a03cc0e705ea01e4024804d02a202f40ea847508e2116c1c58bd717fa31bc5c18c77029e00cc076804f04760dfc858874b0ea21f543cd87370ed63c6408687470172043c3c6819b03420a8c13d41d580f2219402440bd80f201244328079009202f40a7838a817b1e040a880e700f2012434c82f50ad218c423a845b017a300c5e2883903522e9205ec569071e1f4c3b787c90faa00dc1be85150a16145c78c810d15aa2d745bb8b8b03aa03b424281970336068405e875710b21a141d7478182a201e4024804d17fe21941c58b85029e2b520eacb77131e2e2a0a8c07900922194026815103aa31bc1e88b8483ab01e402488651112054623880e680f3039c23881d50aba039c0a8823d004e145428c869b095e053c0ba8079071e41bc3e5873b0b52182c5cc40798a2a1464073869b095e05d40a781d5113200cc2ae8151047a009c5c1804500f21d5441a85a90c16320a0eac89901ce054428a85190d3612bc0a7817503aa1e041ea8b828f0315740a8823d004e146428d83c51a2603a41e987c905362e145be879b077618a401f80170f0122662cb85ff01cd0ebe1d78b00911b135c4d145778a2a145c422857709b2135c4e7488b82da0e2a444c3c307962e0a432c1750717145428c86a1095d039e432838b01ce2224445804d08e62f6a445c04d18dd22261c68852910f159c1528ff0910b31cc4b48c1690cb0e2c3a2885398620e123a2c7450f5311cc5f6474586fe1c2438784d50dce146428b851b0ac611cc22c8bf1178a2f8436685810c2e1d148828b488e8b2f842598bdd12d22f1c2e48efc8d070e845a0438b871619fe2b1856719a10e2e08380e70716303433f8b4b10ea18bc22c8c868cff145428c8cb90d4212bc076814f02ea2e7c11d908705620dc4635438b81ce145428c838b0d4212bc0a78f5a87170adc019838b1806302c5a58bf50c32219c42987991f7a0dc45fc438b856e00cc08380e709aa145428c85170cfe11fc1c586a1095e08ec26f814f02ea11545c180e510dd19fe15b867f0d9a1a0c43385330c323f245d98b4b174d1a0e15b803310a61e6410f467f88b232d2073c0e71271123628c851718721c0465a438b89aa11fc5a5887501d208746438c83185a1e5436686190e7d08ae15982190f2a1e4c416883b0c7614cc7a540e99a263fa43d440e780921574341804909aa14640f081e70a3608f40738bc3017606a408381c5133a0f545cf89b5193a267c1d089a081cf012411e82f501ce19fc15b80330e8a08748438795029e20b422c85150a3242f45d940e7809208f401384d50a2a14640f081e70a1602ec0d4802f020e0adc0e2838b043a001c07580e90f1e1e5c3ca879b0eda1d7c416822b045a0444246836f016e07dc13d80e713d2219431e46838092157426a823d110a321c5d680bb0352041c15b847f07162d2c3414885809222062ae8af890fb167c2d189a690df3b7401a897e90d7115400e904e8f8f1ea42b48fe91a25147e3808c48870b145454284d50e1e1c2428b8889110222141c2888710d621f43e389d502121b9c0fc86310c962c9c28f830721691f1e44087c710de1364445486b9102221426a886a910f25ec49b48818a36221c44084d715cd220628b851b11022c420e3c127038d2226446888891270054042488d89aa079c79a488991121f1c437888b84fa109c46a48898a2e13640cb886f1103107c5704871895616f23e3c515150a1f1c0cb88808f8f21c428a87c71509221e26a89208f8f221c08384d50e1e1c2428c85170a3622244458723084a2c3c588897909ae07e458c83650dfe1bac3e382f50c6242d458b488b8a2a145c598888709aa1c3c384836508ea1baa444c11f110d21c628a851710de21c44eb488789aa07840f38517038a21bc43885151509221628a85171107220c5978b2309b6275a441c88313b6135c4ea48818a2e2202441c4d909ba2ca2440c87110dd21f628a8517133121ee15b8cb890eb21d45f882a5179121d615b82a3187521c621289d909b22c92437c5150a2e146c5888b1309b2274242fc1ab18bd1afe022804700351a0e0758c2c8a8f185c30c8c770a632d2c61643858a8e14c2186c2f105e60c3414b4191858a064219ec189067a0e6c1c2464f86161a0c76d82ef0e06217a321c64f0c86094a1f0c0c9019a102a1a0c299052a0ae430f41938ad61a641f0406983261afc30f83410a7e07340344869937a136c5634861803222323bcc2b71b4d13ce35984f28763))))) (q (q (q (ReplayFast.packedGroup 6 0x9a049d08d0879009e0138c73190602040468bac804f320c04a8c870abe25a460b85150a36009c06989130c0a3bcc0498836804f2eb40138c830102019a049c969182e320c2e48095190e157c5d68007136a31bc08885471d6a1e2412885730b02097c7ed8bfc80cf3eec017908c809b151429e85b8804f02440478884800f045c01382f50102006c02581eb0e12145428c81e10e2600a41218095000e11bc235845702ee12bc33d86a3009a02f42b390790a8e185c1e38c8c800f025401382430102006c025846f08d63a645eb8c8702aa009c12180811d32006c025856720e2054400386bf008e421c0248093009a11e45ed402781d2045c0338027017204cc1c680810036012c28a851907a60f1c257804908da115c0a7804d017a32345ed80ed10dd009e01480810cf61a840248027048e0f4c7fc406780ce043c05c8bd680cf045c033810f1759019e0d0801b009611ac0408fbb0f2e1d7c3b685630052006c025845718ee0e0c07681d118e61e1c8808067022507464b48f4d182d045e00d804b022e11ac5c1411796e2020408b87d30f323eec5cc41a18036012c2358c82833f14f42db41338102408a074c1e103d603a4083817716fe006c025846d02650546014823b0bd904ce62b80810036012c38485150a321c4c22b846f095e31245e7846b0cf61a8c30b8c41009a3b2c1e38c42822f26bc5cc411186fa0dfc637410f803611ac0254081821e0dc4040410f812a043c63582b101722fc2087c01b00960acc15b846f17a50206040809518ae0adc074c0b9179d007600e825a81cf003481640bd973e321c1e38c9c8103006c025809508de020205cc01b08de012a04ac01b08da012a040c2ab055a2fc200dc385186202540a7808100361c2428a85190e26054204ac09508e2006c05c80810092025408b823d017a1574019892d188102f605c801b010202ec5d440b9810202542ff801b0e2607ac0408095022e08841788049047a15741d382ab210e1e5c072876d033e100c05e862901cd025604080490aba135404a80b9048a043c08382ab153611fc0748530821f02e404085210176043c1568bc2821f020402480b9048a0254389801b0e121a8c2ae85150a2e03a4643868114ae048c093893d131a13644c940b980362ea404080490aba006c04a8c411a261f4c3b780b90175025600d84d503c2079c04a89b508e604440878c42822302042398521012a26d4024855d048a0aac2618a9b210e1e5c3ca80ed0eda20b4088819702661a0431e86cd09190256040871300361c24351809500922dfc5cf82ad0d02295c29b81231f110546238867c8267020402484d50e1e1c2464e86e7079215da087c1c50102054402440b98036146428b81a9005a043c05c80ed0a3e309a05cc01b01d6044c14f82a718ad025604080950a42012400d8473017231041e981330056091c56a87d303a2198205cc081012a148428a80b90a3212bc091847308ea012412481a1055a020404a852108e611d40248c8707a604cc0158ad50fa61f040e8c7552161068604080490492295c3408c8707a63a6205cc08100361c2438984750d4502560f081eb00ca006c08381770102135428a81e70e26145c04a868703a902560f081eb00ca006c0bb8536810302544298473003608740408227173102060e8801b10a611c42398095043a068430b80b90a2a14640f081eb02ee12bc33d838f087e21443af808104562f744b48bc71e9a2e8a040c1d10c2e1454429851903c207ac239801b012a05dc257867b170e25a40408b7a8457006c0aa8c4512d230447a68ba88343315c0d08bf08173087404a885308e611c400d80b9044e1b3462b815517e1089e5f6815518a5087642984710e121c3c26a86e703c207ac239801b012a05dc28a81e70a2e07560e2822683a307840f5885308e6006c04a817708b211c402684d50e1e1c2428c851b191a2f846248b8b02aa0744373898713120e844bb41d190a611642388cb90d9a32d204ac38510a60e6c1cc81d108b211cc238804d003602546218c9d17b632345ff82af0066075411c8386812b0e14429839b073207441d7821d03aa02541c5421d8066006c38981eb05e2214c22c8471189221ec65c8c03196a159c11c86cd043a08ac3c787970f2a1e4c62f879b0eda20b441d87470c7618f444381350c2a0c046198c1b0f1a0ca40728298875f0e14429839b07320744238874483a3015c7ce84ab010d02561c7885308e21c2438784d50dce006c04a8c570b320aac2e48fc91785025607685150a36185c15b809510ce065c42585770fe2074422484d90d050e3e42984710e121c3c26a86e708e6013400d85190a2e146c2598b3b16062d241d08c43193a2f6c15786170a5e12b4433438b83aa214c239847119a22fb404a81a9177d075642984710cfe214c2398471070a0e6400d81d5029e12ac1c58c5717e20aac076908704723e74606438b8d9a3d6c3d4885283ab0e1442984d503ce11cc0f081c508e20e6c00d81eb0e262fdc842880b05e20e2c0ea82cd05a20d5c14c41d590a611cc23885150a2e075414a887487170e1426a85170a36152c86d427b8052090c1c341d590d2137426b89ba81e33cfc078419b9dba1f2479f80eb033506860aa8b9e833718642bc85651dba21bc3e7830120f9039e3c680e508060b0414a40bd8f1a) (q (ReplayFast.packedGroup 6 0x2a7c4ab8a61154229dc2228a44915329841118a4491471acc013410382060562374d0b30dd10f061e08612913f408c699489d848608e467d489b913609141218d3a9137393c1238d20906320c412282391c112266674823b1b2d18ee396863a8317062c2a7488b92a629f453b83231355222630985f10be603ca442c3df181e3e6243dc23d1c0121d62d6861290df158485085de90d718bc72d48699e72348a433c49b140921963a686b690bf12bc33b8d5a812700bc049485388da1012321c6430b59212e77f884a90a302e4118484b99e60a1a422c6131d82215231fc72d0c1e1a3c260463b8c7e184a0ffc1ff016a18ea246c845091a273c26c8b029073082c07148319bee08f47274485810e12142cc48278672100e080829882ff05fc201434595e23e82099c1ff15e202d407181330689119e01d8466902b3f1425748119bf208f472c4809847238723e7c5f71b311bb639386130e1a1bb23e0c46d0dd11e363c683d507a239623d4c70522251e3669183cf1a591e2612c80a110622fda3c3d0ff0bdd1e0601b857b047a068a2e5c813095d090612085ca8c9319241cf476f87a21dba3b5c3d10ed51b1e36383928edf15a411d8c228ed7011411d8efa8ecf3c8423c84008ecb175c12b46b19026101221bc2530d62043c758409b881243e404d84368c7711ac0e241a18c76446c0d0475d88e60b4233cc5870cf11d460e8810f059d0bbe35882ee8e8b1ac47d347378e321bd238bc56b03a219621a2c0bf068919f633e8d2e823b047401043c79cb634bc1e38e628d071a0c0f347139c62412474b470f8bae0cc412b441d883a1044004422b8e5e08aa384c007077d1c061c1822e85e71c2c19682f28daf1b7436b419b83be35842a1819a8dd71c2c19682ee8dc7001c1dd44d389a619cc12946d78dc6009a35fc21d07791ac633a867104a51a562ea80268c8f191c6c14495892a12ba343c10f1d551a0e19780088d0318b4360467f8cfe34d41e18d328cff0f2c1e88e728cfb0f4472d466199ae35f41e38d7e883b018420e464f9a0e0f44712464988d61002323c3cf1af918f671283cf1c55059e31e81671a7518f60b383cb1cf1059e1e483d51a69057e0af81670011188e40886231ce518ee38587030d4518ae30290be8c4739e41e98d348c2f394c15b8db28bff03e426445ed8c8e0b422f2c6670101068e2ad81a28b9701142bd8f7a8b3305840b880088b1b014c6a545799ed642a22bbc5770af100b601687968b0310ac2c0402d805a1db43af8b668b03107c56745778b0215dc53945819da6108c546457991ea23ea2bbc42714ed15d62b380330dad15966648f0b042512c629985c1089612c41fb455f805e31fc01791008a8f284c50b841f1431025e85480970eb114567d489068993043c14a43159fc20c542c385ba827711ac28a80e10276132407645378842107c5ac45318842278224bc4970a6210843244531892e2b142158ac2899315b429784c90e16161c0f5838a8a5f183c76a44c989921c0c30881eb0b79132609d8015124a009c26484010a4317541fb44c98992009a28fc6d30a550fb61f688ea8a2b00ec044817102aa146c26f813b0ada16ec2c385210112443c28a860f0c2212a400a89250f5a147c28b86b321b5147e361851e899313242004521827615b428d85bb0b0e443c28a860f0c2200544928f2321b5147e20084c90d81146e25580888a33109c51045178a2e14645a0842312691466216892a8a2f246457984271611145643880888a170cec12e44c38d660652260c827004d113e0488066827711ac01d89251052113c2a48543010e081420080df02760fdc0518161001104ee1f5813a8967102476744ad8146100224bcab515621094559448d89ba135c4e34485831e062c010444f8076021c255838a888f15b4219803b075d11064718423085a28c220ec4972025100e05183f487db294c2168a4c87d3077c7f343df827e00221eec3d11e710ebe0e990ce87430e841d788df1446074c34a43af8856108447281d314610e865128a3711ce107c0e98a3282fb0fb435d817d08390e6e14683570c9d0e467c783fe871f113c1f4438b8ada16ea1c3c5691a25031e0638274870b099c29f438380be016c00442af80560f72153c03901610a2e35a835b0dd50a0e09e812510b509263908d0f1d8618ca11bc0a1001108ae3368d4c826f1aa41a68136844f04042a742198ac60862003c00708810876003858c83df001c88440b1800e02c20f5c0070bc905ce003817283cf001c22341e1800e13020eac0070eb9074600386228343001c872419b800e08da0aac0071e55054600391228267001c3b24117800e249a088c0071ead043e003862a81eb001c80340ed800e3bba05dc0070d6102e60038f80812b001c7a14081800e0a0a025c0071d99012600380f4804f001c38b4009800e07ba001c009000602aa00dc52d07bd001e28d80070092006c05d8b73004e00c4040856901722f6c1e183950fa61e647dd8bec8037012400d85cb0095012604a8081004e00d402483910fa61e640768cd11f762f0a076c0270aca012401a828b072903a63058ef28093009c01a80070102146428b851b07860f3c32d804910ca02546218c9d0aca3b740cd87d30f9e30bc3b7882d0e0232340768617022618e433d8766817b18a46124027821e) (ReplayFast.packedGroup 6 0x1fd458281e303ba07a44e84081828626940d190f70536050c30788610d1a0c342d985b1010210d43028a5d111e0bf44aa443590c229120a1c1a30c1e2184346830d0e5a09e42d985b10c0a17fc3fa84370286170421a829b0b2219f435f8b608b2318142c845ff8346183c13e88610d1a0c34396802704f21d9434b8605149628c42b78cd71a5e341c2ff803114cb172450d4a4b834616cc13e88610b62183c396868d004e03fc04090f7149614242b78a851516414c6954a4b90c2183c522c72d0d1a009c34b840507fe1a5423786c90c5a0b32518c56f1a4528b6399896b84fa3b042864969892a0ffc3098ec1117a005442a480d9cb2203469145bf806216fa4b1c03112a317242df4939813e0fd2434c27d0c0a17242b785bf1a450f7643483dd07863494317858914591afe49c8868892b42cc3b18ec10d7d068e0d1827d095e2c144ad896b12a1068e13e8605092a34040d1478d84fa18140d1c78d0346237a24ac96912c6183c3028d0310d2218c887856100623bd43e6883b1de627cc7d58494945b054c14d85fe892b09e41b989d7092a1a0a4b1c6110c1e09f44b1896893032a14479842d14e125a613e895a92c721a42b784af1a422c1431782b1053617fc23a8ce68883110428c4939806e16fa2e7ceeb0729068e49c81a301b6348c2e78cf88347335c6be802b034635c249ccd2d01b6360a0d1c57b0345248606d88da8347360c0d18d7c8f3f1e7c2f74413882625a44b1830513010c1e1838939124128ae26d8b4e945311bc23682d094432254500488d89ba223250ece59048e348a50dc5632196087a435cd31056e339a2c8c59110d5285e156829d1a3d284671a82a51cb90c1e1838920831b43340c648c193e6340c460886890d72d8443549f39bd208ec6834383802e0e0a4f6c5a31545270e4e189fe93d32a2450082ff14b9279e2eb86c08b2b02e445640c3818620e2178c59505e1278e07e829493c31ccc76049db840e1ccc1bd49d9885a27fa17dca0d13f60bec4fc49d786ea1c3c01349d58b121c224e8c60f0b621c244e3c41b0aed266e66b82471b050bde18282f714c9180e01381170c05223e504888f1336283c4fe81b3836607d24e1c953061229ea4adc9ff141210b446d495192ae254c21688ca912b2a24184895490df106c0668fd88c0325ac4ad82ff12a11646681886f10d10ee608b825285e32c141dc88950b220bc2067c601019e09d228cc8df0a32288a232c26708c90e0e00a8195070526f67588f7493773eb413f4035805600d46734975932a09fa4b9c9730b4225d22dbc56b0b6d251607e829889db065400344d189da134208ec129023924de13c874c860f0c1c4a682fb12890c1e183893692cf09ac77145ff9a620a9415b8d170bfe339a4b0c1430fe9253e7ec801708690be64b082f905ee0c0c4b3490584fa240a3f1c9050fc6256c182894e936b34ac3668d2e85f3251c17c8a1a934b26944d3c9a706060bdc4a849a792820be44fd49a5929e27e417e8a4892c32aac4b082fd1425268e39985aa934303f414b499f8e5e16aa4ccd06d039a12da4cac2090e5e0dea49cc7e3060a24e24c9cd751c0926463048414931f28e421888e8931b154437847c585661f12290c40507fe1314290498b949a262652a842b14a5261e2378f4e930b18bc746421d843a0efa4c1c93502120e8a29bc537168a10ac5a0444f9cf6113c6c3497f847a39fa4bec4f9080925ee4bd8d8b035635a24bdc1ad034e374a10ecf53043906fe0df81b9001125e654e841f151d25de36d8116928714e47da492194ae248452b8a110602250a4b7c2971d8a07524b5cb9505fa29924b4c41312912486184892092bf27fc53d85a114f124f66de82a31c7104067af80fd820203f4004493b8d2a0fd249cc2f712d524de3f182f9143924165068be9128117462e885d5012a0e02392c7250d45228e39588a28d2b174434a48f5920a23d249ad05112de261420f8990925f36640e9492d8c12074a495c5c90af124a65148a2c920b3cc448f84271629109661e8c4f120a109448340f381e616b2493c4670275248e32d90910bfa098a471c8e314e1248617f895e921b00dc486491d9b9a3a1c73e8817213a427a1c8c5430a76152c1c846758cea3f6a488c6d3035a439a2dcc5430a7616e2486c02f006635a247ac91d162610a459548e3950e10ac542483d950e20f454248d7a20e12dc85345319e020432274c4e90809067e2a2819e87470e8c4e4853113d921f643e89f30b4a269246ac609083523267a980b8918f2a1c50085a11511231646282b1054236ba462ce3d05463732457c9a914b20d3452544c18566408a186c72d09810abe1e882ae81d3155c074427b855a09ea138c13f0619070e00f81c2833709c40cd48798ac604d2287c5d90a1d111e31688ae83eb07d443c438f8d760e3a0bec5f902f904ee223813a897318a425c428b8e560a2a0c9c2bd0325209e31688268a231444815413986da04e2461c2b105663702460c5c910dd13a627483fe8a1f029428748bf87fe0fdc45ec4ed080922ee166832b05a1224e00788928e6f295c4b18ac115722aec39b8aae917305e482142ef85de083c17548b7a202400477b44d389a6009a459c6af0129222e4458a4c916340847934453869a114a457c32d052522b61c18232915712bc22e90ea888b))) (q (q (ReplayFast.packedGroup 6 0x231c4c2422782ee10141ff846d0146215c113884c82ff05d40bf4275880a293c5428a43150e26b45448a5d14d62a0c2f587230cbe0d243d241ff854a1cc20e1c4bb04ea033c784417f84fa12ac2de8f3d02c612a424f8177040a416c0f286e30ec612220bbc205038605fc0bb807f00fa047c23588610f6505de08f817708d6216a0bfc29301be07fc149908f0a8214ec29c827d00fe01f424f84a90b3242440bf8a7e83ff11cc14981610956127c23584a9073201fc03e81c308e2081406f800903fe215c16680fd095a00821dfc9c7212d07fe1df80df02c20814004827d121201fc03e814f0c92028c2a383af160e400c30e8637131607fc2e787688a8f037c0b082050012028c13e80d31316185c16b8547074200642a780fd09121a243b4454781461c1c42a851318310efe06f827d121201f4102814f0cb6210c49184bb077e0f8c2a289e3131609f40ff88890ed10a4e10281c315e205de239817683ff1ca415689c4838707fc03f829300fa081408f8371038507fe149811f03fd0a4e0b68292899702542de425ba0da154412d86bb09950d0e569842115990a4e0ba84a908d6081413e8c6705260c4413b837104fa3cec05a870119ba0e8a149c31702ea058c254849f08e20814188827706e20de413e80d31e76038c05a8547017e1b8c29283a105261c34771834293871be450749b7941a1a244ff49098ada2422444c95f0d1226dc43e45cf891a222457f85cf138621f24e3c2391c2d271671b8e671b76425c54d4909a06a04ea0c7d0551211062e0c7818a9387136c26e8a34896f3c8c16f84b69383184434a48a9915228224d4ca071412135c50748a5935223420d9ca8b135a229453581b3150904e609c89ac936f2a7c26c8a98825706d4095413994ba2a0c5448139150126a647688f911f623dc09c88fe92ff27f450789fb028a28324bdcce9048e37324bbc97f1c0d25a604f88d4867b218419e496786b23fea12ec5d904b918361ad860c833707940cd42738ba609ca3c4cd610f1114462c4904c86db0db4288490995422a5426d89b0911322244f789f709ae27aa483c617171a3a82481c8c3035a06ac6b248e794b226a426e8a5291bf259c013411b824a046c01048899112137426c8b54918736cc72681a91af507260f181c8803b0074013427384e63582338c5450ce23ac230bc8df1186185a269c70509a5237e15582a9055a3742464c0fd05211d0e6e582b71d051ba63a186e915691ca63948de29053015c414417f83ca05fc20b48758de21d3443a47658eca106a3a1c743121210b45644743885e10ac48346e38e861b8a311c1230c4523061c18232912b036c64a488f863616f2444ca2b16b5221e05b8138910b0b6c8554875882e1054066900e90c70b7416f83390f5a0022403c80710c521a64db88691382273a434c34f06922b5a431c2b3101b357c11d8e1c900f0acc3ffc247047a34123fdc23d19c11fe646f8a250862288a3c6c42d0856239a3b2c0c90ffd1cde38387f88e63274c2b3821f15de221a384c0fd03c1048e15981228c0318047f546e9920610c455941bd837a06dc00446c199fa08f46a1433980120ce44d045e999a617a44bd83d31bbe1afe0d38d8e874b0e942b3855d1d2119f646482328c030a841598d1f048e3922250c4a1077517a669c8e7507a639fa2e7ca3f147914661188701104e02e2149c2931d8a07ba1aac7c306a9134e385871109a50cde7d68eaf019d0976052833704b913b608f8f7e89d3173c2ef44c3846202e435a8231045e1c0405c8015002e130a091cc211d2a3a2c1e68e90803b175c19b801d03c100d609184ab00691256307830c87c31c9c37443339392109c4e2421d843a005400b84ec82470ccc0918d0114010cce4be812307c2048c199827d0e663b0428c43e18e6625a2199c1231a010bfe4bb8152824700d4254812285f72eec2954257950a10b44794237813a08da10cc52b1e160862091c03504fa218410389db09be0ccc12b82f709be443c01a820713b6183c13e896506ae127c09186791f1a0fa408889d50d82106c45e850c85ef0bec17b8a5705fe292212bc035040e276c13e886109be095c199cf9921aa0afc2378885080a0f8428642578666137c01a827913b618443078605093e19e44eb825714010cce806860f092a137c01a820713b609f424f8679022213a41b48333080a275423783e9138d13a608f903102ed1256887803513b60d5c26f849f0cf2044445e86c087bb03e40ea403587ba00d2079c6130be217cc07940818c022de201ac081006a19f424a85e90e623b043b182f113d1125639883ff1d821ea424a8695002a13a233ec9c30bd1193e40687fb100d17a601a8d010f190f76253808084af0f7446040358102129c04080350e6208342938f5108da11bc307827904fa3f4c24d8fc31e820da418f82571402340c44a8a3113e61ce443142579ea20da4887820d0b2e275c29f832f1f56354c2c387091d76104c53885e90e6d00d604084a7006a02047e18a20806b0204253803483473f0c500403581023d44398820d0a4e09f40d1835704f211bc8878a7104ae19f43278a31006a21a20d1c0810e624042040c1a301021cb443a81a301021cb443088888bff33ac73886d11cd1164619b89e6886b26ac1a68a6882871cb4430830d03a902060d1827d0102) (ReplayFast.packedGroup 6 0x39242ce87910e76091c2ae874d007a1686721827f079a18aa242c74d1c8500fe6bc8fdf1a3e004c725874d1c863f7c68f858b04620c2c14d8fbb0f2e1f442b182cd08e639041e585ee8027392c2b184851fb21d34009803f1c8638ec12180db07963c5a242ce4b04be099c7b18e208027162c00984850add06de29290228157183c3b240139c9600a406985e10ac6188c03380ab0eb23ad43008fd906e2016c10485a10a4a00240db80128c03097c13386008c47024404786231c890216042807d010d1a4606d8f4d0e9e44a2311c3851c41180e02690dc8c030944710424181b609022d0cd791c7e391c36981ad077e0be471082010b41179e35081d88ba70eac09d45b9811e1e843ad883b21ea02bc1a681348b072c143a684e28a6b1c1429a43b98dbe1b640e883b88a8f09f47ce84a1811200d2036c06d11c112662b6807887af243477a43bfa116400409a43bb91d6293403789f887630c4410389e2867f425c12283be81630d5c0ca401380fa004c058433b90c6278a17cc33b05f226c219dcfc31359056e098815a85f326ac2a3842d04fa2342176c7210e3a2a9a117c7c520e5079e2eb817ba0ca05de13e88e2807b00f44ff412583f21fac0ac411d83ce0cec05085d316c500f6237906504fa05da009c013023a0dc401c803d001a0bd413e8c67141627fc4fc81250d3610ac50490670942188a092c9ff04fa282c5068293024a10ac504412584fa282c38f807d1282419c50186f510cd048e2e78026823b047424d812306e200e413b874d04fa319c0928fea8253082479d4125807204a423a880702ad047601c8123001a082479d83ba8027004c007800d0239048e01c8af104fa319c1b8803904ee00f4006807d02f60bb42578129024a11d42378313045e1d047f58cff035a055c09189aa85db0de44c3417b89360dc401c8277001a01f40bd831906261a4434d822f09320734300815682f704a4455831c82af09f44c5404d809a118c13e849d0b79053634a8602825b411446f404d84fa01342de8a8714e210ac2538a84809b09f42dc807d17ee013449388be809b09f4633833f007201f449380df083609f476a856b009a16f47ac87071f5a3f7c58380e10b2e019417c82ed0fea04b41d889a102ae1fbc0a641578e1a1c1c4ee414d829a0d1c4ca414d894e0c7c0a6840509aa106c2f38b071eb23eb403e827d0a7e255c53b8a53153a2a544d8817715420c0c084817b0ee6160c6cf87391b69053620284d51eb20f5c583871504fa07e40a681570ee21dd4402881d0a461fcc379872316a620844fa414d84fa053439881090a8d053603e814d14990ec6176828107ae228414682d1068e43dc25383b08e2b01f413e83fa876301f413e83b107f7254c4ab842b12b10ec613e83b114ee26ac53e873d14d10ec61d883fb13622a5455088b11f990fee2158aa50e7a26ca1d8ca6d085629ba17cc33f0072037c20d827d1daa15ac02680e105f20b4416683570e290be606f841b04fa3b542b585bd067e00e403e8927080a013407089e3094e403428182f8867f01f404380df08360384076807d124e101413e804d210a16f43868933160e3eb4281819507620c641b88313202a278c19f43b181be106c07080ed00fa249c202850300aa09f42de900d094e3b542b5804d1f5a0fec23788bb13c60be617c83b104fa2622398c42b14a90be617c888a8e5329f419189528e13159c2b48e5c8dc711ac723435986b2266235dca19085a237234cc56b0d3216ea030c49300c11a26572890b08522b7233aca7911e210c453b46378022005c04244bd897a379230ec2e3046117ee3ee8a668b231c842c845ed88de175e23984048b9f175c12c45a19d4e3dc40f345918e462a8a2a7c56d073d151e2a389aa8a9b01f413e89828a8f10ac4d9414d975e254a030c06102990906305824082bf0b740af80088a83293453e8a5b028a29a2285c10f0b22009a284c2ad0f8d1216188823085d70bac33a8fa6881707947899124880724a450f43df9212420a1a2c2450486350a050c0a10f5a175c285433790fa26744e685a1139509d677689ae844f1c24166420584722d5a0c5c98d066d060e2b48e92827304e454240a381460fca0bfc6970b7905de50481618856282a0afc0a1066a447c4d0411989a6126207ec0fd023101f60af80df00fa1664430818282bf01f408f834482431c1438587c12009036635a87f6818325fc4fc407f8c9613c203ec17f01b2007c03e81e9017e030420580df1f4101f682d80d900fa08141ef8121095205fc51490a5044d01f6090905b00fe036400f807d090a05fc0b585990bda100c164412182fe416c090807f01b2007c03e8485040a0dec13b87051eee3e9c7ed85451341048682d807f04fa12ac06c801f00fa12140b0816b095205fc0bb85fb04ee09d42368617131504664f18ec50991036606c818b01be166206cc18b01b20d14090811902be200c2a640d982ee03641a2c17f0689062e254818a85270a4c4db44ad8472383a0c5c18b016a2594113429392be1a244f6422784fa078c255829b03ca05fc0bb82270a8217ec149418b895a02d413e8541031614241b4454180323f444484509895602d40f181e50bf60d6c256827d118e293c5008a89150629ac4d68a85060a186a256c0b502ee40341b4886103150a4e2de88830a12)) (q (ReplayFast.packedGroup 6 0xfe454340219bca0e5467a803b004208f40418d9c80433794305839519ea00bc01d8cc9161606643c787970f2637642e485c50b861e6c3f8875f0fda20ec02c8da50a56084405286cb00420394299852d08b2377425884490896101c24084db09ae12d421c84bb015e035c06e8d9d000a0db411643f7872a33d46f2823d105236721cac3951bcd0f16048802501b6006c60443959ade3794107c2470227120c3c8873b07aa18aa055c113015633d413e89211add044e0558cf50226090c6e04113822637940558cf5013608ec6ce41138156091c67a40ab84fa08846f2811300b2015c6ec8d9d015608f42984113841e376408980aa841f083c13e83950a62375a1cac20f0ce21eaa107c2211bca08f449b8d9c8157375c1108de50aba18141e280ab072a25c2055c2211bca09f41228fd71b81026e1108cf50136097c1338da51bce3d8c6b7409b9bce1adc1b88dd10b163f6400b8015001a1d346ec861d041e181408880ab1ade088467a83cb01b6244404d8de31bb613142e883f68d6f01e42de856d17e517464e085d08d0708846f286711bce19f63058a788ce30f441e78cf504423792315c55d0c163af40cc45319bce14c41d58dd88a6308846f28b0b1add0e564078832852b09e412c42218ba6375c2b48de70a6235bc1108d9d1fbe03ec12f8da504a21e8c75a875f0fa220dc2c98c9b2101088602685310112118c0a086370cfa1a0c2088221072a3f5c25184a50b32370435b84df117608e414a862b0d750e5602680890d06379c2e98dd70ad200dc1ca87ab0f9a08e441d8dc10ce209e44474671911e181477986708a6319f420385d31bae15a401b8dd91f5a0f0c7ef83950a623672341cde70cfa1bc46ed84070ba6375c2b4804d1dd23bdc41b8eb721f235ba33ec04d1fae379c2e98dd716e637641e180370ad20e543e48eb50cfa36747ef80570452097c6d282511add19f66e082390f5519c629f8da48ba701342e9462b853a004a311c4f9095d145628a8423085a2b0a300c1e503be07121d6c1cb05f1006e75b87d5008e102400d83ac838712ec06790d7038517fe09e81188bdf1ccc13c867c8a83150453d45cf8bfe394c72686cd1ca1121e0188486813b027413985cf0129105e20a8273082d125634684948b530914408412b83c61a0a07bc0f70255168669882a51a2d1676104837a8677043c19d4593805e42a22bdc23d16150fc614d83f10c2d1386305887a890b09f413b837512dd10f6164847d0595089e39785ad0456089a147c28f0ce10e9e385870501721872190c70505be13220c6c365215d05764ed827e8277015c089c03b0109020e02b808480ef069c17c403f8b7a3e7401a4013802637d401f8e4900ee347c1ea80451af2036c19040779af200fc7248077007a0f3c720803b0792390c04181751c76004c6fa816b1b6215740ae8e4b0f2620ec3cb876d055600cc0a7805910c202340748e451c42029401080e50225020e02c808280ef35e401f8e49002637d411e857b0aba01dc2d488350f3233247254077807e39243058e4a807b00fc724803d1c86004c6fa823d1af22c2c725403d80ee00f47204077807e39240098df5047a220201ec07d007e392401e83d508ce347a01ec07d08e6119c6d880d3002637d401f8e490aba347c0228fcb13e200f2027c0db0edd00fe0098df5009e347c022823b007e39042b483d1074e3c1a01fc473007d013e301803f807e013c03b8d1f027639042b6858903b214bc24e818c80ef013c01f804d00ee0eac1ff404f807e36c40098df5087a347c02683ab009d10f621e8db1002637d411d813b1c820fe46bc8e4b1c8e036c2b18f36887b36c40098df500ee347c11d813b1c8235e406d8e4b0ac632240d486e28277004c6fa8045047636c42b483d113e200f474c40779b62004c6fa804d124a013e7208569070e1f4c3cc815d1fae38ea01fc0131bea390c0278db1006600fc68f823b079604ec3cb875300ee0e9e06d8d788277392c6648d78807f36c401f8e4b027638ec10bc27d1fad04ee2b180131bea390c027803304720e9c3cb87d1042e347c09d8e4107860e4a10bc3cb13e100fe721803f1c82085c7218db10276347c1e58c671c760b341558a12842f004c6fa823b0276347a01fc3c3007d057611c83a6807f004c6fa87ab204608e401ec52506e238ea009c03f1c9200f40098d1f014f01347eb40938f3e0942009ce4b002635e201ecd791c7600f41338e2104be029c68f80571c96024c04240a79c96004e01f8e49007a099c710825f1e920a6c009403f9c9600f41338e2104be00fc6bc4093807235e46d882ab1e9100fe1288eb5106e03a201ec03d041e057468f8fdb155a14e42a183110e8900f6049803d1af200bc01f8e490aba057468f8aad04561f8c71d80a706e2388471f85251c9610f42dc8792814f057468f80571fb6164c6cc80931b6235e4311803f1c9215744eb910b1c7e14945cd81a701a6029a049c0931a3e057601f8e490e9a390c24184e10f22034c242409380ae3de201ec59d007a024c10b8d1f02ba0bac556403d8b3a00f468f830b1559167616783710599024e14d8d790c4600fc72482171a3e3e4c0698092842f0a6c01f8e490b3a034c10b459d853600fc724859d0f22121639d85a0842f085c24245a1807e3924123855d0e9a168201ec29b007e) (ReplayFast.packedGroup 6 0x7c12188991b663e7424c868f0a5e0c342a840af8b2e02bc4bd8ce91b9e044c6b340af9ace04346e180af1b9e0eac4148dc50af6365a086cdcf028237346b3824d0f9a20ec0748da10f961cec3e987990c160f3c1428ce9021a015c2b087ab1f76177c29582450536099c29686c31b6608cc55685a70a72151416d867b0cb214920b7c5612172211a0a0c28519d2043405389310c2e18ba049c561012504366cb8dcf07a605bc6cb81411b8a0f4c84087c90faa0434203828519d202bc0538db304723d44220414187a600dc6cb8dcf072605040b7cdcd0293182c3c041418fa61e643e48eb707a6365c1428ce9015e373c231858916e6022431b8141080e359c3d590f91f7608e46e3829b1b66402c208816f02921a640db41498292097408884ca87a7365c1428ce9015e0f3c6e68221078637142318589014e128c0a98db30c2e0b4411c86ba850b0a146e683d300ca25ec3d54285805601946e7856107a20e4c3e6883b050a181430786110f56090c44c8db302463bcc6d041238452099c00a83a702450a166e783d100560e4c3e48eb50f5601940578dcf113209fc12f82671b4209446b3423f8ada40d2057c0af1b9e0a1467483ef0c1637342b6827d00f2365c6338db3047e0fd46e283cb13fd0fd613e903487df01f413e895914f201c45054285815e01f413e8dcf009a37343058a790792119c6e240af9b9e370c2b080af07de013467488490fa61d8413e80d31ace02d47a68da1050a1dac6cb43ef9b9a09f4057867d1b9d02be0578dc2878b19d465e88fc815f0f44057804d19d10efe1e4840914e50ef61378fd88257099c387837306ea04ac2ca43b7805e158c1df43b3849e0f8c88b42858b16099c456820904fd09ce1398122812f15e41428096849b156c12643b184fa1282195c569006e086c1958796875301f411243a38b1626f2112c04d10221a9411283cf0ab600c402680d3114e13843638787080e147401e4225809a1a9484280d3114e0e8c202846f102200c411243a3809a42140698a71114e2044352803116ae4064112c22518b639bc317822505360ac449e890f10620c7c194892b1c5508961128d94871f1d3449741ad871e373c6b681ad1bc10e864b6806f00e2233a1cac30b14b90e3e1c781ab034e36421c7cd8903523a021b6c36d035606a46c3436d8d7e39fa1a1c1a71b221b3c6c9433986ee3cec17f407581b600943aa876100ea0014782432b80621f441cb405980b20212190c3f911ad0bfe17f827d010e0de41908fc5150d0c8617f827d010e0de47e28d4685ff29c413e82ff09110c3e170870085ff0de47e241a188e20682132c5eb04c9092e17e822304950bc618787f485af1ce420687b721510b5653f827d0a190a9e03e8814825707940954263862e0ec212ec711064108b602d84be8443013404441e7929e3dd20ccc6e105fd05362b084e8829318b419c4133928201f446d40f78266037c0588ead0e1a26e2077cab31562125c213890481db08dc12c40e587ea25a41f740e19206230c6c081a71b7503762698667095d035e2359064816309f4244827d010f33bc4bc403d807a1274043803d04fa29fc03e80b105e21ac2058c27d05ae021c01e807d126a013406980e104ee2ab424480d706022d5c3238059077a0ea42a187890c7a32542c988110ec21f4c1c34087807a00ec03e8087007a02c403e8467093a356a06bc581068502c601e86770ce602c45b4866b0e2209f453f807d01a618841d0827706e2035c43b847108e60e8c16b8935059e0a0424484450a6e1bdc2c040b1807a19cc5b4827d0cd60b5c388807d126a034c0588309074102c601e827d0cd619bc33b870514fe0e6401d804d00fa08241bd908517ee41d404284d301da0e3c19580b1092e03dc149893c81630d8405840878292021a06bc70b0e0a3a2201ec03d04fa01f449a80d7092e0c0c64c40d780fa037401e804d095e01f413e893501ca035c215841f0b020bf451940d781ae0bf453040e58ca208aa06ec27d0911035e7f18a36807b09f401e849700fa035c06e827d0cb601342398b570911037613e803d092e0824026807d01ba037c2578651132a0d5c11340dd84fa00f424b807d01af0c64257403d84fa29fc06b80dd020e039406b827d14fe037408387e500fa421414d865b009a12245ab8d15056e0a8c24284710079037606b827d14fe196c02680ef01ba140c2eb40ef81de03f623781e681df035c13e8a7f01cb0dc468a40d78536082432d807d0a9a037c15384af01be09dc13e804d01ae0dc406ecdb709120f246de40d78e5e0a6c104827d132a0c4c07e869b0a4902be6e183cf1b9902ae37885fd082a0ecc1db82630b1209fc39983c081371e343fc4021815633d40108dd70ce202bc6f2809b0f5502ae0108dd701561a0a04dc23b0486367404d8dc0815f00846eb824707a61eaa010c0210ada02ac0cc869d0d1a02bc0728dc101ae00841108cf5008e0f2c06e8ddb078a35ba06bc021044233d42b680ab047e035a06ec021044233d46b780db0796011c05591290d221d2c6d287d50f360374086874701de101c16a825f002609740a64199804202ac2de40e5804202ac63340dd8932367206bc0791b3902be81a8dd8804335bc6f380211bb600bc6f2855d0c16426445b83fd01a60fda010cde50156379c30580211bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc0cb8db90b6e1a4c14c4005800a3592005c08f0ad20aba002cdbf071a0014048862e800b36fc0028dbd0062002c0a685c70b9236e46cf853f04f229e2005c3c304e636da002c38d049a1f3441d80051b7e03a40278d9f00ae277c6dc80a5221900165e58ce7048e0f3c2ad80db0f0e09343e5873b0fa61d54294912900f600140208043024a07e4054819d0015013e6da8d95079e0522015c2d704ea367c0278db5005636fc1c987d30f32065c23042758256365411d827505af0f446da42758f5636d2027cdb5005601940278605006a184430788611b7e162c0e883d10b820532027c56b1b6a1a5c7cb8d95009e35920cbc0211b6a00dc0e68281070e1f4c3e68761107621e436682d71ac902466da80210ace185c0e682751b3e0ca42a88db9135e02442e387cd090e20ec0cb85e30d860fc213acdb50042159c30b85c904ea0a6c361840d0e72065c49f42df87d211cc01a42dd84621c04362885085331a2c34a81d084bb027443541fd81b6158c4f28f170f2e0014860419985ea18448768198837309f42b684a08333066430882f5060e08043f785ab04f207f449b858b115a138c0dc8f6f095d07f60cc82f5060e2c1413e84af0112035c01a41998c22183c2d881fd10c20c342d990f705ea09e40cc82031d622692101c60f10c20c3430881ef12c2050a0fec60f0e1607aa0f3c6af03d5070e84d8e6e83671b34101417b827a09141e1817a825b1bc40e180a5025a1544197841c833308c40f38436828b23fc476814511f504e63ca85330e7d0276155809c81df145407740a788ea11b405384710d2e15ac0a984df0a8e12a40cc865902720a6c2c3811106ae3d4c30288bd0daa06ca09cc69709be15ac0cc865908e2029c2a384a908b6054c24f8931062a17cc13e863708ea11b40fe82c9053241b4308825d0b3202cc202813883fb029c2a381710b0e07f43ef8f530221066623880a70ad61a5c2a38199112d0b6619988d2817302e411942b58d2e3e5a145c47100690a1e43082868017002c6864285801624520e3c00b0ead063637086db004d035635a80d483130f1433a842d085e2a720a2c721119619ec0fc82d3025e0c0432f8285103a428c26a81451202062417c84d911f21acc41288eb021205646aa87710c621ebc1458ca51a35062637f818d0639051685184d505a607d426b82f911f206240e388eb06b2051447742858cbe0c0409787210eea1ec442c902f05b2124446d427b867614920e8c56b03a2094a139c58902a5086e014823b043500b60d48817056e00b2134c0310725097633c8827004d08be2548220810f021c244403f8c0600fa109d0b31e19081626a906483af0d2445c41cd839a00841518012839b0a943bc418f82f20c920bdc2051c2503f607e86a4827b20442d484ac820b08e41228e1a81fb08e41228d76803305d4044817506e203f4082801902f60be413e8319052609dc17f8bf7018a40541858aad01a60a6c053813d11c64194235899308c21e5c3af81cc82f70a240bb413d84fa0dc40828319052609dc1858aad053603f4053836d08d605ea00cc10504ee05d417f837906e20c2c5568319053603f400c80a7054e04f40c741cd84d2164c6d1418f9a2a0be40bdc62f132504f65fb84670076074c7ac813d08b2075a082c0fd02ea0de41b880a71fae09dc17f838f02f63f1468a810508d6116423384710766074c7c2818f02ae25dc1598e18820b05ec7eb817506e203f468a83791f8a0ddc13b82ff17ee031480a838f04fa029c0ab82f910a61494109810508ae073430f828b0626063c149825c84270dc44c982f5074a149423f83d7067614043e487d31d6e1e64109872914ed084e2fe8407079e08bc848840f09021c4c48e82b5097a09a20bdc1751fae0bfc5fb837906e203f4053821302f509a66b1823d1ad5084e13e8177094e126c273831d083224ec16f821282f705ec7eb425d92ee26141588dde8427293c46388c4842309bc6cc40fd82ea03f404441b78072202a0cfc7270d66045a0afc45d20d9048e5058421140503e614e82ab1b5d0276156802081371fe404d88e5085e28da04ad0630f6a20043bb8663079a3f5200ec0f9057609740af869f013a048c00e809507ba067c16e82f2813b057c135809c833f1a7c15d809507ba1ad415d80f904ba1a1c1ee84b70a15057e15d80f904ba0ddc0af8379033d057e16e815f046e3eac13482730c220e020a1c60f0285027615d8211013a0c4c1bb80fd119218fc13f419f9d561a1c307819e828310bc210891a82071ddc081411380760162057cfad0a7e105a039c5f51f5a21ba001c0af1b9a04346e18d670006174c6744003815e37346e780031992090c6d9810d1b8601cc2f38dc480e7036c6e780031992090c6d9806511323eec017810d1b8602bc6e6856d0226368403984b31b8d01ce2c580731f1d044e023837f01b6373c0018cc9048636cc7dd829b00ca226401785c91eca3d8c04b831f04be22146d440738b16099c7ba90a7074e0b6c35c852502223cb2001c7970ebe373c7a68da11e0a00142b1802f2132371c06d8003157a1e4c41d8795105a1d4c3c787f1021a370c0578dcd0ada044c78b8073079607c46e285891f1e1854235847108b2372c0108dc9087e1b3410984490e3e09ec76b406380c608a2089c065021a370c0578dcd0ada) (ReplayFast.packedGroup 6 0x132417380928387070c1228808846b001412282391b3508a60108013053e073210dc945059d067635984d5033a1954786851d0436228412780b084371acc4308913204e114426889dd0c110676538842b085a06720f2c3711b05077e51781df1f8628e20efc51d03ca263c0ef8a3a83cb09f451d842b144d077e517827d144e23a47e1842d147107564a5894d0b3e251a0e7c99712e5004600891151425043615582a902190716480895d14fa2a942fd8aa68377013428d41b381563f5a0d2c1d3016105f623685ac82b73f64807861282831a240a08b150846247a07bc83d0dfa1432066c5f70bea034204ac71d034a0c8c17c809501ee10b40fc851d0536236c0ad831311fe18d421585a50d0a23f442e8577103e03320adc42d0a3a056c0c4873304f21fbc2c1415b91b61c740fc851d11ee056c3ba842b031215dc40e80cd833a0cf4066852281ef14740a7827d015610ac04382770c0e282c026838f044a2c14238822b095d02560d280f7015609f419182f90e3a07e428e842b010e298c13b80c50c0e282c523817d009a110c1118aa31bfe025424e8a9281ef069419182f9085a07e428e88ed0856067407b88f911b6135c46c8fb70fe50696181842d02c314740cb88da81ef218407b816111f90676543827d11e5058619e857681d305e481d40ab8156129c19c827d00320582055c0ab067209f4149819d01d206cc0d240e980fa09f41498065003203a20d9c07d067209f4149819d04ee0bfc1c78bf7018a0de4104830b0ab2052c19d840f1ab2204c42f8b3c833b019403e827d05ea0a2400c82f91282283450581f10e3e3b2443340ab86720bfc7ac80ab0226424424d83ff02ed065e13e8161941205844ff417d8e9a163c20d415d880a20f208ec46504ce057444d82e105c60b6c1bc8377046e047412a415d90da06dc03e815c8253041c26a81a9075900f601e812905fe3f5a01ec03d02523d4404489db122500f67a8803d025304a41cc800c82df09f405441578c2e0b44374412988b200ec1cf816f07c60f941f383f9003e044c1d785ff0e221c1c2fa812909523f14044412988e211cc2e9803b010a015c09486ef01360a9c1ef831913521d0c0ab416f80761634042414987ca2642094c0191061049623980028223000c1558f8280c716246094043913a090c17a889b024a162c00f81290ad6018c155829d0006346431482c31d520b9c12986bd0222010a031cd3d0086181403141298486227417a889b024a34fc156812880c734cc01b889f14ca19fc0318d08825318bc6994125825211ac0924129926234fc1568cd91a7a159c7dd87950f2620b441d81b31a720fe40468d36824b34f469c82f5024a34fc37782ad0d9a1d74560412588fa045e0e58cd305f103c6434906d091903a64a08a09141a09244fd40cd89ae23e2065c0250aae0f54120405f80be032c13c8fd8819716d4110858b18260334065805f0bc203a434b80f11f5a08d417282cd14aa29442148af111d503c602f8fd881d3162c02f82330b16304c06680cb00be17840f481dd046a16dc17282cd1f5a038c21280e19f86293a066c0e10b7a16d402f8fd90b1608d40db85e108ea11cc33d8c1305ca0b4c12f82290196117406640e18b1611cc60981dd04fa184403980e8819b060c4e980e1019903a623784050a4e1432070cf6d0cc20f1c7a48e251c3e1e2c71440cd843e408c3c78e3501e2395a065c58b00be08d417282e91fb2178413780cb0ad60a6c23a8697000a3e5c15182b10c22044471986db0e2d032e02f858b046a0b942be85e1039a06dc2d0858b00be08d417285e1039a15f40db8fd903ba41742b740c9836a06ec004406d92da0e840368948815f3d4c08b408b83d601ee08b85ba8023233488c400d801a035c16a400d815e11ac239845908e200342fa8e9f1f5a106c0f280cd019205f403d8f29099e1c0c76081e5099e1c2c045906d03be07140f48861001a24942a78fd90d9200446ad82df04e20d041b883170a4a285445788e7202d032600680af0bea106c37e89390a8614ec2ea80c903d616ea064c0af001a1bf42fa841b01921ccc42240af81ae238a054c5f5219d024e013832d03a9024614d827b0c2d020e15882b30041003600680d7010628b441e408381ae044c09482d480f741b4853840b099900362b685890a9e16ec006849d20fd01e66648ff70c55013e2198414808b032c77940419de622d4128402b8fa20e1a002cd65008236f40158ce71b7e00146da803b022636dc2bd80831b2901060158ce7000a174c6da402b9b7e158c0208db9000a36d40158dbd0ada036c012804f1b3e14fc2a8825f008a099c6ca823b191228041fc80e0808b14bc0958d950662011411d81cf03d615cc2dd404f9b7e158c0028db5005636f42b680db1e9a32543b0823b10823654779860500f101066df802b1b7a036c01280051b6a158c45b8ecf0c0a102411f8db68057083c6df40059b7e010467383d1000a182c6de86050ac2339c42487d30f320e340158db30982086c0108d95008715ac15a40419aca010c002860b1b7a42043e987990f921f54302804d04fe097c1c680931f7601046cf80911b2a15ac81a8db7015e122c4898db90a1e4192021c0050c1636f430283c3044216f46db84a508c50106811803710c20e3402b82110b163f7c114825f1b3e)) (q (ReplayFast.packedGroup 6 0x3047b385f1009503b603d858b020208b407681dd185215f40a58f41095d040643086af0c1e07aa076c07b1f3a15b4806807b01da00241b985350dde24dc103820d186d03b60ed827d1e82095a02fc58b0afa066402f40cd8616086a03dc8610c1e079c13e80cd00f615b401a86370372183c076810110c202ec39381210a26127c22a4121819a01ec2b680350c06183c076810108fe183c07686d7019a01ec2b681b90c1e218405d8539006a05c413e86370fb23e643f0407b81da1c9c03d86dd024210142e984ff0e16183c066827d10c202ec2bb84590b76162443088d5035e0b7c25741218b761624393807b0d66443c30780cd04fa218405d80e5001a093425480f682031c9c2b5804b0db601ea076c0cd01da03c6053828a80972184357804a81db1bbc066827d08d600d44ed8088819b033407684fb04fa095a076c0ed06e21bba076c0cd0c1e2184459910f01761c9c124856b03a2067c2c480e50c1e443c43081d10b1215ac027c04f20ca0b52066d00d08e20dc427840c18c4a3d9a05dc5450a9614f42f284de81670cec46240a985ea11cc1688617149a23ac7a8842d14a501be7ce8f750e5a0a3c143815080d305b4254806f062e1ccc188831b040e02a44a18f6700d212e408080cd0c2501a6103806f062e0c6c054862704f20c441b8807d07da058c07689431ece08c431882f5029e3f5c24f846d08b602cc0ef8a09026628140608a0f0e4207ec13a818700d22232059cfeb19fe02cc2a0818701e102ce13888c4815301f4188806f04f20dc439982071fae11c423681cb098611b40e582f90c8a194c14381210176228c0548cdd141227fc50384d90bd102a64308273080a039407b406f893e081c1b883170e660c4403e831b09520fb429280a91f620be413c80690a323f5c17a813702b2051c26f826301662294037842d026229ea037ca77115201bc7c541318df210b4098415983be270c5044147900e3faa09bc7330a4a1834054413195962c345818b0912322aa457d8887139d040e438822081e71cb407940e9885a284a054c0a903dd035607480d516ad03a60438fd70ec5035604380d50e660bd413d8ec10aed035604387631ffe021c06a40d9993e01aa06ac9bb105502b65e6816b01cd021e13e80ab01aa021c06c84a70ec602ac5ab80ad02f609dc55640d98156035413e897d080503560e9876304222d5c06a817b140103563b1840503a617e42fe821116ae05ec03e876320ea2d5c06a817d015903564d380810c8627e2056c0ad00fa09f45ab876320ea419413b873508de03540bd8b050c4611b42b8809d142a100c147892c81ab01f45fb8057071e02e42908a20815b2d5c056807d010102b603e84af0ec62c1410881a481530a4406688c881371d340394095813602a4220407f8ac63fca038c2450486337a035ca871f8601ac33d80ad00e212ba035caa300d62a9403f8a6f06b6036203fc06b154a2a8c04a807f14a90256551809505f201c454980ad12b23f0c54e81f90262042406a8775056a056206acaa3012a0be41a480ad12b2042406a86f300d62a947e18a9d0efe1ef42cd80e9031e2a5c53182810d66051a06ac06b154a2a8c04a82f90e5e02b44ac8fc3153a035452a864b020613642798a96820707e42918f2f03ad0356551806b154a01fe1b1807e80d72a8c04a82f9015a25647e18a9d0e3a07d426e881910361ee43be882f00d6075c1a686a909d604dc229832710e6186431c90e11de501ae0388a93015a25640fa881d0eea1cbc0988a6f01aa295418c83570736167453188fd14160bf4035902e81ab02b44ac82b50645025687b8a551f862a7406a8aa5015a256404a8a7881ab040c87b8a550e5e01c454982610a0e192c37f84f701aa0c4c54b8a6f0aaa298a081d0f714aa1cbc0388a93015a25647e18a9d03f20d1c4cf844d05ea298c0ce8aa50a0e192c06a873714de07bc77086650f6a041c081419d869629bc2818966815b12a403e818880e301c424f895880e301c424d818880e3126c54e807114f202ac37f8aa5012a29541b0887711c501c624d8071154a0be454e871d015a12745518215103a1dd43d88859033a0c2c0f8419d80e22a9454e82f9015a1274551821510321ee440e88590f621dd438e819d03e3298c82c865f0c661244505419d84523b92056ca9d05f201c45528a551e8a12745514071893a01c424d8a9c80e32a8c0388a5505f2164428e80ad14c60c2c81f8188815b07c453c80ad103a148c355819d152d02b6180877510b218cc1ea80ac80e30be4084829b029e0ad4146849d015629e40028a0b052616f407380711ef234b2146c49b05190ad61818a0a851b23f454e842d14f108a6140828d09d629ba0e6c1cd055a08a2157cf51041a1cd4096c12d1f5909065568093048109ee13d829f84fa3ffa13dc289041a1cd429384fb04f50a661c180b884f7139c7a8820d04fa12a425380d708de11b401a827b06ae15bc3f1825d0c5e348a13dc3830bdd0586504816113b228220c6c69702a6250c2c38585031909d652f8f95214509c62d28a9f085a23fa12ac47108e60b3a065ce031a6239c40658e6e81d30d2407442538ac63bca0f1c1e3061d033613e80cc844f0c64113424f8ab61732126c5470b79006e1e5801a820b041445342498ad60ee2120c13f05d508de14d89068127) (ReplayFast.packedGroup 6 0x81c13c860d0e4e014428990b30531014617c86c304fa181403e849f010234040828051004600ec17d813c810327f40ef8a07141227e437d8a0480fb1c9c289407580ea0d8c1f0407587c20dc413d8075095e1ea4392407584f20f841b8836506e601d4306872704fa160c26184a080eb11ac109406780d20c7202ac2a30431009e4258026809b13f417c4047827e039427640298c1601aa012c0cb1b09006e25385bc801702ac00d8177004a00a4202800b0cae0134236872f0d450096026801b0016009403e80df20ea006c005864d0c822354058402988e2044c005801b009a00962d681a48037129c005c02514e2006c005897c804b002c0268087004a006c03e8081144209dc39a886502960a9a012c00b009a021c03e827d01a60a4c7368d831cb21e142ed8225011e03ec31e401b80fa02c413b838f00362c1404080b104ee0e3c00583a9032d006e03e84ae8017035c03e803b010a015408981a50e22356a000c001007a39dc005801b0f56408c0128e4f1062043408f81b6804b000401e8e77003600643d5400b800200f473b800b0036408a005c001007a39dc005810d1c9e00643c2400b800200f473b802500160294811829b1f0e05a4079401b800200f473b8025001606cc07b400b807a0352000ce8500023fac0058d3b0ac600a46c380db008e332484c8e7a8003002c000806702ce006c3fe806b1b0e10bc02340679a76006c0fe8d868037002c0008d3b004a226c00d80031b0e036c0948e7f00ce38b41ed827e80cf099c05488c50642113a00dc4730017006c7168e771a76002c6c3401b9f9e39dc3d58feb0002009475c40019a7618147428563003639dc7e788490f561f4c3e587cd00861d843cc87e7107611842958d8701b601d400083230875006e7428d3b00ce006c2e38e7b070a361c7f580db008d006e74280670036181469d80290e92286c7f5811d1189019e00d8e850c0a34ec0148e2d14ca11cc462401b9d0a181469d801b1cf6361c06d80471fd60e147168f4d2002094a00dce850ac6181469d85c71dee1d2441b889b1fd603b47998e2d1cf2026400d40479d0a158c01280a511c232241fc9056804b361c078803d1a76034c7428563004a07f4052855f1912000c73d836d07f202fa012c0251c5a03c4742803d01a6226c7f58267008e000c0338fbb0f2e1d7c000846b06d9019e05488c4808f11cc078402581e23a142b1803d1a760094069808f192a17244958f6300ce226c7f5831f04be0a6c3a688851cf238f41bf8047012d03c673b807d022234ec0558e4f01ea03c405241119cee0f4403287ab0156226a07bce4f01eb043431740f382d603c60db8830814b3a142b18d87014a38b444a832b1a7600f473b40a59b0e3a146648563005e426473d847308de15442ec80a502be3efa06ac7bf01a903b616d846481cf047c3f240e58192140c064827d01c617d4867803b0809038e13e829f0aed032614f827d1301028610887330c25022e30786110ada022a004c1e301420022063c11105520ac400240c590c203ca03fc56700fd030611c8d04817f05dc833827d1a8e01aa030cd2f1a46030466b405da21e076408c40498b3e168c0ef40078092001c02e80c5017e3b4408d404988de01241b88ea3000d0126430804904fe19a4003404988e6406449b8034800f0804003872f06ea1cac1bc81c9037a049c08f847308ea101420985cf1515001e80c820101c60124144811f000e11cc06386a10626018407a81bd080a25ac13f818b11e9031e08f82010092001c4cf80c900c6018423a822a800f080480c80e30512031c2d581c1036a0324239800700c6124c20283c11079031e10088610512047c1b881c9001206f40c284730236101425783b505a902a616d837706f21462053c371003d01c6038899a80af00e4042805702ca01f44498637023e2184053835b0e56014427786b304fe1b9c234855304b6031a053c16502d23df2028c63702aa224c0ca401f8d4201444ca82791ea2007c027815680a31cbc350837b03ba007c02780510fea07b4336858b0466005c05382d10285029e350897480a3123c3508221132a01447ba803504fd007e027801f063226541c48051091e029c1d8893700e615da053c04f003e0c644ca83890311007e350848f133e039c7a880a7003e014405482790dd102a613f8fd90761029e3508994803f029c247872f0d42267c1bd80e703ba007c78f83dd077a1fd200fcf5100a2007c237849502b9029e3508ea080a31a842478995009e174c23980a90c2e0b44002801100a2013c6988d21133e34ac36881ab0dde26fa00ac08300060adc411400f802a003c04240a388f6001204fc03314c901b60f483e9023212ba027c47110a6013c13e817e809f1a5c027818d058a03b42de404f82a6161434b846d0b0e09cc027845b128605fc076819300da3a7c0d787d7095d01b634b817f01da029c23a910f08da01b405183f3022e027c0b9856e80db05fc053847508da09cc08b80f7095201b2027c1530a921a5c887854508da09cc2b5845b009e03c44c888d51fda0392078d06511e9013e34b81530a92443c2a2846d04e615ac0cf80e5009d03b60a9858b01e103062068d0680a311dc66b80ed07f2030466b856d00a21922076c56d073e0144060c45f1a5101ee3368f74809701ec2c580ed10c2))) (q (q (ReplayFast.packedGroup 6 0x16c400380270e5a1a340f580ab013e0dcc24e821c800f039487b89a3126e001c02d80630c1e013c0f584ed0fea111c0cc802b039a02e202dc0e5126e00d439680599d82068202ac6cf0ffe2032022c2cd039a032a00dcfc3002b032400a8119126e006c03980448037006c0224015808a005400dd12f01d9005607684a9009e165c02280c9004e09e404d8371014e03cc5388a01003625545458a89002a1c641af8395149d01160228a7080a31d4406640459aa2006a014c029001a00ac017c1031cb600bc71285c9009e1c2472e86050c1e18442ef883710823ad43cc8817000a35f47b48fbb063e0a6c1ee8a10805f08bc06180ed001e0e4414a402980560034014402d80d60364539842900f100a6014829f014204f40b040299cb600a472c400d805600bc02280510ba6015400683f91b06399c016847300090156028803b0ba6182c0898043027605ac002805514f20a7c00680e502de02541fc80df01fa06a419f40558c1600341e483f91bf608f46bf85651cbd0146238803b0ba639bc305805107920164732405188e200ec2e98a7902760a7c0e18094808b21fc006402f805e00aa018c2b7000900be2e9803b008604ec08284a9012900ae02d802b1a4600c4002802f136a01d2017c051005e01146978d2d0c16018403b85c71a4e447402a8d1680ef014401780450056348c6978d2d0c1601842ab85dd10821e642ba807588e234c2030c12b1a010116018804f1a6226d401780511a5e335c06e80ff065215440278cd7008a00ac691856d0ecd01160188d31136a34bc12e80dc805f335c69785631a0e00c4695802f00b600140d483b7008a26d43058d31009e34b2028c051000a016e01584731a45014600e8031020e335c0e58076806300ac69184770056348c23c8cd70056348c697825d011a349c1fc800c805734bc1c6803119ae016c2b0802b00a226d41ce81ff0c5e1f3468b82b31076007475f83290aa2349a02dc46f00b5014666b80510655016e1c680051a46335c015832b18b60142018cd2319ae341c2e4803100b634c4027824f1a59016e02d8d071a46335c1ec808f0b9200c42b089af0b7e1ce403085db0f921f340f981791d6a20ec2dc81b104a204d43bd80b70bd61c6c3c187a7050a1864132857f085e01d202dccd71a0e17246918edd0b7e1f243028eb502420942015cd2319ae028c30280fb00b6341c015812184be021a015c25100561e8a02dc12b00b503ee3058d2c8147335c69189631a0e00c407d812b003a048428f8ef11a5634c4027864f20460ac405141219a4620fc42087d10f3242047de864f009e34c205fc0ed01ee3d4424d827b041a1cd409680be823b091c707411b80d629c4217801a8233003401a4117839e075206ac53b01a9044628881d8821b01a44ed403f88e600fa080c1ab068503fe50b85a081ab152c06a40f784f6021a06ec5631f7604e47e440d781ae032c31a80dc81270dd4137809280af015c02140f588da355a079c47308de101483280ec81e3017c0de40ef8002091c00e400b80160512076c00b1301037e00582d880bb218402e40dd8016145a036c86100d900460058010812b002c04a40ad801602b206dc00b07d9036600580d881af002c48b40d590c20522069c00b0389034600580d08083002c02040cb801603ba061c00b0311030643080dc817f002c0a040bb801618da05cc00b077502d600584408163002c2bb40ab90c20c32054c86105050296005856e813f218407f40998016055204bc8610d91022600590ce810f002c13f40818016237203ec00b11d501ee00588fe80f3002c478401b91e6002e055800b04123cec00d405b803e16f200dc0b10036082c005883901862bc405a805b045a1c047a890650e6a02e429c854305de1b7437584e70d01006e00d827d0016419c42784028037002c13e801b1a010146680804f2052030469840438016022201cc2170b7900de03d83a2803b00dc0288d33009e34fc00e8d19054a18ba00ec03700a234cc69e80391a42013c69f8c5b000633642b480430f921f4c3e68eb50ec220ec00e8d090b26034c020404380a234cc69e89af19b100e601b8039008601442848d3280a311cc2358116806f00dc0408cd900fa014403c8d3c810300047f5838501f621d469b83bf1a6901f600080291a7901e646d800100f2108c4ad912f140501460008d3d0c1609f40354037800234240288d331f9e00dc69e860b0b920532028cd3d1a120004305807d08ea014404f800280fb0004684860b1a7e15742e485df10821e6440b812480eb0df478e82688013099c1d3830b06ee0de40cd858f0011014601e865d056e049201cc04f1a7d009e0138039009e1bb2013c039009e1ea439380390db61b94430802680731c9c13e88610c1a09e402885970096183c01c807505ea0dc445986ef0b5e15bc4a988f113fe29045348a7503ee0dbc05b818100fa0c2c52d812f04961e740e3407d8a0a13ec04082f880eb00e4028804b0b2e183439386ff04f601f417c80750fc6144c040ca4d14d229dc53d861b14e901f61b18a290ddd00e602882790c1a1c9c03482070dfe00e42c58513118100e6034807512ca12a4028860f0096183413e857700720b7c01a81d9083500e643080bb0aee293431b90cf052e00e40e640758202014603a84ab00ea01a437f89650952) (ReplayFast.packedGroup 6 0x8e40208cfd0256342a005c00100d5001e025840509f2009a001c0f9127900060318161008605d402180010956008a000c04302d6001c14d8003000a0ac415b82a3000238e402780128003019401480bb0016000473781e51cda243c05e831f0e7238aa001c0bb000e0a6c021823905520a74155809d0006013c1ba8d9b1b5e08440498240800f001c02184ab002f003c811400780ae006400a825f002e04ac0218317000e01940148245005a00d200cc0430032015a01ace8f00d2363200cc48f001e1eec03c804714ed005e0218057062e18bc003800b0279001e0218065071a0044003801900ae0c5c1ab8029048a08e409d810501fa005412f8f49002e15440468e148033001c032813b00220e341b88029048a08e4156805508fa070a003c13b00760044021848f040e003c0428053002a008c003826b003229f444b89650e56011401a4007819e001a00cc03b010a014c247800f04d6006408f80e7039611dc02e40198076081c04c803d086a0be400c8335069e10f402b40358166015a019c1a302c100be6cd823b19e1005e3538245047237ba008c017006a00542538010803f007c7f5402d8956005a012cd01001e27fa008cfad0161003e00784a9004d003e052800f007e10bc03d400f805a005c0218025005635740078d5f0022009c3f48371061600743678036804b009c17a8fc3017d003e0138011004a003c17a830901ee3d445ca8191055e00ba012c02d00220a6c021801700560b1416382bd1aba00746788d1d0ac600cc075821f0f2e1db40198115035603d2008c043004e147400b80570fc602940158371003a00e4008802d1aba01246af846d004a1b4c6ab404986e20acc00e40259aba015c23a847108da33c46a18d570212042c27283968023029402187e300560dc401387e9154e010c00e8057069e0d2c0268049004a0164008404d80ae0d3c02180171aba1b4c0268d568073005c0138043014a00e4102895509f2355a035c345143901a67a48e2e805b19ec016405b88e211cc02d406785963a8402b4031813a00c473840638952010a02fc2c9018e015a02ec05b06f20ddc028c09100a2015a02dc61705a2015a02cc4fd12cd003e4aa8fc3001d015e07080da80ab37fc1558d9a808f10c4023402d809200fa003c0070059012e003811a808f001c53c4045800e015a01fc00700d500e60038116806f001c0694035800e08fa017c0070245009e00380c2804b001c19b4023800e0a4a00dc00718cd005e00385bc802b001c0434011800e2b6a007c00707f5002e0818007802a003c0058017009e00440728007080a00d42c5822d00be06fc07882d0800f00540078017009e00441b38611000e0e2c00d80af06ba21da00dc017011615b400880070036005427a8faf08020fac26384af01520172008c0170c1e001c887800b003603cc00880230ada076422c806d0089008e00b80f300160044027800f05a20dcc1ab82790c22005401a88bd0706056a008c0170016174c011802f002e174c007800b009e001c07982cd04f23f7c887890d00220b446a9829b0c0a08e47088a651bd9008e3ed800e803f0154830400b803e001c00d8733004e01a413c800b014a058405884451d820bb421681fb0b2e254c52d8ced14f5007e185800f807209e4011800f004a0b94173801f000e006c00a874d186e217c20240258046007c003801b1dca12ba011c00700ce007c0218307014a00aa00fc069001e007c00a80230e66009c103827905ba17b486a4023801e007c05d87cf0e6609e4120401180360582007c01b0072003c00880db01ca0be4056816101fa08d40d4833f08da0adc0e14011801e00e400d8d01006e00e401a847108e6027401c800f000a0adc012400f8072001c00d910f09be003c02181b9095e00d402780c1007e2c141c681d91ab60c1c5b68029039a0042007c0070072137c00d804700963ee400782df006a0e2c0ec84730be6106c06580b501ae40a412e400f800e443c00d800f04f2183c12c80b102c20224011849f08c601640318305153e10b403d40598ba6181401783c31c4e254473140478072001c00d805900b6011c53d89ff149a29dc53e82f9060a1be202dc00709be01647dc803904f244444ff8a5b1482088c17b8e0280b300e402d80070ba60e2c0ec82df0be6011201cc371003f007c00bc9e1002d007e003801b00b216247b3801f01b603cc2928f330c2d007e02c8007003e01bc02180390d5901be003805903b200d402c8589002a001c0ec83ff06d61844307801f003604341bb833b0ab212ba02cc017000e006c08680590716161c2f9841b03d2356a031ca53085a01f202dd00d00290166003801f002a101400d810d0b95007e00d801f016100de50c80e90101007e4f0801b000e137c033804f046e036a003c0070e5a3b0400bc01b0161001e053800700b203140278279002e00d42398037059a007c30780458036106c058401f803e0d5c396801503d20bc430781e1021e034406a8096806f01640628017006a11cc346804f003e001c013801b002a183c05583690406011437e841b07f2180200bc0c504f21a3401b8fd9002e050c06282791fb2007c7ba85b30b6243dc1cd806f013e0dcc1c140598e5a06ec76080e2800f001c0dd863a800f24dc396803500b224dc01a80070bea0442003c01f0b66)) (q (ReplayFast.packedGroup 4 0x17a006c007000a019c004c01504be0034019400780660dc4003805706320dc4003801b0011001e07980068013015c1b8800f000a095400a825f001100360008061002d000e006805701e6000a003c0050a4a001c02782471189002614d800113a6406c10f90230f1e008c75a80090031004e10f878f0f263ad441d862f0025005e0008071005e00b4015400d80020914123802a800700140e6804f0005001e0028001003a0ac41508ce4800b001c23880f3000e0044002800d00ae020c0138032800b003402b800706e203cc008800104ba00c404e8005056e36141078e6e801b003414d80070022000400a805b05760af41bb83791d3a01fc0198027043e1e543e1801704de09b4028831f06a20d4c2358020802f01fc0008e9d043e009c00b801f0e821e540d38354804306b408086cf0041003614d80070022000415c82bf0582005412f837306ae00a4012812b006601c4017802d001900be0008245048634447a48d5c804b00040124029802a089c1368028805b000403882471cda3d247154029800234040194027800203ba00bc001002d00660008019048e00d2011c02304760472011c0010d81005e01782470ff5002e005829b0ca2005a00cccdb1a8a094468540138026090c79c8d7d1cb604ac0208e24802700040158cdb1a8a) (ReplayFast.packedGroup 1 0x66000414d8007000500060198001001200440038005009e019c4e98183002500260198057001a0024003847d0015002600380050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27239 : (runProg 6 (evenMask 217) (s27239,get4 s27239 0) p27239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h38 h40 h70 h82 h84 h86 h88 h96 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27239 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z6264,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R Z7341 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z188 u84 84),Z4018,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1235,(R (R (R Z5384 u22 22) u38 38) u86 86),Z1235,Z1235⟩,⟨Z2189,(R Z6563 u118 118),Z2189,Z2189⟩,⟨Z3086,(R Z7728 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4798 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z5781 u100 100),Z1404,Z1404⟩,⟨(R u106 Z2391 106),Z6776,(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z634 15),(R Z5027 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5991,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6978 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5269 u84 84) u100 100),Z917,Z917⟩,⟨(R u40 Z2036 40),Z6340,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u49 Z2932 49),Z7422,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4276 u22 22) u86 86) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1293 18),(R (R Z5414 u22 22) u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u108 Z2274 108),Z6616,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u106 Z500 106),Z4877,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1452,(R Z5806 u38 38),Z1452,Z1452⟩,⟨(R u40 Z2469 40),Z6818,(R u40 Z2469 40),(R u40 Z2469 40)⟩,(R u63 Z3270 63)⟩,⟨⟨Z684,(R Z5067 u84 84),Z684,Z684⟩,⟨Z1770,(R Z6031 u70 70),Z1770,Z1770⟩,⟨Z2665,Z7071,Z2665,Z2665⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,(R (R (R Z5317 u22 22) u86 86) u100 100),Z980,Z980⟩,⟨Z2096,Z6456,Z2096,Z2096⟩,⟨(R u106 Z2994 106),Z7596,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4636,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1321,(R Z5558 u38 38),Z1321,Z1321⟩,⟨Z2319,(R Z6696 u118 118),Z2319,Z2319⟩,Z3175⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1496 u95 95),Z5834,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2529 113),Z6839,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3325⟩,⟨⟨Z716,(R Z5128 u100 100),Z716,Z716⟩,⟨Z1817,(R Z6099 u70 70),Z1817,Z1817⟩,⟨Z2700,Z7117,Z2700,Z2700⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1145,(R (R Z5348 u22 22) u86 86),Z1145,Z1145⟩,⟨(R u106 Z2168 106),Z6519,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3035 63),Z7657,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4775 u38 38) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1375,(R (R Z5756 u38 38) u100 100),Z1375,Z1375⟩,⟨(R (R Z2370 u38 38) u42 42),Z6732,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3216⟩,⟨⟨(R u108 Z600 108),(R Z4969 u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u96 Z1538 96),Z5890,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2547 49),(R Z6883 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3380⟩,⟨⟨(R u79 Z746 79),Z5168,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),Z6148,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7168 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u40 Z1978 40),Z6284,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2870,Z7350,Z2870,Z2870⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4060 u22 22) u86 86),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1259 u17 17),(R (R (R Z5388 u22 22) u38 38) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2211 u44 44),Z6572,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3097 u44 44),Z7738,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z471,Z4823,Z471,Z471⟩,⟨Z1414,(R Z5785 u100 100),Z1414,Z1414⟩,⟨Z2398,Z6782,Z2398,Z2398⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z648 79),Z5046,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6007,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R (R Z6990 u70 70) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3773,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z936,(R (R Z5277 u38 38) u84 84),Z936,Z936⟩,⟨(R u40 Z2040 40),Z6408,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2947 113),Z7428,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4290 u22 22) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u18 Z1299 18),(R Z5472 u100 100),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6628,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u106 Z505 106),Z4881,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1478,(R Z5810 u38 38),Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6823,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z689,(R (R Z5074 u22 22) u86 86),Z689,Z689⟩,⟨Z1786,(R Z6056 u70 70),Z1786,Z1786⟩,⟨Z2670,Z7096,Z2670,Z2670⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,(R (R Z5327 u22 22) u86 86),Z990,Z990⟩,⟨(R Z2107 u42 42),Z6472,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3002,Z7631,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z341 79),Z4710,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1335 u82 82),Z5581,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2341,(R Z6704 u118 118),Z2341,Z2341⟩,Z3190⟩,⟨⟨(R u79 Z556 79),(R (R Z4928 u38 38) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1506,Z5856,Z1506,Z1506⟩,⟨(R u113 Z2533 113),Z6848,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3345⟩,⟨⟨(R Z721 u70 70),(R Z5153 u100 100),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u40 Z1824 40),Z6120,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2707 49),Z7122,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩⟩,⟨⟨⟨Z147,Z3876,Z147,Z147⟩,⟨(R u88 Z1158 88),(R (R (R Z5353 u22 22) u86 86) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2172 106),(R Z6527 u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3049 127),(R Z7683 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4782 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1387,(R Z5762 u100 100),Z1387,Z1387⟩,⟨Z2376,Z6737,Z2376,Z2376⟩,(R Z3225 u118 118)⟩,⟨⟨Z605,Z4987,Z605,Z605⟩,⟨(R Z1551 u86 86),Z5930,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6891 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3415⟩,⟨⟨(R u79 Z751 79),Z5179,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,Z6160,Z1905,Z1905⟩,⟨(R u63 Z2814 63),Z7295,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5222 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,Z6304,Z2016,Z2016⟩,⟨(R u88 Z2903 88),(R Z7360 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4214 u84 84) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1282,(R (R Z5404 u22 22) u86 86),Z1282,Z1282⟩,⟨(R u108 Z2223 108),Z6588,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3107 108),Z7767,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4863 u100 100),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u96 Z1426 96),(R Z5791 u38 38),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6790,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z659 79),Z5051,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6016,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z965 u84 84),(R Z5288 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z2050 40),Z6420,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2965,Z7487,Z2965,Z2965⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4306 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u18 Z1305 18),(R Z5543 u100 100),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2295,Z6664,Z2295,Z2295⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z519 15),Z4898,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1482,(R Z5815 u38 38),Z1482,Z1482⟩,⟨(R u49 Z2516 49),Z6828,(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z694,(R (R Z5084 u22 22) u86 86),Z694,Z694⟩,⟨Z1791,(R Z6079 u70 70),Z1791,Z1791⟩,⟨Z2678,Z7106,Z2678,Z2678⟩,Z3575⟩⟩,⟨⟨⟨Z113,Z3848,Z113,Z113⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5332 u22 22) u86 86),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2115 106),(R Z6487 u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3007 106),(R Z7641 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z349,(R (R Z4752 u22 22) u86 86),Z349,Z349⟩,⟨(R Z1340 u82 82),Z5643,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2345,(R Z6712 u118 118),Z2345,Z2345⟩,Z3196⟩,⟨⟨Z567,(R (R Z4939 u22 22) u86 86),Z567,Z567⟩,⟨(R (R Z1521 u22 22) u32 32),Z5865,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u113 Z2539 113),Z6855,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3355⟩,⟨⟨(R u15 Z731 15),(R Z5157 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1831 40),Z6127,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2738 113),Z7127,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3639⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,⟨Z1167,(R (R (R (R Z5373 u22 22) u38 38) u86 86) u100 100),Z1167,Z1167⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6539,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3057 127),(R Z7687 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1392 u95 95),(R Z5766 u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u106 Z2381 106),Z6745,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u108 Z609 108),(R Z5017 u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5956 u70 70),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6920 u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3432⟩,⟨⟨(R u15 Z759 15),Z5189,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1919,Z6168,Z1919,Z1919⟩,⟨(R u127 Z2834 127),Z7320,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z5231 u84 84),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R Z2027 u104 104),Z6316,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),Z7394,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4258 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R (R Z5410 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2241,(R Z6596 u118 118),Z2241,Z2241⟩,⟨Z3112,Z7850,Z3112,Z3112⟩⟩,⟨⟨(R u106 Z489 106),(R Z4867 u100 100),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u96 Z1433 96),(R Z5795 u38 38),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6807,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨Z676,Z5056,Z676,Z676⟩,⟨(R u106 Z1755 106),(R Z6024 u118 118),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2655,Z7058,Z2655,Z2655⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z972 18),(R Z5308 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z6444 u118 118),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R Z2989 u42 42),Z7575,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4606 u38 38),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1315,(R Z5551 u38 38),Z1315,Z1315⟩,⟨Z2304,Z6672,Z2304,Z2304⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z531 15),Z4916,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,Z5828,Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6835,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3318⟩,⟨⟨Z707,(R Z5106 u38 38),Z707,Z707⟩,⟨(R Z1812 u100 100),(R Z6091 u70 70),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7110,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1072 u86 86),(R (R Z5339 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6495,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3013,Z7649,Z3013,Z3013⟩⟩,⟨⟨Z364,Z4764,Z364,Z364⟩,⟨Z1366,Z5683,Z1366,Z1366⟩,⟨Z2352,(R Z6720 u70 70),Z2352,Z2352⟩,Z3209⟩,⟨⟨(R Z588 u44 44),(R (R Z4949 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1529 96),Z5870,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2543 49),(R Z6879 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3372⟩,⟨⟨(R u15 Z741 15),(R Z5162 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,Z6135,Z1885,Z1885⟩,⟨(R u113 Z2745 113),Z7144,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3647⟩⟩,⟨⟨⟨Z165,Z3886,Z165,Z165⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R (R Z5379 u22 22) u86 86) u100 100),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2180 106),Z6555,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3068,Z7702,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4794 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,(R Z5776 u100 100),Z1397,Z1397⟩,⟨(R u106 Z2385 106),Z6767,(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z621 15),(R Z5021 u38 38),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5968,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2597 49),(R Z6970 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3439⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1955,Z6252,Z1955,Z1955⟩,⟨(R u127 Z2846 127),Z7333,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6272,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2855,Z7342,Z2855,Z2855⟩⟩,⟨⟨(R Z189 u100 100),Z4034,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1236,(R (R (R Z5385 u22 22) u38 38) u86 86),Z1236,Z1236⟩,⟨Z2203,(R Z6564 u118 118),Z2203,Z2203⟩,⟨(R Z3094 u44 44),Z7729,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4816 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1408,(R Z5782 u100 100),Z1408,Z1408⟩,⟨(R u106 Z2392 106),(R Z6777 u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z645 79),Z5032,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5992,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2619,(R Z6979 u70 70),Z2619,Z2619⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z922,(R (R Z5273 u84 84) u100 100),Z922,Z922⟩,⟨(R u40 Z2037 40),(R Z6344 u118 118),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2940 113),Z7423,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4278 u22 22) u38 38) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1296 18),(R (R Z5415 u22 22) u86 86),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u108 Z2275 108),Z6619,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3119⟩,⟨⟨(R u106 Z501 106),Z4878,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1456,(R Z5807 u38 38),Z1456,Z1456⟩,⟨(R Z2477 u44 44),Z6819,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3272 63)⟩,⟨⟨Z685,(R Z5068 u84 84),Z685,Z685⟩,⟨Z1773,(R Z6032 u70 70),Z1773,Z1773⟩,⟨Z2666,Z7079,Z2666,Z2666⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z984 18),(R (R (R Z5318 u22 22) u38 38) u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2099,Z6460,Z2099,Z2099⟩,⟨Z2995,Z7604,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z334 79),Z4638,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1324,Z5562,Z1324,Z1324⟩,⟨Z2326,Z6699,Z2326,Z2326⟩,Z3177⟩,⟨⟨(R u79 Z550 79),(R Z4923 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u95 95),Z5835,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2530 113),Z6845,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3326⟩,⟨⟨(R Z718 u70 70),(R (R Z5148 u38 38) u100 100),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u40 Z1819 40),(R Z6100 u70 70),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2701 49),Z7118,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1151 u24 24),(R (R Z5349 u22 22) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2169 106),Z6520,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3036 63),(R Z7658 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4776 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1376,(R (R Z5757 u38 38) u100 100),Z1376,Z1376⟩,⟨(R Z2372 u38 38),Z6733,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3219⟩,⟨⟨(R u108 Z601 108),(R Z4970 u38 38),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 Z1539 96),Z5906,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6885 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3405⟩,⟨⟨(R u79 Z747 79),Z5169,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1899,Z6155,Z1899,Z1899⟩,⟨(R (R Z2778 u22 22) u38 38),Z7169,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3741,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z793 79),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1989,(R Z6288 u118 118),Z1989,Z1989⟩,⟨(R u40 Z2871 40),(R Z7351 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4126 u22 22) u86 86),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1260 u17 17),(R (R (R Z5389 u22 22) u38 38) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2212 u44 44),Z6579,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3099,Z7740,Z3099,Z3099⟩⟩,⟨⟨Z473,(R (R Z4859 u38 38) u100 100),Z473,Z473⟩,⟨(R u96 Z1421 96),(R Z5786 u100 100),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2401,Z6783,Z2401,Z2401⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z656 79),Z5047,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6008,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6997 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u17 17),(R (R Z5281 u38 38) u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u40 Z2047 40),Z6411,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2953 113),Z7431,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4294 u22 22) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u18 Z1302 18),(R Z5511 u100 100),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6659,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u63 Z3138 63)⟩,⟨⟨Z506,Z4882,Z506,Z506⟩,⟨Z1479,(R Z5811 u38 38),Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z6825,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z690,(R (R (R Z5078 u22 22) u86 86) u100 100),Z690,Z690⟩,⟨Z1787,(R Z6063 u70 70),Z1787,Z1787⟩,⟨Z2671,Z7097,Z2671,Z2671⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z995 u24 24),(R (R Z5328 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2108 u42 42),Z6479,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3003 106),(R Z7632 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4735 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1336 u82 82),(R Z5616 u100 100),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2342,Z6707,Z2342,Z2342⟩,Z3191⟩,⟨⟨(R u79 Z557 79),(R Z4934 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1507,Z5857,Z1507,Z1507⟩,⟨(R u113 Z2534 113),Z6852,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3351⟩,⟨⟨(R Z722 u70 70),(R Z5154 u100 100),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u40 Z1825 40),Z6121,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2712 49),Z7124,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3633⟩⟩,⟨⟨⟨Z158,Z3878,Z158,Z158⟩,⟨(R u88 Z1159 88),(R (R (R Z5354 u22 22) u38 38) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6532,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3050 127),Z7684,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4785 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1388 u95 95),(R Z5763 u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2378,Z6739,Z2378,Z2378⟩,Z3226⟩,⟨⟨(R u108 Z606 108),Z4989,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5938,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6898 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3417⟩,⟨⟨(R u79 Z753 79),Z5185,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1906,(R Z6163 u118 118),Z1906,Z1906⟩,⟨(R u63 Z2815 63),Z7296,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3747,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5225 u84 84) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,Z6308,Z2019,Z2019⟩,⟨(R (R Z2906 u104 104) u118 118),Z7367,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4218 u38 38) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1283,(R (R Z5405 u22 22) u86 86),Z1283,Z1283⟩,⟨(R u108 Z2224 108),Z6591,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3108,(R Z7768 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z483 u42 42),(R Z4864 u100 100),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u96 Z1427 96),(R Z5792 u38 38),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6791 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z660 79),Z5052,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1735 u38 38),Z6019,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2635 113),(R Z7033 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3799,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z966 u84 84),(R Z5289 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R Z2051 u38 38) 40),Z6428,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z2972,Z7567,Z2972,Z2972⟩⟩,⟨⟨Z300,(R (R Z4310 u22 22) u86 86),Z300,Z300⟩,⟨(R u18 Z1306 18),(R Z5547 u100 100),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2300,(R Z6667 u118 118),Z2300,Z2300⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z524 15),Z4899,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1483,Z5823,Z1483,Z1483⟩,⟨(R u49 Z2518 49),Z6829,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z695,(R (R Z5085 u22 22) u86 86),Z695,Z695⟩,⟨Z1808,(R Z6080 u70 70),Z1808,Z1808⟩,⟨Z2684,Z7107,Z2684,Z2684⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5336 u22 22) u86 86),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u106 Z2116 106),(R Z6488 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3008 106),Z7642,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z353,(R Z4758 u100 100),Z353,Z353⟩,⟨Z1341,Z5647,Z1341,Z1341⟩,⟨Z2347,(R Z6713 u70 70),Z2347,Z2347⟩,Z3197⟩,⟨⟨Z576,(R (R (R Z4942 u22 22) u86 86) u100 100),Z576,Z576⟩,⟨(R (R Z1522 u22 22) u32 32),Z5867,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u113 Z2540 113),Z6859,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3357⟩,⟨⟨(R u15 Z734 15),(R Z5159 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1834,Z6128,Z1834,Z1834⟩,⟨(R u113 Z2739 113),Z7133,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3641⟩⟩,⟨⟨⟨Z162,Z3883,Z162,Z162⟩,⟨Z1171,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1171,Z1171⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6540,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3061 127),Z7688,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z429,(R (R (R Z4790 u22 22) u38 38) u86 86),Z429,Z429⟩,⟨(R Z1393 u95 95),(R Z5767 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2382,(R Z6746 u118 118),Z2382,Z2382⟩,(R u63 Z3232 63)⟩,⟨⟨(R u108 Z610 108),(R Z5018 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5957,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2594,(R Z6921 u70 70),Z2594,Z2594⟩,Z3433⟩,⟨⟨(R u15 Z760 15),Z5190,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1920,Z6236,Z1920,Z1920⟩,⟨(R u127 Z2837 127),Z7321,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5237 u84 84) u100 100),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z2028 u104 104),Z6328,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2926 49),(R Z7395 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z218,(R (R Z4262 u22 22) u86 86),Z218,Z218⟩,⟨Z1288,(R (R Z5411 u22 22) u86 86),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6599,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3113 108),(R Z7852 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4868 u38 38),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u96 Z1439 96),(R Z5802 u38 38),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6810,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨Z678,(R (R (R Z5057 u22 22) u84 84) u86 86),Z678,Z678⟩,⟨(R u106 Z1756 106),Z6025,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2656,Z7065,Z2656,Z2656⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z973 18),(R Z5310 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u40 (R Z2056 u38 38) 40),Z6448,(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R Z2990 u42 42),Z7577,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4608 u38 38),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1317,(R Z5553 u38 38),Z1317,Z1317⟩,⟨Z2312,Z6691,Z2312,Z2312⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z539 79),Z4917,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1493,Z5831,Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6836,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3320⟩,⟨⟨Z709,Z5110,Z709,Z709⟩,⟨(R Z1813 u100 100),(R Z6092 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7114,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5342 u22 22) u86 86) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6496,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3023 63),(R Z7650 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1369,Z5705,Z1369,Z1369⟩,⟨Z2358,(R Z6721 u70 70),Z2358,Z2358⟩,Z3210⟩,⟨⟨(R Z590 u44 44),(R (R Z4950 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1530 96),Z5871,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2544 49),Z6880,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3375⟩,⟨⟨(R u79 Z742 79),(R Z5164 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),Z6136,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2755,Z7151,Z2755,Z2755⟩,Z3661⟩⟩,⟨⟨⟨Z167,(R (R Z3911 u22 22) u86 86),Z167,Z167⟩,⟨(R u88 Z1218 88),(R (R (R Z5380 u22 22) u86 86) u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2181 106),Z6556,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3071,Z7709,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4795 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,(R Z5778 u100 100),Z1398,Z1398⟩,⟨(R u106 Z2386 106),Z6768,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z622 15),(R Z5024 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5972,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2598 49),(R Z6971 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3451⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6255,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),Z7334,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z789 79),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z6280,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2859,Z7343,Z2859,Z2859⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4038,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1241,(R (R (R Z5386 u22 22) u38 38) u86 86),Z1241,Z1241⟩,⟨Z2204,Z6567,Z2204,Z2204⟩,⟨(R Z3095 u44 44),(R Z7730 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4818,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,(R Z5783 u100 100),Z1409,Z1409⟩,⟨(R u106 Z2393 106),Z6778,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z646 79),Z5033,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5996,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6981 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R (R Z5274 u84 84) u100 100),Z924,Z924⟩,⟨(R u40 Z2038 40),Z6348,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2943 113),Z7424,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4279 u22 22) u38 38) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1297 18),(R (R Z5416 u22 22) u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u108 Z2278 108),Z6620,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3124⟩,⟨⟨(R u106 Z503 106),Z4879,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1470,(R Z5808 u38 38),Z1470,Z1470⟩,⟨(R u108 Z2493 108),Z6820,(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3291 127)⟩,⟨⟨Z686,(R Z5070 u84 84),Z686,Z686⟩,⟨Z1783,(R Z6040 u70 70),Z1783,Z1783⟩,⟨Z2667,Z7081,Z2667,Z2667⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z985 18),(R (R Z5323 u22 22) u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2104 u42 42),Z6464,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2997 106),Z7611,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4694,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1327,Z5563,Z1327,Z1327⟩,⟨Z2329,Z6700,Z2329,Z2329⟩,Z3182⟩,⟨⟨(R u79 Z551 79),(R Z4924 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1499 u95 95),Z5836,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2531 113),(R Z6846 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3327⟩,⟨⟨(R Z719 u70 70),(R Z5149 u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1821,Z6108,Z1821,Z1821⟩,⟨(R u49 Z2705 49),Z7119,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R Z1154 u24 24),(R (R Z5350 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2170 106),Z6523,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3037 63),Z7659,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4780 u84 84),Z406,Z406⟩,⟨Z1381,(R (R Z5758 u38 38) u100 100),Z1381,Z1381⟩,⟨(R (R Z2374 u38 38) u42 42),Z6735,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3222⟩,⟨⟨Z602,Z4975,Z602,Z602⟩,⟨(R u96 Z1542 96),Z5918,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2549 49),(R Z6889 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3408⟩,⟨⟨(R u79 Z748 79),Z5171,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1900,Z6156,Z1900,Z1900⟩,⟨(R (R Z2779 u22 22) u38 38),Z7171,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1993,Z6292,Z1993,Z1993⟩,⟨(R Z2881 u24 24),Z7352,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z194,(R (R (R Z4190 u22 22) u84 84) u86 86),Z194,Z194⟩,⟨Z1262,(R (R Z5393 u22 22) u86 86),Z1262,Z1262⟩,⟨(R Z2214 u44 44),Z6580,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),Z7763,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z476,(R Z4860 u100 100),Z476,Z476⟩,⟨Z1423,(R Z5788 u100 100),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6785,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z657 79),Z5049,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z6013,Z1712,Z1712⟩,⟨(R u113 Z2632 113),(R Z6998 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u17 17),(R (R Z5282 u38 38) u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u40 Z2048 40),Z6412,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2956 113),Z7441,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4298 u22 22) u86 86),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u18 Z1303 18),(R Z5522 u100 100),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u108 Z2287 108),Z6660,(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u63 Z3140 63)⟩,⟨⟨Z512,Z4890,Z512,Z512⟩,⟨Z1480,(R Z5812 u38 38),Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z6826,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z691,(R (R (R Z5079 u22 22) u38 38) u86 86),Z691,Z691⟩,⟨Z1788,(R Z6064 u70 70),Z1788,Z1788⟩,⟨Z2672,Z7098,Z2672,Z2672⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3845,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1038,(R (R (R Z5330 u22 22) u86 86) u100 100),Z1038,Z1038⟩,⟨Z2109,Z6480,Z2109,Z2109⟩,⟨(R u106 Z3005 106),Z7639,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4737,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1338 u82 82),Z5628,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2343,Z6708,Z2343,Z2343⟩,Z3194⟩,⟨⟨Z562,(R Z4935 u84 84),Z562,Z562⟩,⟨Z1510,Z5863,Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z6853,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3352⟩,⟨⟨(R Z723 u70 70),(R Z5155 u100 100),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1828,Z6123,Z1828,Z1828⟩,⟨(R u49 Z2717 49),Z7125,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3635⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨(R u88 Z1161 88),(R (R Z5359 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6535,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3051 127),(R Z7685 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4786 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1389 u95 95),(R Z5764 u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 Z2379 106),Z6740,(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u108 Z607 108),(R (R Z5012 u38 38) u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5942,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),(R (R Z6899 u70 70) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3418⟩,⟨⟨(R u79 Z755 79),Z5187,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R Z6164 u118 118),Z1911,Z1911⟩,⟨(R u63 Z2820 63),Z7297,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3749,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z878 18),(R (R Z5226 u38 38) u84 84),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R Z2024 u104 104),Z6311,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z7374,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z207 1),(R Z4231 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1285,(R (R Z5408 u22 22) u86 86),Z1285,Z1285⟩,⟨(R u108 Z2225 108),Z6592,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3109 108),Z7795,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4865 u100 100),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1430,(R Z5793 u38 38),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6792,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3260 127)⟩,⟨⟨Z669,Z5053,Z669,Z669⟩,⟨(R Z1736 u42 42),Z6020,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2636 113),Z7056,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z5303 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z6436,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z2978,Z7568,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4554 u38 38) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1307,(R Z5548 u100 100),Z1307,Z1307⟩,⟨Z2302,(R Z6668 u118 118),Z2302,Z2302⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z525 15),Z4900,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1490,Z5824,Z1490,Z1490⟩,⟨(R u49 Z2519 49),Z6830,(R u49 Z2519 49),(R u49 Z2519 49)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z703,(R (R Z5087 u22 22) u86 86),Z703,Z703⟩,⟨Z1809,(R Z6087 u70 70),Z1809,Z1809⟩,⟨(R Z2694 u100 100),Z7108,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1070 u86 86),(R (R Z5337 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,Z6491,Z2135,Z2135⟩,⟨(R u106 Z3010 106),Z7643,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z354,(R Z4759 u38 38),Z354,Z354⟩,⟨Z1343,(R (R Z5663 u38 38) u100 100),Z1343,Z1343⟩,⟨Z2348,(R Z6715 u70 70),Z2348,Z2348⟩,Z3200⟩,⟨⟨Z579,(R (R (R Z4943 u22 22) u38 38) u86 86),Z579,Z579⟩,⟨(R (R Z1526 u22 22) u32 32),Z5868,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2541,Z6862,Z2541,Z2541⟩,Z3359⟩,⟨⟨(R u15 Z737 15),(R Z5160 u38 38),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z1837 40),Z6131,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2743 113),Z7134,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3642⟩⟩,⟨⟨⟨Z163,Z3884,Z163,Z163⟩,⟨(R Z1181 u95 95),(R (R (R Z5377 u22 22) u86 86) u100 100),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6547,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3062 127),Z7693,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4791 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z5774 u100 100),Z1394,Z1394⟩,⟨Z2383,Z6747,Z2383,Z2383⟩,(R u63 Z3233 63)⟩,⟨⟨(R u108 Z611 108),(R Z5019 u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5959,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2595 49),(R Z6922 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3434⟩,⟨⟨(R u15 Z762 15),Z5191,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1922,Z6244,Z1922,Z1922⟩,⟨(R u127 Z2840 127),Z7331,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5245 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2029,Z6336,Z2029,Z2029⟩,⟨(R u49 Z2929 49),Z7396,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4266 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1290 18),(R (R Z5412 u22 22) u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6600,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u106 Z495 106),(R Z4872 u38 38),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1444 u84 84),(R Z5803 u38 38),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2454,Z6815,Z2454,Z2454⟩,(R u63 Z3267 63)⟩,⟨⟨Z680,(R (R Z5063 u84 84) u100 100),Z680,Z680⟩,⟨(R u106 Z1758 106),Z6027,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2657,Z7067,Z2657,Z2657⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3814,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z974 18),(R Z5311 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2083,Z6452,Z2083,Z2083⟩,⟨(R Z2991 u42 42),Z7585,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4610 u38 38),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1318,(R Z5554 u38 38),Z1318,Z1318⟩,⟨Z2313,Z6692,Z2313,Z2313⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z543 79),Z4919,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1494 u95 95),Z5832,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2527 113),(R Z6837 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3321⟩,⟨⟨Z710,Z5111,Z710,Z710⟩,⟨(R Z1814 u100 100),(R (R Z6095 u70 70) u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7115,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R (R (R Z5343 u22 22) u38 38) u86 86),Z1075,Z1075⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6500,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3024 63),Z7651,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4770 u84 84),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1370,(R (R Z5753 u38 38) u100 100),Z1370,Z1370⟩,⟨Z2364,(R Z6727 u70 70),Z2364,Z2364⟩,Z3213⟩,⟨⟨Z593,(R (R Z4951 u22 22) u86 86),Z593,Z593⟩,⟨Z1532,Z5874,Z1532,Z1532⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6881 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3376⟩,⟨⟨(R u79 Z743 79),Z5166,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),Z6140,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2774 u38 38),Z7162,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3663⟩⟩,⟨⟨⟨Z172,(R (R Z3986 u22 22) u86 86),Z172,Z172⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R (R Z5381 u22 22) u86 86) u100 100),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2182 106),Z6559,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3073,Z7720,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4796 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R Z5779 u100 100),Z1402,Z1402⟩,⟨(R u106 Z2387 106),Z6769,(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z630 15),(R Z5025 u38 38),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5980,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6972 u70 70),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3452⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1972 u70 70) u104 104),Z6256,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2849 127),Z7339,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1977,Z6283,Z1977,Z1977⟩,⟨Z2860,Z7349,Z2860,Z2860⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4058 u22 22) u86 86),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1242,(R (R (R Z5387 u22 22) u38 38) u86 86),Z1242,Z1242⟩,⟨(R Z2210 u44 44),Z6568,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3096 u44 44),Z7731,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z459,Z4822,Z459,Z459⟩,⟨Z1410,(R Z5784 u100 100),Z1410,Z1410⟩,⟨Z2394,Z6781,Z2394,Z2394⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z647 79),Z5035,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6000,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6989 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R (R Z5275 u84 84) u100 100),Z927,Z927⟩,⟨(R u40 Z2039 40),Z6404,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2946 113),Z7425,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4280 u22 22) u38 38) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1298,(R (R Z5417 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6623 u118 118),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u106 Z504 106),Z4880,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1471,(R Z5809 u38 38),Z1471,Z1471⟩,⟨(R Z2504 u104 104),Z6821,(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3292 127)⟩,⟨⟨Z688,(R Z5071 u84 84),Z688,Z688⟩,⟨Z1785,(R Z6052 u70 70),Z1785,Z1785⟩,⟨Z2668,Z7095,Z2668,Z2668⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z986 18),(R (R Z5324 u22 22) u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2105 u42 42),Z6471,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3001 106),Z7629,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4696,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1330,Z5577,Z1330,Z1330⟩,⟨Z2338,(R Z6703 u118 118),Z2338,Z2338⟩,Z3188⟩,⟨⟨(R u79 Z555 79),(R (R Z4927 u84 84) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z5853,Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z6847,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3342⟩,⟨⟨Z720,(R Z5152 u100 100),Z720,Z720⟩,⟨Z1822,Z6112,Z1822,Z1822⟩,⟨(R u49 Z2706 49),Z7120,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩⟩,⟨⟨⟨Z146,Z3875,Z146,Z146⟩,⟨(R u88 Z1156 88),(R (R Z5351 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2171 106),Z6524,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3045 127),Z7682,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4781 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,(R (R Z5760 u38 38) u100 100),Z1382,Z1382⟩,⟨(R u106 Z2375 106),Z6736,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u108 Z604 108),(R Z4981 u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1545,Z5922,Z1545,Z1545⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6890 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3412⟩,⟨⟨(R u79 Z750 79),Z5178,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,Z6159,Z1901,Z1901⟩,⟨Z2806,(R Z7172 u118 118),Z2806,Z2806⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z6300,Z2015,Z2015⟩,⟨(R u88 Z2892 88),Z7359,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1265,(R (R Z5394 u22 22) u86 86),Z1265,Z1265⟩,⟨(R u108 Z2217 108),Z6587,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3106,(R Z7766 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R Z481 u42 42),(R Z4862 u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1424,(R Z5790 u38 38),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6789,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z658 79),Z5050,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6015,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2633 113),(R Z7031 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3791,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z964 u84 84),(R (R Z5283 u38 38) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2049 40),Z6416,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2958 113),Z7450,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4302 u22 22) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1304,(R (R Z5542 u38 38) u100 100),Z1304,Z1304⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6663,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z518 15),Z4894,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1481,(R Z5813 u38 38),Z1481,Z1481⟩,⟨(R u49 Z2515 49),(R Z6827 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z692,(R (R Z5083 u22 22) u86 86),Z692,Z692⟩,⟨Z1789,(R Z6068 u70 70),Z1789,Z1789⟩,⟨Z2673,Z7104,Z2673,Z2673⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R (R Z5331 u22 22) u38 38) u86 86),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u106 Z2110 106),Z6484,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3006,Z7640,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z346 79),(R Z4742 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1339 u82 82),Z5629,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2344,(R Z6711 u118 118),Z2344,Z2344⟩,Z3195⟩,⟨⟨Z565,(R (R Z4938 u22 22) u86 86),Z565,Z565⟩,⟨Z1519,Z5864,Z1519,Z1519⟩,⟨(R u113 Z2538 113),(R Z6854 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3353⟩,⟨⟨(R u15 Z730 15),(R Z5156 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1830 40),Z6124,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2719 49),(R Z7126 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨(R u88 Z1162 88),(R (R Z5360 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6536,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3056 127),Z7686,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4787 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1390 u95 95),(R Z5765 u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2380 106),Z6744,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R Z3228 u118 118)⟩,⟨⟨Z608,(R Z5013 u100 100),Z608,Z608⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5955 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6900 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3420⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5188,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1918,Z6167,Z1918,Z1918⟩,⟨(R u63 Z2824 63),Z7304,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z879 18),(R Z5227 u84 84),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R Z2025 u104 104),Z6312,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),Z7392,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4254 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1286,(R (R Z5409 u22 22) u86 86),Z1286,Z1286⟩,⟨Z2235,(R Z6595 u118 118),Z2235,Z2235⟩,⟨(R u108 Z3111 108),Z7816,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4866 u100 100),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u96 Z1432 96),(R Z5794 u38 38),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6806,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z671,Z5054,Z671,Z671⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6023 u118 118),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2647,Z7057,Z2647,Z2647⟩,Z3495⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3810,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z969,(R Z5307 u84 84),Z969,Z969⟩,⟨(R u40 (R Z2053 u38 38) 40),Z6440,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R Z2986 u42 42),Z7574,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4590 u38 38),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1308 18),(R Z5550 u100 100),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2303,Z6671,Z2303,Z2303⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z530 15),(R Z4912 u38 38),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1491,Z5825,Z1491,Z1491⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6831,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3317⟩,⟨⟨Z704,(R Z5105 u100 100),Z704,Z704⟩,⟨Z1810,(R Z6088 u70 70),Z1810,Z1810⟩,⟨(R Z2695 u84 84),Z7109,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1071 u86 86),(R (R Z5338 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6492,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u106 Z3011 106),Z7646,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u40 Z357 40),Z4760,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1364,(R Z5671 u100 100),Z1364,Z1364⟩,⟨Z2351,(R Z6719 u70 70),Z2351,Z2351⟩,Z3201⟩,⟨⟨(R Z587 u44 44),(R (R Z4948 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 Z1527 96),Z5869,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2542 49),Z6878,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3365⟩,⟨⟨(R u15 Z739 15),(R Z5161 u38 38),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,Z6132,Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z7136,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3645⟩⟩,⟨⟨⟨Z164,Z3885,Z164,Z164⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R (R Z5378 u22 22) u86 86) u100 100),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2179 106),Z6548,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3063 127),Z7694,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4793 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1396,(R Z5775 u100 100),Z1396,Z1396⟩,⟨Z2384,Z6764,Z2384,Z2384⟩,(R u63 Z3235 63)⟩,⟨⟨Z612,(R Z5020 u100 100),Z612,Z612⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5960,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2596 49),(R Z6929 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3437⟩,⟨⟨(R u15 Z763 15),Z5192,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,Z6248,Z1923,Z1923⟩,⟨(R u127 Z2841 127),Z7332,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R (R Z5268 u38 38) u84 84) u100 100),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u40 Z2035 40),Z6339,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u49 Z2930 49),Z7411,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4274 u22 22) u86 86) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1291,(R (R Z5413 u22 22) u86 86),Z1291,Z1291⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6608,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3115⟩,⟨⟨(R u106 Z498 106),(R Z4873 u38 38),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1447,(R Z5804 u38 38),Z1447,Z1447⟩,⟨(R u40 Z2468 40),Z6817,(R u40 Z2468 40),(R u40 Z2468 40)⟩,(R u63 Z3269 63)⟩,⟨⟨Z682,(R Z5065 u84 84),Z682,Z682⟩,⟨(R Z1761 u100 100),Z6028,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2664,Z7070,Z2664,Z2664⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨Z978,(R Z5312 u84 84),Z978,Z978⟩,⟨Z2095,Z6455,Z2095,Z2095⟩,⟨Z2992,Z7587,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),Z4634,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1320,(R Z5555 u38 38),Z1320,Z1320⟩,⟨Z2318,(R Z6695 u118 118),Z2318,Z2318⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z544 79),Z4920,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1495 u95 95),Z5833,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2528 113),Z6838,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3324⟩,⟨⟨Z713,Z5114,Z713,Z713⟩,⟨(R Z1815 u100 100),(R (R Z6096 u70 70) u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7116 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,(R (R Z5346 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u106 Z2167 106),Z6512,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3025 63),Z7656,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4774 u84 84) u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1371,(R (R Z5755 u38 38) u100 100),Z1371,Z1371⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6728 u70 70),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3215⟩,⟨⟨(R u108 Z595 108),Z4966,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1536,Z5882,Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z6882,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3378⟩,⟨⟨(R u79 Z744 79),Z5167,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),Z6147,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7167,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3665⟩⟩,⟨⟨⟨Z178,(R Z4014 u38 38),Z178,Z178⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5382 u22 22) u38 38) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2187 106),Z6560,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3082,Z7727,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4797 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R Z5780 u100 100),Z1403,Z1403⟩,⟨Z2388,Z6775,Z2388,Z2388⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z633 15),(R Z5026 u38 38),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5984,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6973 u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3454⟩,⟨⟨(R u79 Z786 79),(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z6260,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2850 127),Z7340,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27239 ok27239)
