import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s22685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981891932828155950) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 9150422830154240180278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 925713) (lf 7969840191345168711688) (lf 925713) (lf 925713)) (node (lf 114852675792889672658288700) (lf 1044942872669356080) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1138699) (lf 702640708586242064) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 860285394489851912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120967257) (lf 8117513225325939146764) (lf 8120967257) (lf 8120967257)) (node (lf 3178789) (lf 8117513259410799607882) (lf 3178789) (lf 3178789))) (node (node (lf 5570453523) (lf 1008885488885170192) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 134148203995172) (lf 1531963) (lf 1531963)) (node (lf 133056343589026) (lf 7969903248337021779988) (lf 133056343589026) (lf 133056343589026)) (lf 3359067)) (node (node (lf 85837127663781805736280076) (lf 8265069172313467502620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 972888576562495562) (lf 118211393151111) (lf 118211393151111)) (node (lf 16309182643) (lf 1099005860212703268) (lf 16309182643) (lf 16309182643)) (lf 981891930814890000))) (node (node (node (lf 1204363) (lf 107214598438966) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 102262903799866) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832836819) (lf 666609714423037964) (lf 14832836819) (lf 14832836819)) (node (lf 2056431) (lf 909830483788398648) (lf 2056431) (lf 2056431))) (node (node (lf 1206980094170578948) (lf 8264843985735028801552) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466419) (lf 105012755988492) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 945837291111481364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244337)) (node (node (lf 10537312389) (lf 1116985074618007576) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311931) (lf 108864469516336) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 972868784883023908) (lf 16577781959) (lf 16577781959)) (lf 3211625)) (node (node (lf 1319063) (lf 7600878305864728363048) (lf 1319063) (lf 1319063)) (node (lf 860229) (lf 1099005865245966440) (lf 860229) (lf 860229)) (node (lf 8121147447) (lf 909818389160460326) (lf 8121147447) (lf 8121147447)) (lf 117660831105048))) (node (node (node (lf 10000343173) (lf 981891934036115520) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 8265105228598277226574) (lf 57727649128457) (lf 57727649128457)) (node (lf 16443482309) (lf 972854491231846412) (lf 16443482309) (lf 16443482309)) (node (lf 17249018081) (lf 990902974870536248) (lf 17249018081) (lf 17249018081))) (node (node (lf 5301723143) (lf 7895990169053459496976) (lf 5301723143) (lf 5301723143)) (node (lf 16443138197) (lf 1098955282677751820) (lf 16443138197) (lf 16443138197)) (node (lf 1826911) (lf 909808493555744788) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 48929945329673) (lf 963883575726948376) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564859) (lf 107758515421240) (lf 1564859) (lf 1564859)) (node (lf 136355080093864) (lf 103358120001572) (lf 136355080093864) (lf 136355080093864)) (lf 3506553)) (node (node (lf 6509830173) (lf 8265069178910537269288) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 9002677715489687502856) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528305946681) (lf 7453286339975785627690) (lf 66528305946681) (lf 66528305946681)) (lf 878307490923020316))) (node (node (node (lf 13356032135) (lf 117660831318102) (lf 13356032135) (lf 13356032135)) (node (lf 837765199679471754) (lf 981902374833176662) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 103367511432038939215052822) (lf 945832893065134092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178773) (lf 9002902928456405270596) (lf 3178773) (lf 3178773))) (node (node (lf 1140957193) (lf 8043645186436697161744) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161190) (lf 12818186276) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9445746397716005191840) (lf 7748479269057321205780) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260743)) (node (node (lf 14698111123) (lf 6862945485923151052828) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 972885278027612228) (lf 581699) (lf 581699)) (node (lf 13577380161132323209264) (lf 990900775847247908) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 95668450910254)) (node (node (lf 319523) (lf 819750797209681966) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 7231889363602151653384) (lf 61028197556295) (lf 61028197556295)) (node (lf 1121531563521933528) (lf 972875381952888880) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 864783498371137576)))) (node (node (node (node (lf 90119) (lf 107214061568046) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 9150449851752004452406) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470404365078690807826) (lf 8560172030501967134728) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1056863) (lf 1044943972181000240) (lf 1056863) (lf 1056863))) (node (node (lf 5033271307) (lf 864770297587499024) (lf 5033271307) (lf 5033271307)) (node (lf 35737416622121) (lf 882780300131205128) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101272279) (lf 9002983962463372509196) (lf 15101272279) (lf 15101272279)) (node (lf 3309861) (lf 9002983996548232970314) (lf 3309861) (lf 3309861))) (node (node (lf 14161240211) (lf 79173159616528) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 909832139229970470) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 8117513229723985657876) (lf 7852564549) (lf 7852564549)) (lf 3277149)) (node (node (lf 6936696433977169445004) (lf 1008892085954936860) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 963883583311200390) (lf 972892981051457618) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727597867109) (lf 7453250308979743342630) (lf 68727597867109) (lf 68727597867109)) (lf 107212048302096))) (node (node (node (lf 1089541) (lf 864793393975787578) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 927847083871420480) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832787653) (lf 7453151215494289850380) (lf 14832787653) (lf 14832787653)) (node (lf 1958079) (lf 1044938474622779448) (lf 1958079) (lf 1958079))) (node (node (lf 10537246859) (lf 6715371526736136437776) (lf 10537246859) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 846753702135431180) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555816989) (lf 1098959680723779604) (lf 53332555816989) (lf 53332555816989)) (lf 3277107)) (node (node (lf 1677910035) (lf 95665028186136) (lf 1677910035) (lf 1677910035)) (node (lf 12953559227) (lf 120959097602096) (lf 12953559227) (lf 12953559227)) (node (lf 1908841) (lf 909820588183601188) (lf 1908841) (lf 1908841)) (lf 3441009)) (node (node (lf 1269911) (lf 9150404808059149271080) (lf 1269911) (lf 1269911)) (node (lf 729097) (lf 630578718380752904) (lf 729097) (lf 729097)) (node (lf 16712130775) (lf 1044926379994841126) (lf 16712130775) (lf 16712130775)) (lf 10939662360))) (node (node (node (lf 1006706695) (lf 107215269527616) (lf 1006706695) (lf 1006706695)) (node (lf 15570641062) (lf 8265123242996786741326) (lf 15570641062) (lf 15570641062)) (node (lf 1098999269854691524) (lf 747674507715854348) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3162371) (lf 990910671452045368) (lf 3162371) (lf 3162371))) (node (node (lf 11745239183) (lf 9150368766067990708240) (lf 11745239183) (lf 11745239183)) (node (lf 134153036513428) (lf 846758098034458644) (lf 134153036513428) (lf 134153036513428)) (node (lf 778319) (lf 1098959680723877908) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 84628054144109948558278664) (lf 1117005965339246616) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738222010417) (lf 122610042732600) (lf 35738222010417) (lf 35738222010417)) (node (lf 13355992209000575352874) (lf 115454224302116) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3375485)) (node (node (lf 4362346513) (lf 8265105207707556298792) (lf 4362346513) (lf 4362346513)) (node (lf 1810635) (lf 846751500763168776) (lf 1810635) (lf 1810635)) (node (lf 113643749955258445145505848) (lf 7453367404769078444074) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981874339434151964))) (node (node (node (lf 1677860873) (lf 1008926176385433690) (lf 1677860873) (lf 1677860873)) (node (lf 1548429) (lf 9150593986731289870426) (lf 1548429) (lf 1548429)) (node (lf 9076798002144061571270) (lf 7305793435686459179020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375385) (lf 8560262135479863541828) (lf 3375385) (lf 3375385))) (node (node (lf 720655664502898824) (lf 864770301614358544) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558569) (lf 107764957872164) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 7748515297854340235284) (lf 876645) (lf 876645)) (lf 3195211)) (node (node (lf 8043618171440365453450) (lf 756690507627036700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 1044942872669577284) (lf 1630403) (lf 1630403)) (node (lf 7852679251) (lf 972888576092618788) (lf 7852679251) (lf 7852679251)) (lf 107212047581200)) (node (node (lf 1400995) (lf 8265006131814288850990) (lf 1400995) (lf 1400995)) (node (lf 999912930287337614) (lf 846751500763267080) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615723) (lf 108856349229104) (lf 8389615723) (lf 8389615723)) (lf 1008898686447255592)))) (node (node (node (node (lf 1138821) (lf 864791194952532022) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 8265123229802647207990) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309215443) (lf 9002920909869565952008) (lf 16309215443) (lf 16309215443)) (node (lf 909407) (lf 1098993765584617520) (lf 909407) (lf 909407))) (node (node (lf 11476885643) (lf 79172353589264) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446959) (lf 972882532000006152) (lf 62126769446959) (lf 62126769446959)) (node (lf 136354476007638) (lf 747678904554389524) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260711) (lf 8560280157574954451026) (lf 3260711) (lf 3260711))) (node (node (lf 15944596496403) (lf 1116978477548142616) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109995) (lf 1044940128319766570) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274535) (lf 9002983966861419020308) (lf 7047274535) (lf 7047274535)) (lf 3375457)) (node (node (lf 8117414157133615890572) (lf 7084333443002902364200) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7047012421) (lf 1098993770618060882) (lf 7047012421) (lf 7047012421)) (node (lf 1675407238955417700) (lf 882796790993518630) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 92369915805720))) (node (node (node (lf 4630585349) (lf 981891933633462330) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061861) (lf 8265123235300205346880) (lf 31339370061861) (lf 31339370061861)) (node (lf 14161584277) (lf 8559955859918876213260) (lf 14161584277) (lf 14161584277)) (node (lf 8658067569) (lf 1098986069003108408) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537279629) (lf 7895963147455695224848) (lf 10537279629) (lf 10537279629)) (node (lf 16308953267) (lf 909832137485139980) (lf 16308953267) (lf 16308953267)) (node (lf 1567305453124927516) (lf 9002758786880050085908) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3424567)) (node (node (lf 5838921751) (lf 1008906378532012056) (lf 5838921751) (lf 5838921751)) (node (lf 1581245) (lf 134148203995184) (lf 1581245) (lf 1581245)) (node (lf 66528037642281) (lf 103358119936036) (lf 66528037642281) (lf 66528037642281)) (lf 3178869)) (node (node (lf 1564823) (lf 837761897989619752) (lf 1564823) (lf 1564823)) (node (lf 58829979607051) (lf 8117197971152999383048) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577781975) (lf 7969876236634862157862) (lf 16577781975) (lf 16577781975)) (lf 756694358065217564))) (node (node (node (lf 9597689991) (lf 1008919577168183374) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 1008919573745631310) (lf 1400875) (lf 1400875)) (node (lf 1098999269451923604) (lf 846753699786522636) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3285391) (lf 1098999263142838328) (lf 3285391) (lf 3285391))) (node (node (lf 11745222791) (lf 819734304535265296) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 909808494965243924) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 882786895388934164) (lf 1827023) (lf 1827023)) (lf 3506497)) (node (node (lf 3959660571) (lf 1117010363385823256) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288176160) (lf 972882535489667132) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449960495) (lf 134148203675684) (lf 7449960495) (lf 7449960495)) (lf 3539325)) (node (node (lf 12953329821) (lf 981877085260431400) (lf 12953329821) (lf 12953329821)) (node (lf 1613965) (lf 945830694041714696) (lf 1613965) (lf 1613965)) (node (lf 136905775456473) (lf 7453376411968333201450) (lf 136905775456473) (lf 136905775456473)) (lf 89620667564060))) (node (node (node (lf 92918464454791) (lf 123156241973344) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189349391) (lf 1117015860944175200) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798001593970114710) (lf 7969885229540465754124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391773) (lf 7969903275824812474438) (lf 3391773) (lf 3391773))) (node (node (lf 87970662170760) (lf 927820695592353808) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136297) (lf 111063492804644) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 9002893894868871446548) (lf 942183) (lf 942183)) (lf 3342667)) (node (node (lf 51129505521677) (lf 783712105391308828) (lf 51129505521677) (lf 51129505521677)) (node (lf 1459221259480481796) (lf 972886377539240006) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7718199347) (lf 990907372917112868) (lf 7718199347) (lf 7718199347)) (lf 783715955024183312)) (node (node (lf 10773348921001831055364) (lf 927837188266770478) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 794703) (lf 1044909887320358920) (lf 794703) (lf 794703)) (node (lf 16846315707) (lf 120952453529648) (lf 16846315707) (lf 16846315707)) (lf 878301994572759086)))) (node (node (node (node (lf 1138823) (lf 981891933365026870) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1116992771199991862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309182611) (lf 666609713080860684) (lf 16309182611) (lf 16309182611)) (node (lf 2105583) (lf 1098999263142838320) (lf 2105583) (lf 2105583))) (node (node (lf 9887580933094851559428) (lf 6420169578360718196752) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695639569) (lf 1044909887320743944) (lf 62125695639569) (lf 62125695639569)) (node (lf 104576584825608357357895706) (lf 846758097832935444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244331)) (node (node (lf 1243008891726479364) (lf 927833887449874456) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9224227824150619963546) (lf 105015977410608) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257863) (lf 91262686642212) (lf 15638257863) (lf 15638257863)) (lf 3514795)) (node (node (lf 778263) (lf 783718701655769128) (lf 778263) (lf 778263)) (node (lf 581641) (lf 1044953867785855064) (lf 581641) (lf 581641)) (node (lf 2007283) (lf 1044926379994775590) (lf 2007283) (lf 2007283)) (lf 107214866432024))) (node (node (node (lf 2483200005) (lf 107214866972730) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 9150593972437638709312) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832836757) (lf 882782497342259212) (lf 14832836757) (lf 14832836757)) (node (lf 8658034785) (lf 990900775847247928) (lf 8658034785) (lf 8658034785))) (node (node (lf 1171471) (lf 756683910557270032) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 972854491702034444) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832853149) (lf 81367618945044) (lf 14832853149) (lf 14832853149)) (lf 3277113)) (node (node (lf 14429642887) (lf 927847081589604376) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 945860937054306354) (lf 516155) (lf 516155)) (node (lf 136904835915945) (lf 120952453464100) (lf 136904835915945) (lf 136904835915945)) (lf 3252619)) (node (node (lf 1318945) (lf 864783494948585512) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 666607515399782408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528440393785) (lf 8560262118987189125158) (lf 66528440393785) (lf 66528440393785)) (lf 878301993364799516))) (node (node (node (lf 11208351879) (lf 113262784905294) (lf 11208351879) (lf 11208351879)) (node (lf 12550791339) (lf 113258020077646) (lf 12550791339) (lf 12550791339)) (node (lf 48934106587159) (lf 990868890009862156) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244301) (lf 8560181066288524214332) (lf 3244301) (lf 3244301))) (node (node (lf 26939175854093) (lf 837748703044780048) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 1098983322371915796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 141302345474265) (lf 1044916484390191124) (lf 141302345474265) (lf 141302345474265)) (lf 3260741)) (node (node (lf 6107389979) (lf 1117015860944044056) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151776) (lf 909834883244310596) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040714415) (lf 1044942872669356068) (lf 16040714415) (lf 16040714415)) (lf 3473791)) (node (node (lf 15101075617) (lf 1116985074618597416) (lf 15101075617) (lf 15101075617)) (node (lf 5302214727) (lf 747672308155727880) (lf 5302214727) (lf 5302214727)) (node (lf 141303956185305) (lf 9002920928561263624234) (lf 141303956185305) (lf 141303956185305)) (lf 107212853706780))) (node (node (node (lf 756683911430455428) (lf 123158389555296) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91277957943850287122169870) (lf 860268901815189512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348761) (lf 7969903243938975268876) (lf 53332287348761) (lf 53332287348761)) (node (lf 3359007) (lf 8560262136579375169606) (lf 3359007) (lf 3359007))) (node (node (lf 1812111379) (lf 963849492611383312) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023577) (lf 120959097602084) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 8117459186528457113620) (lf 1892547) (lf 1892547)) (lf 3293523)) (node (node (lf 51131384569869) (lf 8265006121918684200988) (lf 51131384569869) (lf 51131384569869)) (node (lf 6912925767) (lf 1098987168514957382) (lf 6912925767) (lf 6912925767)) (node (lf 16443662515) (lf 1044953867785797668) (lf 16443662515) (lf 16443662515)) (lf 878307490117713936)) (node (node (lf 30239724216359) (lf 9150593962542034059310) (lf 30239724216359) (lf 30239724216359)) (node (lf 6510206993) (lf 972852292208754696) (lf 6510206993) (lf 6510206993)) (node (lf 70926889558109) (lf 990895278289027120) (lf 70926889558109) (lf 70926889558109)) (lf 878307492130979886))))) (node (node (node (node (node (lf 90117) (lf 1008901984982138926) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 7600923349557583544374) (lf 100617059377319) (lf 100617059377319)) (node (lf 7584096273) (lf 8560136001704948105224) (lf 7584096273) (lf 7584096273)) (node (lf 14020102025499227422780) (lf 1098986069003108400) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1006739467) (lf 756683904919994384) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 105012487716872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510288921) (lf 8560235083095773691916) (lf 6510288921) (lf 6510288921)) (node (lf 3195173) (lf 8560235117180634153034) (lf 3195173) (lf 3195173))) (node (node (lf 12013707411) (lf 9150593946049359642640) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 105014500917286) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 8117477200926966628372) (lf 7852597349) (lf 7852597349)) (lf 3490139)) (node (node (lf 121506572230805) (lf 927827292662120476) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007486173319) (lf 990902975072010314) (lf 127007486173319) (lf 127007486173319)) (node (lf 9224480056519836713138) (lf 765703199339659302) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008895936393117712))) (node (node (node (lf 1335435) (lf 1116999922186387510) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 7896134310629814681664) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564352197) (lf 6936642381429482881036) (lf 14564352197) (lf 14564352197)) (node (lf 2023663) (lf 945859281344233528) (lf 2023663) (lf 2023663))) (node (node (lf 1206980094371930116) (lf 702640714223419408) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 32439284424723) (lf 860278797688422412) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956382669815962) (lf 972858889278357524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162419)) (node (node (lf 1286293) (lf 819750793317302296) (lf 1286293) (lf 1286293)) (node (lf 68723570860061) (lf 111063492804656) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 1044926379994693668) (lf 16577781927) (lf 16577781927)) (lf 3457387)) (node (node (lf 1319055) (lf 7896026211044618059816) (lf 1319055) (lf 1319055)) (node (lf 565257) (lf 1099005860212703327) (lf 565257) (lf 565257)) (node (lf 7986667575) (lf 945847186716295206) (lf 7986667575) (lf 7986667575)) (lf 119859854393368))) (node (node (node (lf 13221568645) (lf 1008911880586788928) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 963883577471844430) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832672917) (lf 990868890009763852) (lf 14832672917) (lf 14832672917)) (node (lf 17249018049) (lf 1098989367538040888) (lf 17249018049) (lf 17249018049))) (node (node (lf 5301985295) (lf 8043564121643404345360) (lf 5301985295) (lf 5301985295)) (node (lf 16443220117) (lf 105013292859412) (lf 16443220117) (lf 16443220117)) (node (lf 794719) (lf 945837291111579668) (lf 794719) (lf 794719)) (lf 3506491)) (node (node (lf 48932092846101) (lf 981897974504865816) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564855) (lf 108864469516344) (lf 1564855) (lf 1564855)) (node (lf 16644907176) (lf 107756703383588) (lf 16644907176) (lf 16644907176)) (lf 3539321)) (node (node (lf 2214797329) (lf 927833889731887144) (lf 2214797329) (lf 2214797329)) (node (lf 14832722117) (lf 747672307484622856) (lf 14832722117) (lf 14832722117)) (node (lf 66527500640313) (lf 909820588183715882) (lf 66527500640313) (lf 66527500640313)) (lf 927848736091652124))) (node (node (node (lf 1122313) (lf 1117010368419266646) (lf 1122313) (lf 1122313)) (node (lf 12684976269) (lf 1008923971792142422) (lf 12684976269) (lf 12684976269)) (node (lf 119311441748167) (lf 972854491232010252) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277077) (lf 7969903274725300846660) (lf 3277077) (lf 3277077))) (node (node (lf 2214731789) (lf 8265006115321614434320) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161174) (lf 105015306240036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1153045214564941984) (lf 7969840197942238478356) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3342663)) (node (node (lf 12550627467) (lf 7084306414808068325404) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 990899682979577924) (lf 614467) (lf 614467)) (node (lf 1990771) (lf 1044943972181000228) (lf 1990771) (lf 1990771)) (lf 107214597963811)) (node (node (lf 352291) (lf 7084387489496965791790) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 7453250292487068925960) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153058410315186392) (lf 1098976173398310960) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 927833893154439208)))) (node (node (node (node (lf 155659) (lf 1116988376039227438) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 8265069186607118663734) (lf 127005875314855) (lf 127005875314855)) (node (lf 12470512451469747699730) (lf 7969885227341442498568) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1007735) (lf 1098987168514752560) (lf 1007735) (lf 1007735))) (node (node (lf 5033517067) (lf 927820693310210064) (lf 5033517067) (lf 5033517067)) (node (lf 26941189333009) (lf 891817738707189768) (lf 26941189333009) (lf 26941189333009)) (node (lf 16711885015) (lf 8560280119092047478796) (lf 16711885015) (lf 16711885015)) (node (lf 3326245) (lf 8560280153176907939914) (lf 3326245) (lf 3326245))) (node (node (lf 14161436819) (lf 819740897712504856) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 882810541734133802) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 8560235087493820203028) (lf 7852564517) (lf 7852564517)) (lf 3293533)) (node (node (lf 8117414157133615939732) (lf 85770229383196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035941177349128326) (lf 972892974609006674) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13724936103172250681444) (lf 801731996492890150) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1116999919636250640))) (node (node (node (lf 872488965) (lf 878307492936286266) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 9150512907644345892928) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443482323) (lf 7748299120674179547148) (lf 16443482323) (lf 16443482323)) (node (lf 9445859000902036996286) (lf 891820483057057848) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1155211) (lf 6862945479326081286160) (lf 1155211) (lf 1155211)) (node (lf 11289920815357025861650) (lf 882810539720867852) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605853) (lf 747678905225494548) (lf 68725718605853) (lf 68725718605853)) (lf 3309875)) (node (node (lf 1677910023) (lf 1116988373152940056) (lf 1677910023) (lf 1677910023)) (node (lf 12953559227) (lf 127556167467056) (lf 12953559227) (lf 12953559227)) (node (lf 66528037642341) (lf 945849385739436068) (lf 66528037642341) (lf 66528037642341)) (lf 3457393)) (node (node (lf 1269903) (lf 7084387486198430908456) (lf 1269903) (lf 1269903)) (node (lf 860169) (lf 7231754255613330292744) (lf 860169) (lf 860169)) (node (lf 16712130743) (lf 7231970444888118886438) (lf 16712130743) (lf 16712130743)) (lf 13087146008))) (node (node (node (lf 2617319431) (lf 1116999922857476160) (lf 2617319431) (lf 2617319431)) (node (lf 127554691580040) (lf 981897975981359182) (lf 127554691580040) (lf 127554691580040)) (node (lf 990910679371776148) (lf 7748398199865981878284) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3187075) (lf 1044953867785797688) (lf 3187075) (lf 3187075))) (node (node (lf 13892722831) (lf 783705508321542160) (lf 13892722831) (lf 13892722831)) (node (lf 16376021140) (lf 882810540257738772) (lf 16376021140) (lf 16376021140)) (node (lf 1843423) (lf 7969795161945964691476) (lf 1843423) (lf 1843423)) (lf 3375425)) (node (node (lf 84628054252200188107210772) (lf 981902372551442456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96716463925156082222497824) (lf 127550328922168) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1957999) (lf 118753161838628) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 6509830161) (lf 963862686750916648) (lf 6509830161) (lf 6509830161)) (node (lf 1663117) (lf 882780298319003656) (lf 1663117) (lf 1663117)) (node (lf 113643749955257345633878072) (lf 7969876238833885413418) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 981891931620196380))) (node (node (node (lf 2751602697) (lf 119857707090010) (lf 2751602697) (lf 2751602697)) (node (lf 12617859212) (lf 1117012562409291866) (lf 12617859212) (lf 12617859212)) (node (lf 8191327264458147414166) (lf 7969876222341210996748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3424537) (lf 9002983993249698086980) (lf 3424537) (lf 3424537))) (node (node (lf 720655664502898824) (lf 7896134284241535614992) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 107758515421220) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 7969876226739257507860) (lf 942181) (lf 942181)) (lf 3244363)) (node (node (lf 1286173) (lf 6862972507520915324956) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 1098986074036666436) (lf 1663171) (lf 1663171)) (node (lf 7852679219) (lf 990902974870536228) (lf 7852679219) (lf 7852679219)) (lf 878287698908119056)) (node (node (lf 1466531) (lf 864786793483468846) (lf 1466531) (lf 1466531)) (node (lf 1071978770998050958) (lf 882780298319101960) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389615707) (lf 111055640920112) (lf 8389615707) (lf 8389615707)) (lf 92369916395560)))) (node (node (node (node (lf 1204357) (lf 878307492667850806) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 9150566945342316298294) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430134419) (lf 8560262102494514708488) (lf 14430134419) (lf 14430134419)) (node (lf 115457138689183988937637950) (lf 990910671452045360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13624500363) (lf 1116971880478343184) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688721) (lf 972852292678778888) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 765693303332306964) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 9003002015344788996178) (lf 3309863) (lf 3309863))) (node (node (lf 15944596496389) (lf 783718697226534936) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010609527555859234970) (lf 105015306240048) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6912794663) (lf 8560280123490093989908) (lf 6912794663) (lf 6912794663)) (lf 3408225)) (node (node (lf 778273) (lf 7600842277067709333544) (lf 778273) (lf 778273)) (node (lf 4765294601) (lf 1098993765584724050) (lf 4765294601) (lf 4765294601)) (node (lf 1675407239156768868) (lf 891803990382477350) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 95668450738200))) (node (node (node (lf 1409392645) (lf 1008913531397734458) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 981890279399964736) (lf 26940786647049) (lf 26940786647049)) (node (lf 16443400341) (lf 9002677717688710758412) (lf 16443400341) (lf 16443400341)) (node (lf 8658067553) (lf 909835981346619448) (lf 8658067553) (lf 8658067553))) (node (node (lf 1187981) (lf 8264898028930557345808) (lf 1187981) (lf 1187981)) (node (lf 12550824083) (lf 909804096918732812) (lf 12550824083) (lf 12550824083)) (node (lf 15101305051) (lf 765693304271880212) (lf 15101305051) (lf 15101305051)) (lf 3506487)) (node (node (lf 12282159251) (lf 100063074762776) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 105015306289202) (lf 12953559197) (lf 12953559197)) (node (lf 7584161833) (lf 107756703318052) (lf 7584161833) (lf 7584161833)) (lf 3277173)) (node (node (lf 1564815) (lf 7600923341861002149928) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 9002641686692668473352) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781943) (lf 8560172046994641551398) (lf 16577781943) (lf 16577781943)) (lf 783715955829489692))) (node (node (node (lf 10134560903) (lf 1008919579315667022) (lf 10134560903) (lf 10134560903)) (node (lf 32438747488267) (lf 9150593980134220103758) (lf 32438747488267) (lf 32438747488267)) (node (lf 1098999269854576788) (lf 882782497342357516) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3318163) (lf 7305793462074738245692) (lf 3318163) (lf 3318163))) (node (node (lf 13892706439) (lf 9150404794865009737744) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 945837291984273428) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 891794094777892884) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 6107144219) (lf 1008926169741606936) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268019740704) (lf 891820491177246788) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449731119) (lf 1044938474622779428) (lf 7449731119) (lf 7449731119)) (lf 3359103)) (node (node (lf 15100813469) (lf 9150566937645734903848) (lf 15100813469) (lf 15100813469)) (node (lf 1810573) (lf 972852292208590856) (lf 1810573) (lf 1810573)) (node (lf 141303956283625) (lf 7748542331546732412970) (lf 141303956283625) (lf 141303956283625)) (lf 107212853608476))) (node (node (node (lf 92918464454789) (lf 123158389456992) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060967) (lf 123153624727648) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777753) (lf 8117459182130410602508) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 9002920943954426413126) (lf 3440925) (lf 3440925))) (node (node (lf 87970662154376) (lf 9150512881256066826256) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524279136281) (lf 115454224359460) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 7453376399873705295892) (lf 942187) (lf 942187)) (lf 3162451)) (node (node (lf 33537050976269) (lf 7084369465202851627036) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613957) (lf 1044943978019749958) (lf 1613957) (lf 1613957)) (node (lf 16577896691) (lf 1044950569250865188) (lf 16577896691) (lf 16577896691)) (lf 878297594512916496)) (node (node (lf 10773348921001831055364) (lf 963865985285799982) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 925775) (lf 846751500763332616) (lf 925775) (lf 925775)) (node (lf 16846119099) (lf 127550328602672) (lf 16846119099) (lf 16846119099)) (lf 837765199141748782)))) (node (node (node (node (lf 1204359) (lf 1008906383028650038) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 864793390553235514) (lf 1384489) (lf 1384489)) (node (lf 133605361377491) (lf 6124985642184786214924) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105567) (lf 846774590507515954) (lf 2105567) (lf 2105567))) (node (node (lf 9887580933094851559428) (lf 6862891436130552741904) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62126769446929) (lf 1098983321566609416) (lf 62126769446929) (lf 62126769446929)) (node (lf 9224371956933029675210) (lf 882786895388770324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309867)) (node (node (lf 1243008891927830532) (lf 963862685005709336) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 9224227823600260169882) (lf 103360468844592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257831) (lf 91263223513124) (lf 15638257831) (lf 15638257831)) (lf 3539297)) (node (node (lf 778255) (lf 9150368779262130241576) (lf 778255) (lf 778255)) (node (lf 5973270537) (lf 1098997069152944216) (lf 5973270537) (lf 5973270537)) (node (lf 2040053) (lf 846767993437749286) (lf 2040053) (lf 2040053)) (lf 105564055535640))) (node (node (node (lf 4630683653) (lf 927848738507571264) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 1116998268758130752) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443449541) (lf 891789696731217932) (lf 16443449541) (lf 16443449541)) (node (lf 8658034753) (lf 1044943972181000248) (lf 8658034753) (lf 8658034753))) (node (node (lf 3154255887) (lf 6715398548333900709904) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 990868890211549196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843421) (lf 846758097833033748) (lf 1843421) (lf 1843421)) (lf 3359035)) (node (node (lf 14429905047) (lf 1008911876090232856) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 972882534818578482) (lf 516151) (lf 516151)) (node (lf 16644907238) (lf 127550328537124) (lf 16644907238) (lf 16644907238)) (lf 3375481)) (node (node (lf 2214830105) (lf 9150449844055423057960) (lf 2214830105) (lf 2214830105)) (node (lf 14698537163) (lf 6936642379230459625480) (lf 14698537163) (lf 14698537163)) (node (lf 70926621122617) (lf 93462246850602) (lf 70926621122617) (lf 70926621122617)) (lf 837759151358033948))) (node (node (node (lf 13355835527) (lf 981902379597906006) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 8265123247394833252438) (lf 11745452171) (lf 11745452171)) (node (lf 65426781003847) (lf 882782497342423052) (lf 65426781003847) (lf 65426781003847)) (node (lf 3260685) (lf 7748524331441874059332) (lf 3260685) (lf 3260685))) (node (node (lf 1140973581) (lf 837748703850086416) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 1098959680724262932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 141302345441441) (lf 1098959680723943444) (lf 141302345441441) (lf 141302345441441)) (lf 3293509)) (node (node (lf 10537361547) (lf 136347495825432) (lf 10537361547) (lf 10537361547)) (node (lf 140750441922720) (lf 945863686705791044) (lf 140750441922720) (lf 140750441922720)) (node (lf 131407076245678) (lf 909835981346619428) (lf 131407076245678) (lf 131407076245678)) (lf 3506559)) (node (node (lf 1008911880453062800) (lf 92367299149864) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7449731147) (lf 747672308692598792) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812360920) (lf 8560280135584721895466) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 783718705078321192))) (node (node (node (lf 92368171745412) (lf 136352529055856) (lf 92368171745412) (lf 92368171745412)) (node (lf 91277957943850287122137102) (lf 105012487553032) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120901719) (lf 8117477196528920117260) (lf 8120901719) (lf 8120901719)) (node (lf 3440927) (lf 9003002008747719229510) (lf 3440927) (lf 3440927))) (node (node (lf 3422724115) (lf 8265123208911926280208) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 127556167467044) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 8560181044298291658772) (lf 1892515) (lf 1892515)) (lf 3342675)) (node (node (lf 85835946946058649289785356) (lf 864776897878818844) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5839052807) (lf 945866978798223434) (lf 5839052807) (lf 5839052807)) (node (lf 16577880275) (lf 1098997064119549988) (lf 16577880275) (lf 16577880275)) (lf 927831143100301328)) (node (node (lf 88858040197222780681601030) (lf 1116988373153480750) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7583948817) (lf 990866690986672136) (lf 7583948817) (lf 7583948817)) (node (lf 68727329235005) (lf 891820483057057840) (lf 68727329235005) (lf 68727329235005)) (lf 927837191689322542))))) (node (node (node (node (node (lf 155653) (lf 1008913530592428078) (lf 155653) (lf 155653)) (node (lf 96218610196615) (lf 8265006136212335362102) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728595) (lf 7305793433487435923464) (lf 1728595) (lf 1728595)) (node (lf 14020102025498824769596) (lf 945864778902454320) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1812045835) (lf 783705503086870544) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176664227982) (lf 860290892048072712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526963769369) (lf 9002956940865608237068) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227941) (lf 9002956974950468698186) (lf 3227941) (lf 3227941))) (node (node (lf 14161191059) (lf 1008885489690476560) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 105014500982822) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 8560199058696801173524) (lf 7047258181) (lf 7047258181)) (lf 3178845)) (node (node (lf 121506840682645) (lf 8043744272225569259548) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023044231) (lf 1044946177043005514) (lf 127008023044231) (lf 127008023044231)) (node (lf 2007157) (lf 765703199876530214) (lf 2007157) (lf 2007157)) (lf 1008913528579162128))) (node (node (node (lf 1335443) (lf 100066497888310) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 8043708263219759530048) (lf 31339370061863) (lf 31339370061863)) (node (lf 16443449555) (lf 7231790286609372577804) (lf 16443449555) (lf 16443449555)) (node (lf 2023615) (lf 972880879511109688) (lf 2023615) (lf 2023615))) (node (node (lf 9731940491) (lf 702640715028725776) (lf 9731940491) (lf 9731940491)) (node (lf 11289668611578869858322) (lf 765688908842614796) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810525) (lf 990873288056274964) (lf 1810525) (lf 1810525)) (lf 3195187)) (node (node (lf 1220741) (lf 864786790262095896) (lf 1220741) (lf 1220741)) (node (lf 68723839311901) (lf 115461539381296) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 93461709930532) (lf 15503777959) (lf 15503777959)) (lf 3285391)) (node (node (lf 1564833) (lf 8264961092519480180776) (lf 1564833) (lf 1564833)) (node (lf 7046995977) (lf 5460866824533992112136) (lf 7046995977) (lf 7046995977)) (node (lf 16712130803) (lf 972868784883171366) (lf 16712130803) (lf 16712130803)) (lf 123156241842200))) (node (node (node (lf 13221666949) (lf 1008913531800387648) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 9150548944137946316878) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443482261) (lf 1044912086343516172) (lf 16443482261) (lf 16443482261)) (node (lf 17248821441) (lf 990907372917112888) (lf 17248821441) (lf 17248821441))) (node (node (lf 9731956875) (lf 8264925050528321617936) (lf 9731956875) (lf 9731956875)) (node (lf 12617924756) (lf 105013292957716) (lf 12617924756) (lf 12617924756)) (node (lf 778331) (lf 972858889278455828) (lf 778331) (lf 778331)) (lf 3522875)) (node (node (lf 48932092846089) (lf 1008919572671741976) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564847) (lf 118760074313784) (lf 1564847) (lf 1564847)) (node (lf 8255266891) (lf 108856349229092) (lf 8255266891) (lf 8255266891)) (lf 3187075)) (node (node (lf 4362346521) (lf 9150512894450206359592) (lf 4362346521) (lf 4362346521)) (node (lf 1663173) (lf 74770012209160) (lf 1663173) (lf 1663173)) (node (lf 113643749955258445950812216) (lf 972870983906426922) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963859940924637212))) (node (node (node (lf 1677795335) (lf 117660831416406) (lf 1677795335) (lf 1677795335)) (node (lf 1548459) (lf 9150593984532266614870) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 990868890009927692) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293461) (lf 7969939303522319876164) (lf 3293461) (lf 3293461))) (node (node (lf 3288473613) (lf 864770300809052176) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220062870) (lf 12818251812) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1153045214564909216) (lf 8117414150532183326740) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375433)) (node (node (lf 14698111115) (lf 7600815248872875294748) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 990899676537126980) (lf 680003) (lf 680003)) (node (lf 7986913395) (lf 1098987168514752548) (lf 7986913395) (lf 7986913395)) (lf 119859854393379)) (node (node (lf 417827) (lf 837765195719196718) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 801715503818473480) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058410180968664) (lf 103358120001584) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 963862690173468712)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668451377198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 927841586313281590) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668770955282) (lf 8560181037701221892104) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1007711) (lf 1098989367538040880) (lf 1007711) (lf 1007711))) (node (node (lf 11476770955) (lf 981863889643962384) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688745) (lf 909832137216704520) (lf 62125695688745) (lf 62125695688745)) (node (lf 136904298930391) (lf 9003001976861882023948) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162407) (lf 9003002010946742485066) (lf 3162407) (lf 3162407))) (node (node (lf 7748434236364146507923) (lf 864776894657298456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 891817740988891178) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 9002956945263654748180) (lf 6778560549) (lf 6778560549)) (lf 3342685)) (node (node (lf 8117414157133615939724) (lf 6715398561528040243240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035945575395639430) (lf 990907373118521426) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1675407239156768882) (lf 91263223595046) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 107212048400400))) (node (node (node (lf 1409359877) (lf 927848738104918074) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 8043744292016778559552) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832787605) (lf 7969660049559096819724) (lf 14832787605) (lf 14832787605)) (node (lf 2105473) (lf 972885277557686328) (lf 2105473) (lf 2105473))) (node (node (lf 9731940485) (lf 7084306408210998558736) (lf 9731940485) (lf 9731940485)) (node (lf 12550856883) (lf 882782499154460684) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057693) (lf 7453232284685629177876) (lf 68725987057693) (lf 68725987057693)) (lf 3326259)) (node (node (lf 3691192343) (lf 864791188308672536) (lf 3691192343) (lf 3691192343)) (node (lf 1548475) (lf 127550328922160) (lf 1548475) (lf 1548475)) (node (lf 8121032805) (lf 97859890708516) (lf 8121032805) (lf 8121032805)) (lf 3482023)) (node (node (lf 1564827) (lf 7600896320263237877800) (lf 1564827) (lf 1564827)) (node (lf 7047159817) (lf 7453115184498247565320) (lf 7047159817) (lf 7047159817)) (node (lf 16577880279) (lf 7453331373773036159014) (lf 16577880279) (lf 16577880279)) (lf 136352529055768))) (node (node (node (lf 4764803079) (lf 105564056027200) (lf 4764803079) (lf 4764803079)) (node (lf 127554691580040) (lf 9150566958536455831630) (lf 127554691580040) (lf 127554691580040)) (node (lf 1098999269854691476) (lf 9002776796880513089548) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3219847) (lf 1098997064119550008) (lf 3219847) (lf 3219847))) (node (node (lf 11745222795) (lf 7084369458605781860368) (lf 11745222795) (lf 11745222795)) (node (lf 134153036513428) (lf 891817739512496148) (lf 134153036513428) (lf 134153036513428)) (node (lf 1827035) (lf 8117369114535909539860) (lf 1827035) (lf 1827035)) (lf 3408193)) (node (node (lf 84628054252200188107210760) (lf 1008923970718318616) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788228421268288241712) (lf 134153237332024) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584211023) (lf 120952453529636) (lf 7584211023) (lf 7584211023)) (lf 3416479)) (node (node (lf 6510092321) (lf 9150548923247225389096) (lf 6510092321) (lf 6510092321)) (node (lf 1810629) (lf 891787497707962376) (lf 1810629) (lf 1810629)) (node (lf 136905775554793) (lf 8117450191423830261802) (lf 136905775554793) (lf 136905775554793)) (lf 1008895937198424092))) (node (node (node (lf 2751668233) (lf 1117012567442522202) (lf 2751668233) (lf 2751668233)) (node (lf 1433647) (lf 119855089844314) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 8560172032700990390284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490073) (lf 9003056050843736145988) (lf 3490073) (lf 3490073))) (node (node (lf 79724123619464) (lf 8043708236831480463376) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524816023607) (lf 108856349286436) (lf 66524816023607) (lf 66524816023607)) (node (lf 827459) (lf 8117450179329202356244) (lf 827459) (lf 827459)) (lf 3260747)) (node (node (lf 15944730714125) (lf 7084333436405832597532) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 1098986069003329604) (lf 1728707) (lf 1728707)) (node (lf 7986896979) (lf 1044946171204288548) (lf 7986896979) (lf 7986896979)) (lf 756694357259911184)) (node (node (lf 1315073083908046852) (lf 9150449847353957941294) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1071978770998018190) (lf 972852292208689160) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615675) (lf 115454224302128) (lf 8389615675) (lf 8389615675)) (lf 92369916493864)))) (node (node (node (node (lf 1335429) (lf 927848737836482614) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1008906379606097974) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309248211) (lf 8560280116893024223240) (lf 16309248211) (lf 16309248211)) (node (lf 2105595) (lf 1044953867785797680) (lf 2105595) (lf 2105595))) (node (node (lf 7453250302387237781643) (lf 79173158895632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416572945) (lf 990896930509520904) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133398278219) (lf 81367081975828) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162411) (lf 9003056058540317540434) (lf 3162411) (lf 3162411))) (node (node (lf 1243008891927830546) (lf 819747494782369816) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 9224227824150620029098) (lf 4228317232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040927463) (lf 9003001981259928535060) (lf 16040927463) (lf 16040927463)) (lf 3440993)) (node (node (lf 221199) (lf 7895990182247599030312) (lf 221199) (lf 221199)) (node (lf 729159) (lf 990910678095855704) (lf 729159) (lf 729159)) (node (lf 16712114419) (lf 972868784883105830) (lf 16712114419) (lf 16712114419)) (lf 107214061027352))) (node (node (node (lf 2483134469) (lf 1116999922454822970) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 9150566950839874437184) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832836805) (lf 76969035464716) (lf 14832836805) (lf 14832836805)) (node (lf 8658067521) (lf 945864778902454328) (lf 8658067521) (lf 8658067521))) (node (node (lf 1155205) (lf 756683909751963664) (lf 1155205) (lf 1155205)) (node (lf 16308986035) (lf 945832893937762316) (lf 16308986035) (lf 16308986035)) (node (lf 15101305051) (lf 7453250299084138692628) (lf 15101305051) (lf 15101305051)) (lf 3522871)) (node (node (lf 14429642899) (lf 1116992771199516696) (lf 14429642899) (lf 14429642899)) (node (lf 1548445) (lf 860290894866645042) (lf 1548445) (lf 1548445)) (node (lf 8121032745) (lf 108856349163556) (lf 8121032745) (lf 8121032745)) (lf 3309941)) (node (node (lf 1826959) (lf 7896071247040891846696) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 666607514057605128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577650871) (lf 7969885243834116915238) (lf 16577650871) (lf 16577650871)) (lf 878297595318222876))) (node (node (node (lf 11208302727) (lf 113260637323342) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 1008919574550937678) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 891789696731316236) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 7969876248729490063420) (lf 3293449) (lf 3293449))) (node (node (lf 13892968591) (lf 7084387473004291375120) (lf 13892968591) (lf 13892968591)) (node (lf 65424633258023) (lf 972882532805312532) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321753) (lf 909808493555810324) (lf 6510321753) (lf 6510321753)) (lf 3547567)) (node (node (lf 3959644171) (lf 1117012562409111576) (lf 3959644171) (lf 3959644171)) (node (lf 106115624304800) (lf 891820484734795844) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911055) (lf 891820483057057828) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 12953329809) (lf 1008898683024703528) (lf 12953329809) (lf 12953329809)) (node (lf 120959836651660) (lf 990866690986508296) (lf 120959836651660) (lf 120959836651660)) (node (lf 141303956283609) (lf 7969903260431649685546) (lf 141303956283609) (lf 141303956283609)) (lf 1116999920441557020))) (node (node (node (lf 756683911430455428) (lf 1117015865977405536) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026049810471) (lf 107764958093380) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510288983) (lf 9002902897670079692812) (lf 6510288983) (lf 6510288983)) (node (lf 3490077) (lf 9002956972751445442630) (lf 3490077) (lf 3490077))) (node (node (lf 1204243) (lf 8043744265628499492880) (lf 1204243) (lf 1204243)) (node (lf 35737953443865) (lf 115461539381284) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 7748524305053594992660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227987)) (node (node (lf 51129237020685) (lf 9150404801462079504412) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 1044943972181205062) (lf 1630279) (lf 1630279)) (node (lf 16846332147) (lf 1098993765584617508) (lf 16846332147) (lf 16846332147)) (lf 878301992559493136)) (node (node (lf 1315106069256880132) (lf 9150566940944269787182) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 647185) (lf 882780298319167496) (lf 647185) (lf 647185)) (node (lf 138004951417018) (lf 134148203675696) (lf 138004951417018) (lf 138004951417018)) (lf 878304193596047406)))) (node (node (node (node (lf 1335431) (lf 1008913531129298998) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 7896134307331279798330) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410953375891) (lf 6272559594774731063308) (lf 120410953375891) (lf 120410953375891)) (node (lf 2105535) (lf 7969876243231931924530) (lf 2105535) (lf 2105535))) (node (node (lf 1206973497100812292) (lf 7084252365015470014480) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11215908654132681310224) (lf 1098953083654496264) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8191345281055680184474) (lf 891794094777729044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3359023)) (node (node (lf 10537312403) (lf 1008898681950502936) (lf 10537312403) (lf 10537312403)) (node (lf 1548349) (lf 107764957872176) (lf 1548349) (lf 1548349)) (node (lf 16040911047) (lf 846767993437601828) (lf 16040911047) (lf 16040911047)) (lf 3162467)) (node (node (lf 86441664369572614215221262) (lf 783718702461075496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047012361) (lf 1098997064119607384) (lf 7047012361) (lf 7047012361)) (node (lf 2023543) (lf 882796790993584166) (lf 2023543) (lf 2023543)) (lf 107215269134360))) (node (node (node (lf 4630814725) (lf 963877535526600768) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061833) (lf 105561438683200) (lf 31339370061833) (lf 31339370061833)) (node (lf 14564237461) (lf 909804095509135372) (lf 14564237461) (lf 14564237461)) (node (lf 8657969217) (lf 1098987168514752568) (lf 8657969217) (lf 8657969217))) (node (node (lf 5301739535) (lf 6862972500923845558288) (lf 5301739535) (lf 5301739535)) (node (lf 12685041813) (lf 1044940126306500620) (lf 12685041813) (lf 12685041813)) (node (lf 15101304989) (lf 882786895388868628) (lf 15101304989) (lf 15101304989)) (lf 3391803)) (node (node (lf 31337759301653) (lf 105560632983576) (lf 31337759301653) (lf 31337759301653)) (node (lf 516143) (lf 105015977410616) (lf 516143) (lf 516143)) (node (lf 136355080093864) (lf 134148203610148) (lf 136355080093864) (lf 136355080093864)) (lf 3424633)) (node (node (lf 2214830097) (lf 864783495753891880) (lf 2214830097) (lf 2214830097)) (node (lf 13893197963) (lf 7231790284410349322248) (lf 13893197963) (lf 13893197963)) (node (lf 66528306077785) (lf 846770192460939306) (lf 66528306077785) (lf 66528306077785)) (lf 878304192388087836))) (node (node (node (lf 11208417415) (lf 1008923975214694486) (lf 11208417415) (lf 11208417415)) (node (lf 12550758539) (lf 981902374027870294) (lf 12550758539) (lf 12550758539)) (node (lf 47834326425623) (lf 891789696731381772) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 7969885260326791331908) (lf 3293453) (lf 3293453))) (node (node (lf 26939175854089) (lf 7600923328666862616592) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617327796375) (lf 105014500835364) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564942040) (lf 7305757411287486660628) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342661)) (node (node (lf 12550643867) (lf 136347764326424) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 945863680263340100) (lf 1597507) (lf 1597507)) (node (lf 7584211049) (lf 945864778902454308) (lf 7584211049) (lf 7584211049)) (lf 3539327)) (node (node (lf 1335331) (lf 6863008546213539004462) (lf 1335331) (lf 1335331)) (node (lf 5302214671) (lf 8560036922513145774088) (lf 5302214671) (lf 5302214671)) (node (lf 1153058410315284712) (lf 846774590507466800) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 819747502097350696))) (node (node (node (lf 92368641532038) (lf 13087244400) (lf 92368641532038) (lf 92368641532038)) (node (lf 131403384971431) (lf 860280996443275272) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973401625) (lf 9002920912068589207564) (lf 5973401625) (lf 5973401625)) (node (lf 3490079) (lf 9003056051943247773766) (lf 3490079) (lf 3490079))) (node (node (lf 5570207763) (lf 9150566924451595370512) (lf 5570207763) (lf 5570207763)) (node (lf 11511056563710617518104) (lf 127550328922148) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1990851) (lf 9002902902068126203924) (lf 1990851) (lf 1990851)) (lf 3359063)) (node (node (lf 85837127537679366701088780) (lf 9150449837458353291292) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 972888576092618815) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880243) (lf 1044956066809085988) (lf 16577880243) (lf 16577880243)) (lf 927848735286345744)) (node (node (lf 88859811120685952419553314) (lf 95665834033198) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 925793) (lf 1044909887320424456) (lf 925793) (lf 925793)) (node (lf 14020102025499227619420) (lf 972885277557686320) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 963865988708352046))))) (node (node (node (node (node (lf 286725) (lf 95668451278894) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 864791191529979958) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512453668972421186) (lf 7969876220142187741192) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1056887) (lf 972886377069330480) (lf 1056887) (lf 1056887))) (node (node (lf 2885787659) (lf 819734300642705424) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 882810539452432392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120901657) (lf 8117540246923703418892) (lf 8120901657) (lf 8120901657)) (node (lf 3260709) (lf 8117540281008563880010) (lf 3260709) (lf 3260709))) (node (node (lf 14161207443) (lf 1116971880479064080) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 882810541465698342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258149) (lf 9002920916466635718676) (lf 7047258149) (lf 7047258149)) (lf 3244381)) (node (node (lf 121508719730837) (lf 981870488190664732) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575865442498) (lf 1098989367538212938) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727597867123) (lf 6936741474914936373286) (lf 68727597867123) (lf 68727597867123)) (lf 89619862257680))) (node (node (node (lf 7158066364012550996100) (lf 107214598537270) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 8265069192104676802624) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564352149) (lf 7305577262904345001996) (lf 14564352149) (lf 14564352149)) (node (lf 1958111) (lf 990895278289027128) (lf 1958111) (lf 1958111))) (node (node (lf 9731940491) (lf 6420223621556246741008) (lf 9731940491) (lf 9731940491)) (node (lf 11289920815357227327522) (lf 105012756086796) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725987057755) (lf 1044916484390027284) (lf 68725987057755) (lf 68725987057755)) (lf 3227955)) (node (node (lf 1237015) (lf 1008901980485435416) (lf 1237015) (lf 1237015)) (node (lf 1423205656265465884) (lf 118760074313776) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 9076870068535266164902) (lf 93462246801444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375473)) (node (node (lf 1826977) (lf 819747498674798632) (lf 1826977) (lf 1826977)) (node (lf 860249) (lf 630578717038575624) (lf 860249) (lf 860249)) (node (lf 16712130791) (lf 990883183661088806) (lf 16712130791) (lf 16712130791)) (lf 123158389325848))) (node (node (node (lf 1105927) (lf 105564055928896) (lf 1105927) (lf 1105927)) (node (lf 11342758024) (lf 963883578277150798) (lf 11342758024) (lf 11342758024)) (node (lf 16443285653) (lf 1098955282677268492) (lf 16443285653) (lf 16443285653)) (node (lf 141303889002688) (lf 1098993765584617528) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 9731956871) (lf 783705507516235792) (lf 9731956871) (lf 9731956871)) (node (lf 16376103090) (lf 105013293023252) (lf 16376103090) (lf 16376103090)) (node (lf 778327) (lf 990873288056373268) (lf 778327) (lf 778327)) (lf 3309885)) (node (node (lf 84626873552489231146975240) (lf 113257214492696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581121) (lf 118753631862840) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 111055640920100) (lf 7181262891) (lf 7181262891)) (lf 3219847)) (node (node (lf 6509830169) (lf 927833890537193512) (lf 6509830169) (lf 6509830169)) (node (lf 13624713357) (lf 74770549080072) (lf 13624713357) (lf 13624713357)) (node (lf 113643491687329514818043960) (lf 990885382684344362) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 963877533110681628))) (node (node (node (lf 22541666230281) (lf 1008926174237950042) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400973) (lf 1008926170815397978) (lf 1400973) (lf 1400973)) (node (lf 118211661586583) (lf 1098955282677432332) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326229) (lf 8117540277710028996676) (lf 3326229) (lf 3326229))) (node (node (lf 3288473609) (lf 9150449830861283524624) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 105015977410596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 7305793440084505690132) (lf 843877) (lf 843877)) (lf 3162443)) (node (node (lf 14698373275) (lf 756690506821730332) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 1044942878508122180) (lf 1614019) (lf 1614019)) (node (lf 8255348851) (lf 945866977925742628) (lf 8255348851) (lf 8255348851)) (lf 123158389325859)) (node (node (lf 1368227) (lf 7896071250339426730030) (lf 1368227) (lf 1368227)) (node (lf 1071978770998051014) (lf 74770549178376) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056315) (lf 107756703383600) (lf 2056315) (lf 2056315)) (lf 981877088682983464)))) (node (node (node (node (lf 1106053) (lf 107214061666350) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 9150512902146787754038) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698602707) (lf 8117477194329896861704) (lf 14698602707) (lf 14698602707)) (node (lf 974943) (lf 972892974139195440) (lf 974943) (lf 974943))) (node (node (lf 11476787339) (lf 1008885487810838544) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622097) (lf 945860934235734024) (lf 35737416622097) (lf 35737416622097)) (node (lf 16711950553) (lf 9003056020057410568204) (lf 16711950553) (lf 16711950553)) (node (lf 3211559) (lf 9003056054142271029322) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 1008892084880637976) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 972882534281707562) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449944167) (lf 8117540251321749930004) (lf 7449944167) (lf 7449944167)) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 6862972514117985091624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581701) (lf 1044950569250971730) (lf 581701) (lf 581701)) (node (lf 1675405039932162148) (lf 846767993437683750) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 107212852920344))) (node (node (node (lf 2483101701) (lf 963877535123947578) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 963875880890449984) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443400389) (lf 8117234002149041668108) (lf 16443400389) (lf 16443400389)) (node (lf 8658067577) (lf 1044942872669356088) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537279629) (lf 7600815242275805528080) (lf 10537279629) (lf 10537279629)) (node (lf 12282388627) (lf 891817738975625228) (lf 12282388627) (lf 12282388627)) (node (lf 1567320846489067610) (lf 7969741118750436147220) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3359031)) (node (node (lf 5838675991) (lf 927841584031383576) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 134153237332016) (lf 12685107357) (lf 12685107357)) (node (lf 8121098345) (lf 3758489636) (lf 8121098345) (lf 8121098345)) (lf 3539313)) (node (node (lf 1237135) (lf 837761897184313384) (lf 1237135) (lf 1237135)) (node (lf 12101532535097922191368) (lf 7748263089678137262088) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16577880247) (lf 8117414160427787976742) (lf 16577880247) (lf 16577880247)) (lf 13087244312))) (node (node (node (lf 4765048839) (lf 107215269625920) (lf 4765048839) (lf 4765048839)) (node (lf 15570641032) (lf 981897976786665550) (lf 15570641032) (lf 15570641032)) (node (lf 1098997070428668052) (lf 76969572433932) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3260675) (lf 1044956066809086008) (lf 3260675) (lf 3260675))) (node (node (lf 13892706443) (lf 8264961079325340647440) (lf 13892706443) (lf 13892706443)) (node (lf 16376103060) (lf 909808493555867668) (lf 16376103060) (lf 16376103060)) (node (lf 1827031) (lf 846758097833099284) (lf 1827031) (lf 1827031)) (lf 3440961)) (node (node (lf 1269787) (lf 117655261069336) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 882810542942093372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584210991) (lf 127550328602660) (lf 7584210991) (lf 7584210991)) (lf 3506557)) (node (node (lf 10805813393) (lf 8265123222106065813544) (lf 10805813393) (lf 10805813393)) (node (lf 14832672909) (lf 909801896485879816) (lf 14832672909) (lf 14832672909)) (node (lf 136905775554777) (lf 8560172049193664806954) (lf 136905775554777) (lf 136905775554777)) (lf 1008913529384468508))) (node (node (node (lf 79790579942186610048679940) (lf 119859854671962) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189349415) (lf 1117012562677792858) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061472918) (lf 7748524300655548481548) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3375389) (lf 7748542346939895201862) (lf 3375389) (lf 3375389))) (node (node (lf 87970662170764) (lf 8265069165716397735952) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772715033) (lf 108864469516324) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 8560172037099036901396) (lf 876647) (lf 876647)) (lf 3293515)) (node (node (lf 33537051025429) (lf 783712104586002460) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 972886383981690950) (lf 1613893) (lf 1613893)) (node (lf 8255332403) (lf 972892974139195428) (lf 8255332403) (lf 8255332403)) (lf 756683906732064784)) (node (node (lf 1315106069458231330) (lf 864786794288775214) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8781650092016033906830) (lf 990866690986606600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315739) (lf 118753161838640) (lf 16846315739) (lf 16846315739)) (lf 819750800632234030)))) (node (node (node (node (lf 1597573) (lf 981884785264377910) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 9150593966940080570422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698569875) (lf 9003001974662858768392) (lf 14698569875) (lf 14698569875)) (node (lf 2105591) (lf 1098997064119550000) (lf 2105591) (lf 2105591))) (node (node (lf 1155085) (lf 6198808649475800924176) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 1044940126038065160) (lf 62126769446953) (lf 62126769446953)) (node (lf 104576584825608357357961242) (lf 81367618846740) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195179) (lf 9003056064037875679324) (lf 3195179) (lf 3195179))) (node (node (lf 1243006692703223812) (lf 864783491727163416) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224227824150620029082) (lf 12818251824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577798375) (lf 9003056024455457079316) (lf 16577798375) (lf 16577798375)) (lf 3490145)) (node (node (lf 778267) (lf 8264925063722461151272) (lf 778267) (lf 778267)) (node (lf 860231) (lf 990910671653404760) (lf 860231) (lf 860231)) (node (lf 16712114419) (lf 990883183661023270) (lf 16712114419) (lf 16712114419)) (lf 107214597963800))) (node (node (node (lf 4630618117) (lf 102265521143866) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 1008911877164236864) (lf 31338833158153) (lf 31338833158153)) (node (lf 16443482329) (lf 76969572335628) (lf 16443482329) (lf 16443482329)) (node (lf 8658034801) (lf 972886377069330488) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286285) (lf 9150341744470226436112) (lf 1286285) (lf 1286285)) (node (lf 16308920467) (lf 972882532268441612) (lf 16308920467) (lf 16308920467)) (node (lf 1810651) (lf 7969759133148945661972) (lf 1810651) (lf 1810651)) (lf 3211577)) (node (node (lf 12282159239) (lf 1116994970222805016) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 882810542271004722) (lf 532543) (lf 532543)) (node (lf 108807751488355205487820840) (lf 118753161773092) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342709)) (node (node (lf 8191210140627507527822) (lf 8265006128515753967656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 666607514862911496) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2039929) (lf 7969903258232626429990) (lf 2039929) (lf 2039929)) (lf 819744752848519196))) (node (node (node (lf 13355786375) (lf 113262784806990) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 1117005965339525198) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 65426915254355) (lf 972854491231944716) (lf 65426915254355) (lf 65426915254355)) (node (lf 3178765) (lf 8560172059089269456956) (lf 3178765) (lf 3178765))) (node (node (lf 1187857) (lf 8264979093723850162192) (lf 1187857) (lf 1187857)) (node (lf 65424633258007) (lf 972858889748545556) (lf 65424633258007) (lf 65424633258007)) (node (lf 106390194929471084095537184) (lf 972858889278521364) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3178821)) (node (node (lf 6107127819) (lf 123152819290136) (lf 6107127819) (lf 6107127819)) (node (lf 140750441922748) (lf 909834889686761540) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911023) (lf 972885277557686308) (lf 16040911023) (lf 16040911023)) (lf 3408255)) (node (node (lf 15100813457) (lf 9150593959243499175976) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 1044909887320260616) (lf 1695823) (lf 1695823)) (node (lf 136905641238745) (lf 8560199070791429079082) (lf 136905641238745) (lf 136905641238745)) (lf 89620667662364))) (node (node (node (lf 79174032212100) (lf 123156242071648) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026049777679) (lf 860264503768612872) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526963769431) (lf 7748542315054057996300) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522845) (lf 8117540278809540624454) (lf 3522845) (lf 3522845))) (node (node (lf 1543675923) (lf 8265105194513416765456) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023593) (lf 118760074313764) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 7969885233938512265236) (lf 1990887) (lf 1990887)) (lf 3277139)) (node (node (lf 51131384569877) (lf 837755300114546716) (lf 51131384569877) (lf 51131384569877)) (node (lf 5839118407) (lf 1098987173548294214) (lf 5839118407) (lf 5839118407)) (node (lf 16443662547) (lf 990910671452045348) (lf 16443662547) (lf 16443662547)) (lf 864780748316999696)) (node (node (lf 1368103) (lf 1008901981559586862) (lf 1368103) (lf 1368103)) (node (lf 7584096335) (lf 891787497708126216) (lf 7584096335) (lf 7584096335)) (node (lf 68727732084829) (lf 972880879511109680) (lf 68727732084829) (lf 68727732084829)) (lf 864786796906020910)))) (node (node (node (node (lf 1597575) (lf 100066497790006) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 9150566947541339553850) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 666609713886167052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056439) (lf 882808885621522488) (lf 2056439) (lf 2056439))) (node (node (lf 1206980094371930122) (lf 8043483056850111528976) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11216124826914795094032) (lf 666609717040283660) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956933029675162) (lf 909808493555646484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457327)) (node (node (lf 1220755) (lf 92366493253656) (lf 1220755) (lf 1220755)) (node (lf 35738222026781) (lf 107758515421232) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 882796790993436708) (lf 16040911015) (lf 16040911015)) (lf 3342691)) (node (node (lf 1319067) (lf 7084369471799921393704) (lf 1319067) (lf 1319067)) (node (lf 729157) (lf 1098999263142862940) (lf 729157) (lf 729157)) (node (lf 8121147479) (lf 891803990382542886) (lf 8121147479) (lf 8121147479)) (lf 117658683621400))) (node (node (node (lf 9463472261) (lf 981890282822516800) (lf 9463472261) (lf 9463472261)) (node (lf 57728186064937) (lf 8043744299713359953998) (lf 57728186064937) (lf 57728186064937)) (node (lf 16443449493) (lf 945832893064970252) (lf 16443449493) (lf 16443449493)) (node (lf 8657838145) (lf 972888576092618808) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301723147) (lf 7084333429808762830864) (lf 5301723147) (lf 5301723147)) (node (lf 16443220147) (lf 1044912086343999500) (lf 16443220147) (lf 16443220147)) (node (lf 1810589) (lf 891794094777827348) (lf 1810589) (lf 1810589)) (lf 3440955)) (node (node (lf 31337759285257) (lf 1116998268757737496) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 107764957872184) (lf 1581247) (lf 1581247)) (node (lf 15638249640) (lf 97860293378084) (lf 15638249640) (lf 15638249640)) (lf 3449251)) (node (node (lf 4362346525) (lf 7896134297435675148328) (lf 4362346525) (lf 4362346525)) (node (lf 14698504331) (lf 7453151213295266594824) (lf 14698504331) (lf 14698504331)) (node (lf 66528306077753) (lf 882798990016774186) (lf 66528306077753) (lf 66528306077753)) (lf 864780749122306076))) (node (node (node (lf 13355901063) (lf 1008923977362178134) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 9150566962934502342742) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215151126) (lf 909804095509299212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 8560181070686570725444) (lf 3326221) (lf 3326221))) (node (node (lf 26939175837705) (lf 7896071233846752313360) (lf 26939175837705) (lf 26939175837705)) (node (lf 855784546461073558) (lf 105014769303588) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1013431976714764448) (lf 7453331363877431509012) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162439)) (node (node (lf 12550627475) (lf 6420223628153316507676) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 972885284470063172) (lf 565315) (lf 565315)) (node (lf 7584161841) (lf 972886377069330468) (lf 7584161841) (lf 7584161841)) (lf 107212852977692)) (node (node (lf 303139) (lf 7084369475098456277038) (lf 303139) (lf 303139)) (node (lf 7449731143) (lf 765686706665242632) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284696) (lf 891810587452260400) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 837761900606865448))) (node (node (node (lf 92368641532036) (lf 136352529088632) (lf 92368641532036) (lf 92368641532036)) (node (lf 855780147877691534) (lf 105012487651336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526426882073) (lf 7969939272735994298380) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522847) (lf 7969939306820854759498) (lf 3522847) (lf 3522847))) (node (node (lf 5570256915) (lf 981863891926204432) (lf 5570256915) (lf 5570256915)) (node (lf 11511308765289750265880) (lf 134153237332004) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990819) (lf 7748542319452104507412) (lf 1990819) (lf 1990819)) (lf 3424599)) (node (node (lf 85837127663781805736280084) (lf 8043708243428550230044) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 972888583004946506) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846315699) (lf 1098999263142838308) (lf 16846315699) (lf 16846315699)) (lf 963877532305375248)) (node (node (lf 88859811084653856798556166) (lf 7084387493895012302902) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 794641) (lf 7231970428395444469768) (lf 794641) (lf 794641)) (node (lf 14020102025499227619388) (lf 990899676335603760) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 981880387217866798))))))
set_option maxRecDepth 524288 in
private def p22685 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4e23f8eba8d5f0bcc357474d85e63b9234dc08b0d351d2e1a28f128e8f3c74504474585323bb239fc4cb1ded1ce619b8ef08d47151c351472d898a3b7a38cc0391d891c3e28581f483e7077c0f947038a0e3b6a152c1e5054907b60ef81ec86a70cdc1a94279867a09e212bc1e304ad09560f1825487730d8c1dc42db86760b6a100c1e1040107f60f081fc83ff07840ff41fb83c207ea13dc33d04f50ed61b183b4860f0ce418342ab83ca0aaa153c1e5054d1b5619b8e98869f0cdc1a7434d866e0d321a5c3370695102e1b2840a86fb0d841be440786ca101a204c3650811126626284988cf71b5433d46d38daa1b4a362c6d50d891ad636a86b4833b1c640ce46758e3219d2364c7190e0519b638c866c8d171b24345465f8d92197a356c6c90d591c2e387870a8cbb1c3c32e46f98e1e1be22a4c72d0a911cae396872a8d3f1cb434f46ff8e7e1bfa399c74d0e951af63a686bc8cff1d5433f464f8eaa193a380c7550e011bf63aa86fc8d771d5435d47258e4a1cca384c7250e111ae639286b88e0f1ce438346eb8e721baa350c7390d41196639c86588d6f1d1c35b44f58e8a13d2324c7450c911bce3a286f28c271d6430947238eba184a38fc7570c251c763ad86128cff1d4c30945498e46152227ac71d09e919f638f84f4833b19f40ce467b8cfe067233cc67b0339193e33c819c801b193c00646498c920032184c33906110c2e19c830a892f131424b445f898e117a230c4c708c10ece1b183b2876f0d8c1db440d86ca103226bc4c309ad37e60e68df886b707641ad4efd83ce3c5a779c1e91e353bae2a38efc9d93075477944cd8b023baa1afc35f1d910a061a28280850f0d1414343ef89a20fba24dc4cd09350f061b583c087d313441f443e789a20f9a1f6c4d107d90b861a182e085cb0d0c17242e786860b9a18dc34106350c561a0831486270d04189421783ce085a109c1e7042508660f38218883f0db420f421183ce08421c6c369071911c6267847088df133c237446d899e11b216fc34305bd0b8e1a182e2857707ac15d426183d209821c5c36907150e1e1b4838687130da41c44469899e11a2235c4cf08d50d5e19f835686ab0cfc1aa44e189961382251c4cd0945127e266849e893b133424e44a1899a128226fc4cb09bd137626584dc89c7132c2714ec3899e3b0a769c3431da53cae0a58f298e2a19ae39f866a8507084410b851f05051ac639f86b09e4f199439a4f2581a203340134df9898618fc26b4cc7998e37e40b98c589e4706fc18f8f2182a205fa33bc6d50ced3c7e38a873d8e7e1cf278ecf1d1e3e245c17689149e3f0be4179899e9e3b0bec17882f712593c6628d853c9413282478c415b86da0d9c22740a982b602a40c44f1b86d6140218bc341062d282650482f505d626a2504c9bb05de282278cc93512420ba449f4f1780aa085a78ac5230a3e18aa789c25906290aa60f282a89e230a4c4f646558e1e1952787c04100f53c36172813700f53c2e1b4851907153c260f3851b04250c661a083189e0f073c05780ee850b0d141424f0585023c0e2ab850086b719141ad4f018d2a195a5d4cba917ce03846274ba981ca039c5d44eff8c62180234dc3630a8e1a6c77ec1e30116095a36dc70f0db5199638786649df70bec2c746678d92199a77cc4f70be93a9e2928ea69def19142714ef58c8a07641ac4ef3819203ba778c635069d3bbe079866089cb191427246a381160952079c7450d4503b607981a301d93bb61468297117d139626581d909c903ae06580ea9dd7042c20f42d986760b6215cc02702660ae4171469d8eaa1a72774c1a5036603aa773c7130ce31d343384ee5890a1aba10ac1e704293a9e0f38ea69dc70cfc321835a9dc30cfc1ad4edf82a612621f5c4d101aa0faa38bc6d103231c6438b418f831e067c0c841f38a0e07ca2f2c1df0d0207ca2f0c5e50c2e178276ec6fd0eaa19a276dc23503e13b6606b807683df077c0f74ecd83be3b321b8c35f06e13b5e1c88e2c9dab0e5c71b4ed38b6a04ec1714ed18742392a0fac1df03e93b3e5fc80df1bdd3b3601a81f49d97006400880769d93142401d83709d8f03f408c4ec58a1607d2761c5b5027611b2760c1c1033a135c33c87550e213afe1b2856901fa103275ec1190d0e198e39286628dcf1b9c3a286568b9b17342e9862a9d7704bc2cf8eb9829a3ade2e48eb58cda1c643a046af867604b42d082db0b9201fe35787550e7501f603f800f00f93ace26584e48e4317442ec862a800f001c00287209d631a8c3a2873087d715641f54eaf868a0a0a756c4d10ab20fba390c56b05511bde26883ea8dbf1d14373464b8c961b7a34ac7450d29194632886f68c9b193439046a98ca21aa2755c6eb0e721bd2347c68f0e8e1a9234dc3b50ca61a6a377c7470d1d09fe1a2827e8ca7194c37746978d1e1d1c34b46a78c6e1712346c7450d191a6635387390d313aa609a8139004d04ce09b8133004d0d6619f83589d4f018410b4ea58d761d543a44351866e0d42750c07100e6009a30dc61b0c320da41b583ee83e3077c0f84809901221243bc82930ff120267508809051e1e22751c291053622f2750c29105361dca74fc05900ba06da74ec2910536232274dce9b1d3a00ac0178c189d3b3a6c5da803517493a6e016803300722e9a74cc1cd069d) (q (ReplayFast.packedGroup 6 0x2b663328b6f0876108c56c8b91027e2b3607e811687372c0c5a18b4d1ff22cfc1cd843b16892a565bb834315460d14784821b152a3f940f88b77152a1a2436d8b3915462c0c1af839315992ce634387251672404454a4b39879a16145bb8b3905963f442264b3986862a8c1a281b10a36086400d8b0306821894239842308e240042db858f0ac60aec59c50018c3a06942718490952b2ddc5518343068a3c2410d824514f200e40f886810d121a1c37986650db61c941af8a872012108c21a8a8f152a15a407e8ec70b2212ac2064b7786862a8c1a28f09048a2c0c8068b77200e2a1a5bbcb772002142c1a18aa3068a3c2410d802f03e24004017900d16ee142c34486db06e240465518b03201f0e645a9500d95462c0c21e8b6f20130d0c55183451e1209145818a8b072a2a425b7c39907522dba800caa306860d14784824516062bbc53d900115d210f41cd8af696ef40241e8834315460d1478482450a360864804843d00322c0c80582c315362ddc1cd8b9a96672d341608b32a0170d041a28ffaa01340245518343068a146c10c80191e1209141a08a87167e2c745b582c1166e0b0c5a783491ff60d0419f80b32016039c46a500b86820d141818261161540261d18aa306860d1478482451606401e1c78a8aa00b03f4801c34106863f4415d8579172140061c98a7a9fff03ec07e8ae31fa22bd27fec08701122c2c7f68b56864f17ec1934ffb84c209aa7fcc343068a3c241228a8316060e4c5a14ff79fee141c2828ae89fef2d9c2868afa9feb0d041a18ff382060aea7f8ceb50295023604682609fdf021c04e4fed86820d147f5c09304c12ce62b585691676108c59c4fe98d0207ba7f3c54707693f96017802d15853f8e26480c303392c2644382ed11112c1e31481b307da2af45578ab1154e0f642af88f0960b138c21a8eb296070d0c1a28add8a4a018410c4aa39fc62c1c56e8b03006a0f445514b039fc62c1c1e883c515462c240448b050d12197404e80e516052c165828b029fc72b747f0c03d0a1a0dc436e868b03e93f7e0448fd49fbb118c7edc05707193f660458547076d3f5e36d83709fab1a2432e80a09fa70d0c1a2833f13be0bcc492418b83120f3c0c54fd186820d0c7e7c10b0b020aea582cadd03da08c45824fcd806a3f2e072809c9f9307b4793c65901391a66001800504ae1a641554efb94760bcc50342f18ad603ec17882a90d5603cc33287311df6045a178c2ef05e2045c793858e9f8f021c05046598cb21a127e2c51907193f0e0fa8fc18b1e3efe39286869f7b15ac2c74fbb86860d147dcc0550421117e23f845e9f6f0ce42f6867e9ef7068c0d58f7a9f6b07a40f382808afb15fc2be4fb38bda180a086c2b7021a15dc1654f67804e3c947b34fb1807207b27d7c285040e14027d6c1670be6127a762c6331d893eae32085de818f031406380269f5305442f6830885b7076439f41318b4604c416d4fa783aa3b8a7d2c4ad0301117e097859f08bd3e8635e84c91f413e8e11b8d3a9f43153438f4f9f9f3e3e846a782331be53e86120823b1a5d3e7e5f38bfd046a2f1a35ac6b50e353e760998027055e0b8a7cdc2b3062d3b260598ec89f3310942384f9783aa3e5619883549f130ff47c4498387fa0fc44c14a6585e604b42d082da929b29944ac847b1299299623e848714c9254624189509daf392c76b8e369f2704ec2384f91838e05324a8c48108ea2542084c59f0b89041e0848107036d3e3e021807a9f1b103c2344a578022006403d48f391e60fd42008a5691e7241c1f988f29ebb01a47ae4f8b87e6294a7c4c3f114ad3e1e2ac80d507d93cc60678f309f0b1af43664f8392060fd45294f8187fe0fc4479467381a20834142466f881e11b206cc151067206f4337817b01b2037c33c866b028d19be339866f0cd6193c06e81469ee715647b94f7f80d20532359c5eb0c0519b633686b29ed33da40bf4f7d808201da7bdc0b703113de609d846e9d8b135c76286009eef3c941424f719ee2103c30f849e9eeb0db41b5849c9ee703541424f71881e127423683bf1d513dbe1dd86150c3212847b6c1ab0ded3dae33b81809ed319d43614f6784b63aba7b2c1ab09413d86101828104fe188c7b04f6384060a147b0c1af05c93d7e292806107193bc606a8ef081d7197c36e40b1816203aa79cc0411d82009a095cec509ad04a63108f38801b04ac09482a90d5200327a7c15106463d3a7aec12d02993d6e2d6862a8afb15f43154f598c320a127a9c15d1ea53d5e02b80769eab0c9431a83509ea709647a8cf390c420c627a7c5ed06153d3631a83510c063d2e39986cc9e93105c01340ad80e602b40764f47869e3bdc0a64f4582660b927a1c5f309453d0613480ec9e7f0ddc2d18f3d8262118279dc0c91e73096475746778cee1d4279bc12f02993cd628c83e6893317ac24c4f338162073c78b4f31877a0252797c1670be61282796c0b301dd3c6e31e83509e2f032c0774f1381923aba786c6d30e5d3c160eb84e29def19b43684ef18ab23aba776c55304f53b9628c85409dbf194436c4edb8bd6125a762c7330e250d6e19f835a9d83014402981b69d77067438e472d8bd61cb274ccd330a1234f2504c6330ebb12b426b475b825e1d6215cc34305711d662618ec08507079c141475786863c323aac3451e09) (ReplayFast.packedGroup 6 0x2a520fec00101ea0e6c59b8aab15961adc1cd8a9b01f600e43478b6b03fa2d3c0f680fb0d021a240798665055204642b8817716b610ac5b141fd807203ec1cd86ef03f91a3e285856b03e20aa4079868083fb248c34081f109d6139c154868f03f9248e34680f312491bbe1318a8e8d6f0b4c59f450582021412352c50d007a07d2282c57108190bf67f1871c853f1b4c3a1408d85561ab433e400181ea2ba40008ae4800f3f5c39a400195c60e6c1698aa1000213ac2848aff011a2b7c003829f05fa2b0c2198af502022ac2216c49508190bf607d803b022e3bbc154429f811a2b7c1cd82d306820d0c19f82f9053e27fa003c08d15be001c14fc30304d22b9a003c3410686166c500400195c61414561800107360b4c14f8aff05fa001c57a42fd8ad60e6c1698343067e040415486ab01e61be4398840d0b22163c2e082f915ee048c21c897309562be214fc39b05a610cc21f8af515ee15c408082a90d561be423e840a80032b0c1cd82d30002040457a8433000f2bfc30e81a506861894216842715f2138c57b85df0b82135450b400195862a84000800712462bfa003c39b05a615ac14f400187360b4c000892315fe001c35286ef0d6e2b8411281fb05fa09bc1a48adf04c62b9a491c43f073e2bda282cae3154202cc550839b05a62b6401f8ae1125a1414491492d95b20e6c57082250076011c02b8aef0a2608047eb869292470d0c1a2833f125a248c147888695b30e6c570822503ee0d0c53d8247027e2452492c1fd09e20aa214fc2a91fae1aaa07ac34106860a7c55080f515fe0b042bc82bf05762b9457380130036023456f892515c20e6c1a08345067e09bc1a489e312da0c8c4f7492595ce023456f80af15ca2b0c1cd8345067e1414570826f06922492282c13f00ee29ea07ac29f15d203d45508fd115ea15a40468adf0a0a2ac61e983cb15f22bc40458547092a103475583b68a0b023456f8fd115ea15a40028fff15860af45728ae706e21b64392858f15622b82276c68d03fd03d614f80f50a122ba207ac29f1fa20d041a18ae915fe15e415d82c101ea2bd4561803b0a0a13ac276839b03c20d041a185790576006c15f8ae715f62a84572808d15be2b6433086f3081611541e58af1011619240278fc515dd2b6608b8119028605dc57b843715f10a7e1cd829f0a1a142c5b582bf05822cfc5a78acb043e00e456c8fb10d12199408b8119028605dc5af843716c52a9e10e8b2a952b2abc54a839a8e1f01dc123429f8e1e0a7c1cd803d154d2b6607a9004958f06cc0d280ee8e1f0a7c3878aaf807a2a8a387c39b043a2c5a14fc29f15561c3c5654a9b843a2c72548c04b027e01ba387c70f011a2c2a387c39b163a087401c81f10d021a54548429f853e0e6c3878aab167e087c0f786810d2a2c740468b0b07362a460f0826f0d462a42387c39b007a1c3c39b868b03e22a5610e821f162d1c3e7fa84f705822a6c2db8aaf007a2a543874ab187360d241378fd2955f14ec5d04a9b807a0e6c54d8aa7843e2a8e54a81f095373fd42b182a10b1e2cca54bc5bf0b1d0a7e14f803d0736088c0f98a959fae1a22548c3cb16ad0a7e1cd822303de2aac34086850d1a1a845488a87007e02345858a95163a0e6c288822304de07fc14f80471db12a562af8b1c95231a043468aab07361444111804b03fe0234547cb0b04de2c72046c341068a0232546c089092a0eda540c4f7043129f634581ee87372a541e88a95151e0e6c5518b030c5206cc0d28345067e0f141f680ef14fa2abc5588b07154e157c1ec8a29051e27c253eca95078a2a445468a8f0a0e2a8c53e8fbb043607c434086890dbe19745408a9b1fde021c5518b0301ca2c8454b8b2295372a3c5518b03072e2c32540ca95079a2a441a0834504ca0984040809d014203945948179163129f654a81b3034a03bc1e28a91151a2a3c2838aa316060d041a28a81047603840f886890cba3fbc04e8a7d0102098253eca8f15462c0c586839d14f92a565478aa316062a541d08a8e952f151c1ec83b495232a8c5478a8d007a2c0c5488a95872e2d4a548caa3151e2a3401a8b0307a20e5c5574a8f951e2a341cd803d006a2d9c1e88abc951f2a8c5478fbb04360e6c5818b73151a07b45488abd07a20e3c5b34a9187362a545888087151a00d45488b2a952b2a8c1a28a8f07363eec595821b151a0d04130826701022af401a81ed15231a2432e8fca951f0e6c54b839b15462c0c1cc8b7294ef29dc018802b155529de543803714ed2a361cd8afb15462c0c1cb8aee951701547be4a838cae1b7c1da4a81836618a41f68a8b14fe2a342af80e507b223c253cc293053624921cdcaa316060d0c1a28f09048a0e6c577839914f50e6e5bb8aa306860d14784821b048a2c0c5488a8f0a1a142c0f6868907362b2c53c8ad9158d0e6e5518b7706860d147848a8f0a160e6c28684ed048a2a440ef851b0432006c0238b030d021a2459c8a81150e19241e883c514ee0224546439b86860d14784824507362a0a547c34315460d14784824516ee2a4410d8a8f03e12a4601c8fe514f12a3e54a8b7715460d0c1a28f09048a1a2433286db168629e401c8a8e950303ec07e900315012a3e54d8a7915060dc4543843b085e2a445478acd82862b325a1c3a315462ddc54a868907363f945818b39a01e))) (q (ReplayFast.packedGroup 6 0x11d44e650bb9e2a086285cc1a905c542de25b849aa14f06848534ac385f22b0a752cea51f6542d625481530eb13e961b68fad10dd3b9e2568ee71f493fc67f885c88e7714bc39d50b385e60be450350b180f600fc07750af8f3a0bcc40950ad83ae123c75950ab8a2a14fa051c07f014542a60f38246958704bc2cf8487038a18ec19287391e8e1b3c37f873d158540e60d0846c88bf1bfc22f4679a07219e2853c1af01dd4296310840f0dde126c28e83bb0ab5428e208846ca143067c1ac509f891e42762cd8faaa13710541dd849aa13312fc0c7509783ce07ac1704f69906e0c8c0a88f68a12b145429d50938b36177a848c5550a01418e23f81c320c5423e15a8316a11b165c7d5473b8e76415a845c46d08d204e41c5508986da0da4234508783d60db42c08500a10b0ac41715083807e01ea840c6190c46165c2ee501d8c32188c80e507f9c9608d46a5501d8b2e177a39dc59f0dfa1cec2e4501783d2079c80b45cb8b9640726dccea908dd172e11a821d1b71171e2e586070b8d3ffe7ff823d1f3d41f62f581530c0219de33b817e825704ac7d9507ba0f6124273ec0fd16bd39b621184709cc339f473683971cc141ee20786eea0c701a483150799fe2171283bc2ad1da541d609d82e68c0b06ec31784ad090a04ac3025073825a19ac39e814d0482028a4d1c12d025e268a773cee709ad41c615d82caa0df015c1f4506d871e3562835c2ad059941a625a84dca0cf067c24f50658c4618642ee4a1985f20bac50c5063825e415c76ecedd0299418625683250da9417e18e82cea0a704b41799053014541761018248a0b712242705057890e04bc82b505983520b9a16cc12d05b1415e1bb84618b3e1182513c3f3144d280e1f98a02a0ab168417985c8a0a73ad40a65051890618fc7a3504f881e1242826c14d1d6a1712825c13b05c9412624685e2a08f00f40f844ed89da1a02822c01b00ed2a562898a948d5f121c3575043837e410619287389fd31a347f4503f806a19647f7503d806a027c32cc65903e140ee0a98f6b0d6540e635882d8a01b4094030900c82bf057c7505037861a0b2a81ac23f20670894691503185f624f2817c91f13720bac4d3502d847a08945e1494f929e0ddc4a34f47838a3d1a815c26f192540a60298470a04f409c1d4839f1795409e5e983a31aad40960308214a04728a41f88a369d6f168475b8f5c853f0d3c14f85c8a0430394620501f8b4204b475d501d9af208a469046978d2e07fa372c6fd0dc9406e0168bca8e2f0ddc23040e9835e03a236acdf90e2e1b5280cc1d51dc1028e2d085c8813f028c001809e9e17015c7855017819209fa80ac9b92027276417c891ea02309f42ad500f839e0622806c5591f45028608c800b0141402607d8b729ecf3ed47b34faf9e063eba15cc4fd05712a5e2818a96952308ac54841f5806a07d27d2c1c11f493d760e18f5ca00f145428047a183821e82802c03503e1400e01c81f09fc700dc1b84f93867a3f8a7a9c32f1ea51d3631c874c9eab04dc7c94eef8b6a3bba34cc03d0d3120de1918fa88e7f06fc7aa46a383aa1cfa0f1c1e30d451c660ef87188dab18fc36a47d7833e06ac07747bba0061eec41b831f0fad1eee19083250f75400e414884d06461efa800c397074235527ffcf9f046208fc5eb4ff9877a033c1f44f798b6a3de27fac5150a2e18aa7f2c68103d90b662d082d883a7074c26f4fd7808601da7e9c4f90a753f2e02f83889f7f3efc1d183991cb93efe605838f180d23c64788fbf07ea10045284fbf91e223bc1f9890091e30ffc1fe83f111e13e8e28e838a9f2708241724f2b847a090c7d14c0d9e563e4c606839718113e4e7c98f2b87463caa7c9cc0d180939f61c783a11cf93d2e28881fe9e570eac1cc8e5e981b0e841c78c0c954f0e6c1118aa69e3f0e6c110821d14fd3c260e2814a9ddf3e4c09d842508dd1e8625484d68f3f1e7c3d0850088ef06fc0e481c51101042623b81089dbf12d41dd84a19ede138c0cf81a30942188437b41d983b219142704ed983ae03ba766c0cb1d7b075479640b1839e02c25d0c59b0bc12e460e0817e96ef02f405f86570139256617682eb12b1042631c810896e715ac154442d81fa10b25b7c6f308152dae2bb841e96c7015403b4b5f80723af40f84b5b8dfa1cea547c495151e2a325a6c5bf16452d0e4ea83f113852ce67df81f0966701547c74a6d94da262a594c17901412c8e2b4858e94db29b42548a728e0700d438142a781e60a9a586c0571e1d2c1e2838ecc88f31254282445d8c72135c78f85c888b704bc0e384790c663cac26b43e3809619221f0c0930781030622e845b07c60f8475d40bf817e03043244af99e9617fa57ac2e305ca0ac4578c20b0a012bbe52083f314c52b9e1f88a4295bf015403d44cd86da133256cc057071118163198604958711841ce85c8956317cc0b383188adf15bc2f682aa9543079c1244a9b8c823c1254ac04f03fd2a3e279840c9403046432dc6630cb524b608c840d0de61982492c09b07660fe425846ab8a0a1be435541f582e63af40fa492381120272377c5b51f251a6601a802f1755095e34c84eb03de1a0434a80f304ad1a6615386990d521a1c0f646db9dbe0dc2152c21d03e1095e15382a509e6002c12b468f8d121b6c01e850d06e107f60fe80010a1a) (q (ReplayFast.packedGroup 6 0x53477b834aa1ff015410a50fb8352127a877c1750232002c04d42138a3e084a18cc259063128ce5198efea15f42bc144829713ed429685289b6a1bb247c48b82911225267e4cf898d0522269a808c51f20213f9e5fc8f0d8756392a519cf0d1465348e5a183f307fa27025eec08b1fcd2f6611b8bd89787348c5ee8bd7178608b45e34bdda1ba08e410f8bdca1bb43745fe4d23a1de090c11582371a4543be8778d1b045e353a877c23b044236a210ac51f042943761118bda9d333a64285850d1c0543465f88239178942fe2b48590a1670ea41cf8beaa15f28dc14689e8a14b27541488996a1331bbc24850719c023f8469d5057a0ae0e841d58beaa0af2fc41d18e00939b273423d84811391275e4eb8481090624824ebc91d090e275a811d02318060e845ff502387560e8c72b4f8b97da0e8c6fe4e09994604fc6a54bbd810e3f2257ac039177925e657a8e01071e3822487c90f12f13e26859893c9cdb39b42484b0987420e5c71548e1961223824bcc9f912f12c2617c890a92670bb417c893292b307340e287a49047256441182f912611d76584875c9ebb054c2548b90944f408c1fe8a2690d7141c81f47d18fa212a44354f1b9c2a0e846fe4eff8c7a0d4a667c46f12992c2686e82f9215d2bd61cb83a11bf52bc650a82eb12ad28ce31e8560945305046674a178c7a15847868f1a940f425c57a49efa12e04ec825908515e1243e4fc81c5037e243a4f6c413092119de2f681510ced25d604b826a8cef19dc30148e192ea0bac48848dd81663b62411c959142d20267c48f8b14e11d7641187ac8e7741c41674627913623a2047c6290c4e0984869808f036d1c7e881829b13dd1bfe2438f5c8d7b07a41354271809e080206cc0d916120cd413845ff8246063a138c1232131036630c9101217e29e42ff8a07038642fc74e90fb0802440c31780d912a243fc4f58a1b04e21afc36186ff03221b1447c86bd094a12ac51990a51dbe237c82b8a288d7b070c0a886750d791b1631784850eb9036687d81c31012188c17c828f12de279419287390d961aec41b91090542043c06c46bd81ca060206cced305c6237c09384c701b117fe85f8a79140e43ac85f91051d3a43c487d889b0bfe239445188c711b20be439c8f8504e117fe85f90fb1136441474e90f10a9643bc19c85ed21a227b439d82f9117e09c435d86bd0d8a1d2438f88dd09921c8c2dc85fe8e3f434438f84ab11c11c7e2f683391dfe16e438f84c511c33b7c47050d1a1e6227239dd0bf21f643bc44d91051d3a43c4311815113da441c45f90d104e21b0c33a817f094a12ac47090a51dbe121c46f873b11b909c60a885ed0672152c31188371e9e0a841388ed305c6237c093910b898e167c75d50d18c4642fc74e90fb220e43c4882889b21de27b4404810f22121aec3a48fb30956238476f90d0a213188c84b883705420b84165820b0b321402883d0ef0bda226c88290f10e721b3c36586cd0cd61aec3998837054217fc76982e30b0a237c09382cb08fe043c0a549ed91f227b409550ef9d46235244dc89b113a0c8c46a4ea59d4a3d3a503d09521dd233650388cc91370c84192889aa20b07140dd889ca20727bc14789fc86330cb418c50eba1d623a2584cb090c324402584d0bf212a188c58490ef849e092402a90ba940f281c14d90ee96c7092401f8b62a1e70a4444c4a07a1e6281a880c33106ad41c61969070a1ff25ec87ec29312d943ee3108623065a42e615690b9062d27be51e829313dd43e62d082ed053d43de19a82c6a1eb043c1674b0990122c22876c03f00ed2c2684b80ab016a24aa466c8cd21da2342469c8d316120be417988cc91a7239c44982eb11a543ce14989dea1e318ec31b88e4a1df0a3c4f050ed852222ea875c8cb052224224f3ce9d090e29e246fc9e711be230247cd0eb11f1279e4f38293051e28ba875d0eb053643c24f3c9e7053627ca47cd0ed1201237e46f829111f143ae51b828f13ed3c4624089009d3b43ac74e8a3b051e27ea74ece9d1e2143ae875890694f343bc53c888905222212878c29313d143be49e8891051e24a24f6d0ef05360a4c4f4848513d943be875848521db231414888e2a1d73a7447350e997a60e646af50e783420b923a6c55f0e9943967af824aa1c73d7c12350e1866a09aa86fc335023a0622485c90d05da242a86ed0af05da1e5a86dcca3006a30b2411c84b05d6208a86cce2d071e38da86bc3fd07e6251285fd0c1212a01c455090d1049242ec85f8623214e435a095c4ad025542fe0398623014a42fc49550d7a10a42fc848415f82c6057a78bc1d71e2d435631e834ea1a7024413050d1a12a156c28f8248a19f00f401c8ceaa19b18ec1a750bf86d20dac85f90cb81960fa214fc63b053d3bee49982ed1279286650c8efa9b6b01340258db4a193104c2364c0ba1920eac1cb8c0aa193304c1cc8e7893f307340e081c7121924ae7aa8f9c924f24ac4fc8487124d24ae24184811255431e7bc894ca18b14741c340e9834203a2495c92b12b5254651e897b0646286a495c93f052224aa493c95712760a44493494d92a22532861cf55057136e68448db892f324ec0dd8978a18302cc07644198c42188c27e85830832009a85fc4f90ab542ee31486210c4e186485d49f994e228e414889f8a17b016c1c549cd93ae) (ReplayFast.packedGroup 6 0x1194310909113de160c50882a100ff415403f82d8870b1b6405888f708e600fc15484c90986261442888530916103c4a28a5314ea162425b849d093606a40b281610c3e23bc23883850a32009c5c78afd005217924c2c6d911ee261437b83e70356118c25b849c930b1b6447b8621081e42da47bc4c7098602c436c84c91482105437b80cb094323dc2008a62882b131c261885d099229042628a5b10be18848488415216d02c624784bb091202c436c84a10db23cbc16d848908e600fc30784c90326131c5228a1d1446250417c829f0642291a251c3e70dee118c1bf81ab094623be2f785008e07142c2fd90be8db3132426386d9130a0eec01f83c911de290c52284c314820b6c511847312820be438183a3078a2d92521c4c7098613245208a9b11d723ac2008a4291df131c26184c9130a0eec36c8a41079200fc154848f098e13242618a4105b6288c239860f032629144a08a4705f217ec14f46d989121b644c283bb0992130c2458a528db32614477803f081e1b645c748ef930a12241e4803f09860eec264836b10a210842398609081e251453a89c113de282c1798eb70e062a7c4778063021e11441e380ec953f183c0c981990c123fc24c2c3c9016212241e4803f130a02c436c8b8f08c6108c5ba838f16d11b6601f82a915b619441e283cb0db22da455f85091fc5261626484c5098629244c28a9e94eb01b453a4a9f94ce425429d84010a3223ec530c0cb07d926161e4848b016313142638a5d098e13142618a5b05b628b42648a3f08e600fc3078193153e297c200894b11ea0be414f870314c2018c19280b113092a7e26284c3098e296c54d840111e929d617d87028e0f425429d851907d91c0e30781930332182475c41078992131426181068a3b0e8c54c44218a2e0ee62d68500820f1224524403f87720aa4383810707960e841cb83ab16aa2a2401f8057163e2d742318fdd15b21474204c6f7019601da083c3b9020e0f5438382a907422ab45ac84090dda194456d842116b9041e1d082a907721c1c556839716aa041c1f2c3ab1511041e53a810716ba2b6c37d868b0e062baa083c057098a130426384c308c63f7456c84f707760f9452d841f020e004c551470980823d5a383c3b9074e0e845b043b98552131426183a707a20f341e283b915722e5c5c084090dda194438484b115b605d45c5843115ad0ee615484c5098610f421183b90dea2b6c55a8b8d16f62b4c20481750dda1c2425843b9898a130c375870715822aec5598a9f09620ee40bb8aa504ca2aa2560c7070dd61314261840917062b0456847358c82137237cc6f90e690ee626484c50116151c1dc4b1f8ad22b6c3798731152e2d02381c703163d102626484c508112c0607d82d316e52b6e26284c70ad2101a2f2c5e50ad2131426386f3080d2a8e0eb8076953b08e4801440981120eca154c2a915b62a8c5b6803b07460e841cf838f153a2e8c5ce8b790a323f6c2318b930812194436c83710a1a2c02551c2a915462b6a560c1750961102626284c701fa1022551c4c9098a130c1e88ac1079a0f145cf8b8702ea022425883b30dbe1c12154c2a916da2a8c5c3914b0cae0f44560808916623f34580514b8992131436f83b301120f445605149820a009a586c3ed147d2a8e15483c516d90aa655182a915392a8e580803d0a1a0e3c5bc8b0d04362a8a154c3a307522db421e8b9c854f15c415442a58a1a0a9212bc21f05a607b412b868109e60a9a33cc0f901ee03ec33c5147868616ac3154eb7890e3ada8a2c48720a93bde0308ef6a28718641f64e9f9d3e086277bc5250715172e2e58ef6a28316c42374fc38a163f0a89fc5750ae618aa84dc5ef21353bb60618eec96930c947ae4b4596922d140db51378b4e169428044678d9e19ac233447f8b3e11fc2e44f7f85363bfa230c12f08fe1182233c1c31efd017e233805f071944562d4846e933344dc4cc88b5051e26e26ccd1151b3208e41168d18a27b3fd429d513ba24e150a89cc51b048d44de89b829b0522229a89bc991052622b2862cf5f050a156486251359f6a009c7928055050944ce4dd88b7053627626d4c21d046236a2898c1e7050d44be00a801d00f10d460e48350a25b3a3c74b84951d2944ae27e84ff021a009a894d0df07cd449e123851b0a7544962a7867ea17b13dc85e4b6b88a62dac2255123859e0b142bc82baa24301e4028805707d944566f991151a5d437e1c6805b0ded403e0d181ab015e403c86f8121018d1abe29a86aea23f043c791411b8c823aca08ac11b000a045288ec5190a7d257e4af89670522258a4b0c32112c132ee0ba817919753e6e69d83971a69024e0498feb1f36009a498c2f505d224c288dc963137a0c8c4d5498b8642262a87fc27d21fd42be5338a7309562622852d0af21492c265848e2f071e38ea88cc99b052226ea548c02d152144160e19104a14716b485150858b5e421216cc2f305b1412e2da904aa04b149481240c1899203025bbc08316ed02360f2808c9ee33dd47b8400d825a0032814c057205136666cc821f1a75403628f900ca22f1d5c172803f214d44561118d8ca22736c410f8d56a22318e426b510f8026006c03d510d871e381a884c015003a01ea883c0571f1d440e28a855a9def34dc70a82231b290e461c88d349cb30e3c1d08e588697)))) (q (q (ReplayFast.packedGroup 6 0x4e42728a25007e161430681930c12137c0e984dd03ae250c4bf864111da29345258a4f05360be41928af906a509ee24f861509b904e613d84c7098613240588a41007e161430781930332182477b813900b611cc245894514a60aa41f28063209a0bcc8258a0a8553146429d4139898602c4264885310a2131c52084c5149200fc21d844106e604e47b885b1035219ba13dc4c9098602c44298851098e29042628a4904f60f0c7c6427b88e6130c05884c9098e290401f85850c1e064c0cc8609128a09ec529843b1dde106c2048a0a84f7130c05884c9098e122c520405b81620ee402d8f0b055103a67b58600816303a405884b71edd066e1228542832f07541aa40b1832e13142618a67080202c476688fa816302c42db864701d1065e26284c7032e297420088f5019623720cbc0e9016216dc30b803f0912065c154805b06fe14ea0cbc489085e11041e7846c816303a40588645032e1302058c0e90b9a10ac26284c310d2219c533840111f6032c0588500832f1734308860d098a065c0cd864114de28d4535895505d60bd450989d31da6412c83b82a103ee080c50f89f506420c2414886c10d3e09ea260c0e90982173626284c70986296c3208a5e89831b64074861d0c32185401f84c50982130c53485d50b9a2d2c1d38b468db303a4262864114d6122420088fd0bcb12ec251c1d709bd10ae2cc803e81d300fc2cc80e9096e128a074c4a30db2179401f84c5098621a4433842b086e03a41bf8500894700fc36c885d06fe179426184c50946219c2cc88690a01217601f85990bca1b6425184c50986219c434803f21220fb40d785010b623e648a044a38db20eec20784a28db31b642f284c3098e217442f84c514b623ac84d850091d7131426184c714b60eec26284c3098e296c01f84a30b121094217851900b51b662f284c70986131425b8a5a8bcb12ec26e848909ba11cc16d8f05007e161430784c50326066430484c71dbe23d4516894b091e01a452f82f9209914760b385f3062d128628c8fda88370e8c1cc8b5487cb0f9428e8b68882b2bc451b43e587420f92204c2f3209902c62aa837f07d9016e02d8b61074e2da202dc3a1073e2e62022c0b307a900fe0588045007e41a40588045007e016c30b84b30cde0f3e0d084de80b702c401f80450992131c02d84b309be075c475405b807e3b7c022403f808a02c426484c70986016c520885110a600fc1e1c5b1027304e4280403f8162130c264805b007e131c5208f8d008904e620d83ce807f130c264805b10a2131c52080b1007e04e41e183cf8b5a422a01fc045016200fc2d88519173223bc1d48a99008612dc33781a91ee10f0e26184c900b6214c42885008273103c022405b82720114207805a85530aa45b0838f16e10aa61ca839f16a9016e02280b107760f0c02d88ef0a323f6c1dc405b808a0eec1e180b1007e0aa45cc851900b50f0e26384c309410aa602283bb02720ea415484290b110aa602283bb098e130c42e8139007e0f0c02dc38d00b60aa21e1c36d0aaa14641c186f71532033c0218f48827301141dd813887730ee45b083a315250ee61d4839f15110aa620a86f68273011425b84a281d311ac23481af0c460fb2022c0b107721b6426284c3098e296c7618a110992292401f804514d204e4226844f01d2010c1e185e50702102426284c314d242544a98487173103a605883b90db21314261803f098e296c7618a11008a29a409c80b10772113c22683c301d104e626284c3021e254c179898481d31b6426284c3008a29a41dc80b1098e296c7618a110992292401f8609089a0f3c074846d0c461bdc06588fb12a60bcc75b40e9808a130c36c84c5099229240d780e90dee425447b404581620ee426284c3098e1b6452d85a908da219c2648a4910d20aa409c8a31008a0f0c2264045808a0ef47544a31898a130c26386d914b6132452483b9016216a423681af0dee287630c85de8273130c36c84c5073e0ea41dc80b1098e296c2d4895308da04e47618a11089e2a2402080771f4e28c41758b4085531b6426284c3077202c42638a5b0b5211b42db88670992292443482a9171615a456d86f50de61bac3988a1d16c214242c74a1d899213141b98ea901020ef41d98b80939f046c2d49038930b121c54f43b987721b6605884c9098a131c36c84bb09ba137c30c86410342075c47b853b0a32450458648f7816200fc5cc88ef07520e541b98a991eae2dd2477c0b1007e2e641cf8b6890ef16a47d546d98162068c25d84de8773132426284c31492131c52d83b906fe219c1b684110a010ee626184c510ce132452484c714b60db41dc83ed082242421dcc4c3098a219c2638a5b016206bc8a083b908dd17961f383e90c4606bc23844a1a19612822c4c3e707d218847b244a3893612743108f6c88cb1464238438582ce3d0a058c0b10992130c1c28a5511ee122c36c80b108ca0e14261858907ce0da443b84a28b131194058904f0db2188485b446581621b64239803f0992131426084c70986296c52483eb0916254c5348a750b12273c37b86190c4218a406c913d16590e1605886d908e600fc26484c5098623dc1c28a490916254c5348a75139e16241f4846308c9162626184c50992292406588fb0802299a232c4c3098a219c2648a4910d211cc30483e90dee) (q (ReplayFast.packedGroup 6 0x26e417c906114450dd602b807b0082420c08d902500c60dd42e585cd15b2412c3a390dd0b46121c4cf863b13660fcc4dc463b825a16840e2863b1289173678b90a486eb0d6c1ba8ecd13820fcc4ea4375a04a046c1ad8375051a3b3456c895714e229cc31785cd209628521bac375204a244c1ad8229132d244e02b807b0082420c08d902500c6172c4cb899b1226264478b863b090e0be40e28ad9209626342d0812d128b41347a3858520bd172e1ba90250451168e88c89d886eb046c7724229928a40d44a4411b80ae172c0658229223a046a114c1d52161046e2e58f3300ae420c78b890f214a01ec021811b08e64094114848b21ba409402b806306ea0e344b68521222e267c2d183fd205d08a6114894512920e8481945cb82362b642468fa71459046e7d3911d00ae28c40e7902506d2046c03d8043221242941fe9137146a172c1cf8228946b43744af8a231372120c8309117205d28c6059811b01de032c516d0a507e2289c1fe89f105122d0a08dc1d7023528963f587db05221f82511c99d13b60a444de4a2191660a4c4cb4a1f890a04b41798f9094271f843b6828f0fb5284648982931105245e48b8299052e222214ac909052a28f235bc2590d6d27d619a818e93bf039461649d393a6247a4c5c3c908a525de31984ad1d4925464a8898b12ee0c94510498b863e262a4eec8a3051e25ba2d1c5a3025e3b7479e49d391220a5449e49179106245c14d891e92b704d44ad40939fd60cb404949958b5243224c2c1a31d5d25fe6bc85bf1af525c6899897105320a5c4734971920e0a5451d496d9396265414889b492d7266c14988b692b716a4236495581ca3fba114c9551a3e08a46ac4955846a08746d947458e8a2554145828911c92556463829513d5254e6d2826f1b89252e2b582aa92830da40f3852512823a9a4a4c9451a3608a46a74945846a36a22decd4f0b7a35424a0d0850a0124e6072803501123f22496c23f046235e247ec0c9050923de2da907491eb13dc29d48eb808223a602a824500f51a56255903a84af095c45c829b1379095e14b829911d105de1cd81b1036606940d6825716763f445c48695172a23ac5a8817715aa0b0457b8b451736087c381850b0cc729f439b417795ee095c59d8fd117121a545ca88eb16a205dc07e839b036206cc0d281ad007204643318687168a087c7d848eb84ae2cec7e88695057e0af4226425784ae2bda34ac8eb079a026212bc2570d2a00d455b469591d60f4404c4257834a1a545a888f5161e0c0c1cd81b1036606b412b48f591ea00d41338ab691eb0d141a08feb16fe1a545a888eb01320e6c1338ab7164e08740f686890cba23d41e68b9491eb0224594469595ee0e6c0d281ad036206cc34a8b45043e0b4c1618b9b0a1623ac04c81ef0d0203cc5b9810108622e2234acaf715aa00e44758099073609945878b27043a09bc0f686810d2a078c1e28b7e84af095c5a248ef8d2a1a0435248eb9fc22bda267c4cf1eb521762be82ba8db30fcc4a446c18192237235bc32d04d505860b0841709391abe122909505091a8650c895a83eb03f40fa84eb12591a7e02091488d2f0cec096867a8d0b0e6c53d822715c1196e0d483168c8b190c88046118c860d5a307c5f1211d0cce0ea832906a907460e8833306a9183610f822117cd18265ec8d8c8b9b07e435742a782020a9a20dc289083514f672b83971ca513be29c850089db0f041ea44e789f614ea263c93907e624f2260c2f720610ee64ad82f514750a7627d853c81eb07a489840df8b560b8a054c48f0bc102661a08345163a026426082610042099c55583b9063a0d0c8918b1d07362ba410e803503da1a2432e8341068a13047f58b570112027458e8341068a1304130801901ae037c7be8a8681332c741cd8ae9043a0ee40fb8341068a0cfc07a8b0b1fd6099c5ab82611556022400c803501522cfc1a489e3132207b404c824701ae3df2054c31d068206941a2833f159602a40b9896d12d60c844b840998d0a1a84344865d053a0c7c04c40f587360c741a08343068a0944135809701ea2cdc18186b713b90ee658e839b169e099458584c1098e2a1c025822704d22aac53b83b915d1131e58e8b4f09ce09942608b0b073609a45558ae9098e00d410e8b5703c61a547f244e7873607dc1248b4f09ce09a455544e7812e2c741cd8b67045206cc0d28345067e03bc4cc44c79fda2ba401a8ffd07362c74273804f16a6131c59f44e796160e6c260821d04a9131e7f684c106860d1426384e709da039445d82eb110913b61e58aaa89cf0e6c1a18345067e277c45f82d301ca03d459b44c78366069426383cb01dd131e0d98f0b0c521bda260c39b04de2c2a215c1c50392223a20dc2e903f23632204ccbb183e05dc62841178cb6045a1f2c24516650f3e2858b39217d0f0e2b4840c8773021c12ac3b909d2139c34b8254877307c40cc868109de1a5412a419989da07c2083d02501aa3bda058c4ad03823b1202dc5950a0100fe26384c5099202c402d803f020e28fa09cd00f1e0d00fe09c84b505b600fa0c9c2bf1da500fe02d8473027202c401f85850c1e13240c981990c12131c244843b091e2914511894105f24134031841b07ca09ee28c838680b704e401f805b077212d426f819f085e09ea1dcc03f00b6110426480b1098a) (ReplayFast.packedGroup 6 0x18842f3861f0c66130c1b4836b06da053c0d481ab08e20fbc3cf84ad0f1e1f543da87c70f86071c19e812f0b3e0bf23cfc3690c3e0db40d48471033e18542f3858503b202c4355854b1bf20c9438a878f0faa1f1c39e82f902111aae18e835885fb154c17e460586d60db405885e70bd6126c43687cb0c0a1e8a2b7c0c1097e043c27c40c188f2030427ec12309f302dc4fa448190b61bbc40c447983b2040621b801681831614269836d08f210fc060831d057e120451a8d09199a040405885eb0d5615ba058c1d901623b140e3878e890318cc0ec836906d60db47ba849b0352187c2f3847105c602c43e387b90f1e1f54097859f05e6071c83c40c18c66134c1b4836b06da120466f8cdd1592338467284ad14621e3c7ba849b038e053c0d481ab0c3e179c310847107de1f1c06087c2890312042698a3506ce33b47f08ca489030dac1b683851eea126c0cf861509f20c8424044f98f7a0c94240c3590a9511e600b81d986d20db4239882b03b2422423586170342138424041d9905611cc521882b08e620f4422885f03b2152c27c84fd0f3e0d9c1b5836d0f8e11242258a4510c60b0c16082f910ca0c9470f8e211c36389c6a084791c4521164158473148a11f423d87ac907b13f427c8475107920ae415847510562124422482b89762124415885e933f17b42f5883092830e9c72f48eb866e0cf43be8804909f15342a7884b90a6244c4024849897612062398a2d0902120c2438874890311cc51687a709021eb2422c4fd09f220f2420c4bf0fb120f6241879e905711f43d34813844208745f247c1837e054c0bf46db8bd618d4300467d9f0a20da23cc03d0a1a1b6c23c45718ae208c41128d208ae334dc10f8d9487631434823408b8b560b8200fc15d0625005e04587f9003e005c1b4807b04360ec441d8d5e87630e3c04542ab871e0e8473c408b86ce0ec4735867d1aae0aac222836703be1fe400f8017219e33ac04586811f62086c03d408b86da0d9c73281010ae20dac73183691cba0d74379840b06f61924045808910810ec61b683671cca19f46ab836b1cc60da472e87f906ba142c1d88ceb1c5a1f040f78239222623ac73447c186da0d9c73285710ff21a0434380f30e4a0a9c54b82d31cd223ac6d8467d86ce355c70e87c11cd60db41b38e650ad2142c716867d0b1e1cdc345882b03dd19f61b385b70b7e3f4c73443b18ad2142c0ef80390e3203f4340868b0de6102c206837906f619f41d886488f830afc1b38e551c5a1fe400f80170f8201da100c2d104010aae1b3836905561ab66ab838f1abd0aae40987f9003e0d9c00b836b06da01ec10d883d1cc6399424a84490556112a282c6df15190aae16082c31c3a3954282857102021bec356868b055607b418180351083372c1338c6a8f8337f40cb87c0907b1fe400b801f00f6086c41dc50d155d20ae1188dfc90270d9c1b48e67071e39da3fcc36706d23efa3e0c3490a95196e15682e105be187c32d479d86d60db430a849b10dd09c628982708ef3209c37788648eb708a46cc47239f2e152e42788490a962114391836906d60fdc52e472388061de22a5c54b0f820d9c1b584bd0cf702dc1ea454b92821df43fc833d06ce0dac3ad884b144618bc2a5899f108a1e7419188130cfe1d2433d81bd0ef202cc1ea84a50c0519ee3ce875b109618bc4a0854b0efa1fe419e8a23133e2114409872302a219ea409c4c50992210476f883a8f3b294c4a0836d06d620ac1c2884102a61d6c425862f14461df43fc833d0a961314391867b94be19ec3ce8a6310791e761b4836d0dde204c096879c92830dac1b685ed1281267e2a5875b109618bc511877d0ff20cf41b5836d09860704256899f09ae1c440c8871d1f6e25022a5c77d0ff20da41b5854b0aa60f9c41d475b94be296c42286330eb621044cf8a47107a1df43fc833d216a298e097879c94bf1df43fc836906d602ec061877914bb432c41d475b948e20f452d8845095a18cc3be87f9067a0d9c1b4836b06da0e1425b882b09363dd40a8862103560fbc41d80c30b3611243ce84730eb5296e24784bb1489294e0dd879c8efb1df47648849122620ec36083f71089293e059826a946b28c451a87d8949b07443dc4a4b88061eaa4a2c36906da04b4097881d0eff1bbc42f47758e3a16842cf87750dde1dfa3bec9450ef929267e9801f06ce005c1b4807718191df63c4891307e61df2523c48b1459290e1b3836d0246112a51aca3510f125165218944948b0d9c1b6859b0891290e1ad8913148528fe1988a3f10dd290e521887307f6214a521c3f90806215a520c7b90dde1f1a51fc36b06da3dd424d819f0c2a0d624bbc32312ed28d6254886e946328c425584ad10d128c63e784a70f9528b62d4908894470da41b685a10b3e204c377883c94430ab4163499f89061e724cdc4bb07a925b605b836706d612fc1ea494986463eca4a2c7791092244c1fd883a922715644894941905617ac1c2884092270da41b580d507dd1ad606a8eac8c77071c36286b505b1173681b82ce820f041c757411b823601f406490c500ae0dd4753813b1281172e2ea86468b470a6c4db43759ee63e8c142411b823601f2199ca2113a9046e08d805714ae420c19983311ff5046e1ba811b09a628b208dc3750236172c2d190dd09a6275c799895f07fa))) (q (ReplayFast.packedGroup 6 0x217a022c36706d6011205ec4ab0e5a248c0c0404980920194427887281630be482140658c5e06ec4a288eb06d20dac1b6806510d212dc7ba849b029e06a430f85e708e2442c42f40658c5e06ec4a288eb06d20db426285eb02a6067480f871d103a167c3bf4049817a02ec425402d86ce0dac4cd80b3149100360248101005a030403281090efa152c0ec84ad0c66070426b87110d7605ac261835d029221b43b28801067a0554087811302ae267c4188323106e3d3c0a880b10ad6094c00683310c9e065c05d878082af0ca40ab88190c760a841644157865241aa0aac1d9095a18cc0e084d70e2619c438a866b06d20db40aa883102ae052c22d812d0901055e19482f3144220620aac3231e4105260ec84ad0c66070426b87130ce20d9c1b5836d096e11447ba849b021e053c0cf86150d5605fa084c1d9095a18cc0e084d70e2619c41b3836b06da418417c886d070a12dc41a911f08a10196032831d095a18cc0ec81c109ae1c4c39986b280cb43d40ec84ad0c66070426b87130ce22d247ae854b063a01940cb878b080621ea032c1d9095a18cc0e084d70e2619c47ae831d1692152c3be85eb0e2a19ac0328109029204b4179814a8293100c41041098c6612b40a981d90382135c389867116921df47ae85eb0a960c74032817d0e2a19ac1b4836d0dde042409780e102910426201886080cb01940cb878880cb076431984d70322130c1b4836d032e1dcc19e854f0ee901260ec8101005a12b431981c109ae1c4c33880c100ca1e8c2f5815314961da40248b491eba152c18e81968093012419287228093076431981c100923b9a032c36706d60db41c284b70f3211441918151021e05fa024c1d9095a18cc0e084d70e261ccc0b98602805b03041b3836d005a04243c7402d81820d9c1b6802d02121f52016c1c7020218cc06084d3098607641b3836906d60db401686690cd61bf438a84d7094a1144091879f14620e147ba849b0b121ef40d4861f0f863edc23883df08c21f1a016c10101820d9c1b4836d005a1bbc024810909a607643e3812f1f22018c24887f880930be42a581d100923e5c3b5404988061f4a016c02d05e629343ae402d838e18cc0ec836706da012422884a509ae1c5439e802d143e12fc3dc404983b2043c091814b025a1ee2016c1c70c66130c0ec835d06ce0db4358804900ca055409685a105b24154532814b0b8a079407d8503045e1444025810f005a3b1c2288661094a1a3407984f509ae3d2c0ad87110aa23eda0aac36706da1ee4084c123097e1142032c56d0b0e1712024c6b103b2071c1b3836906da01240a5812d0f72048c674839319e901260ec81c70c66130c1ae836706da043c0168451094a135c388871b009203e408c866101e60554084815902ae056c3b180650c91056e2d082d9129617120aac35d06d60db41c284b90f7a1d7c3dc815507c62992024c701094a00b40ec836b06da3b6c084838509721ef43cf87b91f6e172416c869714ca09dc28780fb009208bc0ff81190cca1a4a084c1d906ce0da41b6881920aa0e741d28e5a82030404420836b06da04240a9815110de0e1441c410983b21ebc0e3887f0c72040425284d70e2a1cf4358866b01820d9c1b4836d02de043c088815b05fa1154377882705e60b6450f91450a5a04242b5839d074a164472d8b6f0e610bf6269849082df07640e38639094a135c38986710e2a19ac09e81491722018c18e87f908720b3a080c7af027a21fc0e380c109a607641b3836906da1124228810f02461f6408087150cd6052c1799099104d04f61b4836d025e04b43bc41018c7207641b4836b0f4221bc2c4885907ee21f2060c36706d6030425f867a8183030443f87af0b0a07643ec81010c72071c26181d906d20db409e877d0a96203c19e816f0e82042417988270dde219409782fd0e220d3c85a80b90176030c3c688590c3640621a7c33d10de1e747ba9019029e1e3405d864e85fb18e40ec87a1147d05be31c81c703b20da41b5836d03221e844378f75093616240a781a90c3e21647c98471025e2192084c63903b20da41b68108827b18e40e381d906d20db417c813d0213171408485a10ef104f60ec87410e86064436987a1069e3e9418f8838818316141b3836b0ade11e406089130efa04f40b787c307f201143b5416f83b20dac1b6832520c212b405882f90bce17ac24d87a2827b0dac1b687d5064a12b405885e70bd6126c43640c1818215bc23c86330b0a134c0ec836b06da0bf424d8a35027a152c4fc8df90e2a1c4c38d873d0e661b4c0b787d510da0c9436d416f83b205bc3c7879f05f217120b7c32520821b6c17c87a2827b0db41b5849b0c66161426181d90c0a0c748808617027a1eb43d1878f0f2a1eac2f587a106460cf42a787110cfe167c2d087590f2d04f618e836d06d6126c31984c303b2071c26b87110e261ccc3da832302de04f443685eb0bf904f60ec81c709ae1c5439e8617027a04242e385c50b421d6429788208eb30da41b686ef217220ba09ec61705e604f43ac87f521721fc23acc61703b20cf43ac80b90186186c41690b910291ed63ea87b50f961f4c3cf833d0bd6449217ec58509a6179c30a82fd1eea28d4058882b0f1e0c94880854a905716142f3863303b2071c26b87130e6617f23cfc36906da167c2d08a4085fb) (q (ReplayFast.packedGroup 6 0x347544305801a3a82013c00d004d0c0e006850086031f5c04a42e783ce0b9c5e142fd8916177a046c0fb0ad60232177c1c506950b9e10d910885af127c27642d587362bec1168ae48257070409540af815e2892166c21d0c190a9601e82a482ff13fc0bf415d89fe05720bdc64102f50b26245899485733c7c34242a38a0e2a720e6c1cd08550a7624689ce84ef12dc84d4275801a09b400f8f24849700cc877422f85de41ca115c3230ced04ae319812a844313fc20c41f9806a2ef20eec34711c105fe2d790c282bb16bc15c414f83761b120a3c2f30dfd04c62d2908c824f02f468c8d2f04562f12074c0cb0ded02c60f581e7025a04bc3ee88f70fc902be00f8289028d01d603a86bd03ce091c059817e80eb03a400f801d03d2005405881270fc220a435e81310f7602bc3bb828b029e05741818d25044201d45ef415d83d6007400a8d2d00ea204a0a7c1eb03ce07a46c183031b1504c607487e1003e04c40a3c28d108d04c635e80e90fc202cc0ee4127845e049c058801f051203a435e81dd016e1eea093c0b101d2007c19e826d03d6079c0f487ed0fbe04c431a822f14261db46c78b1b1b7a377405d81c9028e09d418286d10d9606747db812705ae167417387dc827b256442181c70f3504c63f683210fbd02c605887ed0496209400f80e9109a079c20d40b183d607a4189815d049603a400f81e7016204c40a7813d08361efa09ec01f01d207ac0f4831302ba02c4098824b029e07e409e8325107e12ac135801f03ce0f4c6cb828b01661dda0a7c811064a1eda098c7e1064a1ec2058c0e9003e053c09881f90161053e0f581e90626057418a85e7049604f400f8811102e1f743db8289037e12ac7a6413181d204c4058c1eb03d20c4c0ae813d0fc21f9c3d88635037e02c2098c0e9060204f40f581e9062a0c4c0ae81e71b0e067c0a78615003e09dc3df87c9051218d4174834d0d9e1b4436586b10d921a740988eed0f8a0a7434d8498853b1294253905b0f9909de0f38d1d03d2361c18082771b5e0f241e68dad1b5623bc775427783d607a4189819f062a185409e84a5095a12ac271886684a707ac0f3808a849707ac0f381e9062a0c4c30f905881d3065c07481e3803a079c00a870e81eb06841ac40e9a25e03a40f380f5053a2f0a074cef501d21db420187ea81d303d43f4801d002a01d414e80e883bb00740f380151a62363c03a822117d103d60f5859b058d03a60f38bc2803f007c074901703ba03d41fc878681eb03d442a40e981d2007c438901703bb03a400f80f503c607743c141e381d2007c07a840307f621420eec3f70ef507663e8887082f712ec24784dc828f0c841a840f581aa156407a40e9803e405c7da81e71ee607a413f81a30c323acc00e81e7002a123c84a80771786092c3f183f50ed902c60f4826b012e1a5200fc80d04a61fdc05887b3064a06fc00f81eb01d241043688675028e0b34087817b0fe604f43ff84ab0f8105ee12987f7064a06fc0a8817b012e1af20a3c80d01621ecc074801f100e0cb43f982530fee06fc82086cb0d7620dc0a886d10cea1b3c33586d3064a18f419b876103d607740f382cb03b2043c4018f2302f612ac3ff8edf0ff61e4c264854d1f6e167417087ef054604b416a8147033a346c0178b7681d3094c3fb81eb03ce1e4c17c82eb01d2202a058c01f03d643da00fc2530fee2034058832506421ecc00f87f2816302c43d9833503d6048c16240e981161fba058c807101a161412987f70c7a07ac0df80b10ffe054c25585eb04ee41f4074874f0ea2043c01986c90da61cb439f808905360b1419687f31d4a027478081e28163094c3fb8807101a161431e84fb027a1fcc2f680b10c021d44369873f052e1f6c550859b0a7502c609e87f30bda094c3fb81bf0c7a0cdc25688031dbe166c3fd880b0992153405887ef0b420bb433f86cb208102c612987f7066e07ac0f388f70ffa167c33f86cb01621e4a13bc4ab0db5007e0f581e9065e007a129c331045e3bd43b888030806201a117c1e9149d07d60f582ca83cb12ec247844c83b312b43198751064a07ac4a487f3027a1ffc36d858502cf0cb4163413d82ce04f20cac61f0c2e0ca4850831682ff005400e807682fb0cd41674139801a04e20b7c48b222905ae23f8b5b08c1056e2e785d50c55056631186190bb5055e2d3852680f3010c03c41559f7e0e7c1d48395180905262048cc6827b07ac0f485f30635044e0df81bd0eed04463a28998820305cc0fa40c3922e274a05fc00d0b2a3eba00bc0b3214d00360ec8017001a123c05f40c18b360b3a05fc0bf07fa10040618784817f044405f885701820402088c78901820ffc4394109865a293a080c3f110e5030e1b4836b07e60ff486588528183076400b848f001902f6306860880cb16ac84f40498b560b92022cf29222100b619682ad05890036006802d008a25b43e74045801a012443c87af037621fc3d784bb008a21f43c6813d03b20b6c2a582f908ce3dfa024c00d005a1e9c43a80490f0a02f440280bf10a6030c2a98064817f0da41b590ca817b012431781bb128a1d9c0ec835d06d20dac1b689130efa214c19282f90162132436786d10d9619ac33a86c91e1204440898873109e01940ca80bf0cae02f44348385096e126c4198f750c3e3edc0d484710b3e) (ReplayFast.packedGroup 6 0x1a240da8a8c84df07fc78583af19ee05e42c285c1089a3e0425d8f8282f307fc785842f02f233dc67e83af0b8223ca0bcc429085e05ac00e824504360e546888ca31a1e32bc285804f0a260f444ef8c2d21b609bc0f88199207a1a04344826d02f21a3432e8ce304e20ddc1698d0119960c347f543af82f623c21a4c00b078507fe05981ff088210ec251842f003a035c10d8f0b214e11ac2b6859b129a30b486d81ed0d1219741bb83c51a010c9e1ca8ca284df30b481f8cb683ff07fc1e6801d01ae05ac122821b1e160f441e287d7075e329464e8c191922327c04485530d261b1c54a826f1926099464c834902f20c9a2a9c3d90ca60ecc1ca84951946108c65043af8a160ebc6148d03207e40f465a817904ca337a1d7c50b03de1a2432e83771836309c61786870e4a1a0436f868d0a160f645ee8c1d04e20ebc13285930bf6308a1d7cc2f0b8230b4211849d18560bcc24a894286ef00d449141ff81ae007410d8f0b195233f41e883c51866341c01a83d90112027432b865d0dbe1a241da81b589d207c20b5c01d048a3c2c02183af00e20f340b581ff087a06d46ca83951b2506d6218843d04360ddc2a9843d0862086c2b883951a6a3814705850b0ad2163c398873701e61a2c0da81f11bbe00d40f5810318aa029c01345719a6e385c707850b0ab715a42ad437786ee154c2b882711c0e1704705457189460b4416982f30ae2384c6f081eb0206044c01382bd014e065c6fb8c5702f2242a2b8c5b70b8225346f1846903d60f7a1bbc57106ee154a2b8ce17072a382a1bbc6910d521c942e08d371c26383c38181b51bee0af46f041ff843605ac6558cbf19723254664850b03fe128c3518423198615a42b88377098f0bcc17684c68ae33254664850b0ab7198c2c741ff83fe108c1ca8cc483ff3254664850b0a26013c562821b089a330c2b4857108aa12442db85390bb2163c39882cb0d1a07ac0ff826d0606156c26245718ad2142c2b8837d07b20f1466045718dc61b8434586510ae105ae21d844702d5161e312861d0bbd15c6205800503e10ebe1d788f1003a3c2c02184e5097605ec26e80770c2e3d5423a85539bde0e546f4447591e6234c2008933143224f20b5c16b19890ebe00e8043087610f4478817b00ee006c29d84f70a2e3d5439d43779fd209c200ec01d00f905ae1ca8cbe803b3e3c02880550b4a3af446e801d051200740598f8f00a2237475e8f0b00a6150402a816b087a111c2188377129a16dc1ca8c551c0a382c2b482e71a690dde2b88dee82d732fc1ca8cc5092201242c38cb8803b3e3c02888dd1d7a00740898f0b00a6150402a85290aa60ddc65f8475198a05ac1d74377803a044c294843d02d6272448e89c108fa0ddc70345539f1e014446e801d02263af478580530a8201542d2852902d642922a0c16f0aa61504211851708e11696855828488eb11d44e48483123511d623a837713810a2651390a505120a5c1f889f08b3b164452c83fd14a905ce644839518e9027e07e81730066280404f459187e60fc4539458987e626022c3ca2712620bd41fe894e8afb03f40ba803308b6198408c456f8ad210b208bc033022e248a2b6cca3072a32722b5cc371a9a05d464b43bf877e12722a6d0ab008615321d7c9c90922010c47484730a520dbc03185d10eae26941d789c1215615321d7c3771e7e1b941d74553a28244542a0416b87e226cc4e38919137e259431f847d02d641844e282eb009226822a8c4f10b0e14da0b5c1c505f205ac1cc87528a9b2984890432986520ff41f988b314c22702194c9d5116a0fc453089c284bf0f7c6dc40f5855a0ca407a416384be058c7a84107a01a041c812454b9da62b72296c5990605143e242863920aa3ad450f42f18a1600e47de82f10e6e1a2c80141a78c461484074838a8283069c28781450282325a287cbc702862ed20d3ce0917a5056e0d3815a8a03069c39044ff834e2172277c1a72279135e0d3913e89a3069c74f44cb834e451a264c1a71fe913160d3857c8637069c18d44b9834e3b0224fc1a71e29126e0d3862a836f069c0db44819e563ffc868416d870a177a005c00b000a027207cc0f902da0462075c0eb06bd11fe7938b0688f313dc29f44678ad60b4c8048eb1152d1186307830288b71b7c3798a8e854f02cc03e41b585a60a9a0d3c1b50996069c2688f2d11e110ae28d853e85cf00d47e142d580160f0a0f1c8a5113e129c45041958c4618642aa805b0bbd04e655382d481eb065485c82e30c2a03d2089c335027102ee15d82bf156102c6058821b09f614fc17340b183c61db403a832d0fbe0cd43d887ed066210ac3f0873f0d960544089801f01760cf401f80b10c9d10ae00f826d08550a7e2cf847b053d11262cd82ca885710ac50982890eed02c605887908857007c136828b14251086069802688370bb4866407980ae01e220cc50b0472198c54b440981fa1032049c4b3091213840d0866e801b003404943fb801a3dda1fbc00d0d3d0f8e00684ee80b7003402d43df801a10821d2c00d22690e76006900e870b003489b436d801a3d121b5c00d140d0da600689ee82bf00340af4367801a24aa1aec00d21210d66006900686a300347b340c7801a031a1a7c00d1f5d0d360068f9c86970034781431b801a3ce218bc00d0ea904ce0068132862b))))) (q (q (q (ReplayFast.packedGroup 6 0x45022a0c11f004d14f676a8e4a8a0b0b7422444f59f9e1142274d00120da358a26aced31ebd0ef61de86f686fb00641be44c791060bac45444af88e6431a10bc49f042d0df6007837c8927133c2d8830285db233c17688e288f70e9c6ac43db940a0f6c51c4475838e2222235c5b30b5e0c0a0acc05b02b1116602d82ca88af3b4c24843db85e624ea1e1c3db028a0f0a226d04b092110a672c853c883f0e142ee43e583463d621eec8d105d623921edcbbb028630021e1c13f19c50e965f98a291c490df600d83a486eb122c7af43658c3e18542ee436180ae3bdc1ba434980820b3a186c3c70ded0ba62cc82ce85cf010c7ab42d583aa03ba153c49f04310a2662285bf188d09ce081802684df0144837401780a6005c03b40a18066199432e80a083ff0b44138417983ea014c03b410d9d3a11ec46f4101806605d40448fd503d9038e0218423092211c481490a700ed007650c8efb0d41002e00e83e50086002c1d7807711e2014c1ad81f508e9002e07183c507a200741f2800b021e010c85387d703ea0404086835b02f605ae0b586a10db20fcc0bc41b58522285a0bcca2b05d6283a0b5c4c702d624cc7c4416b94060be41f9892e821b3e5c0128a2702d6202408683e28203429c0fa87d7036a05e408041f580920b940f0c5170a7505e60bd81791db104060808a26836b3af47d3817989ce031a080c1010b3620240b5c2f921ae24ca080c1f5060a031c04a8265059d038e00e83e51e163e3c2a1805100a605ec02488f11d7a038c513893105d203fe1fe83f11419027e1448328803b027c00e821b054d027e785801d04363e3c029854107ca01442d2801b0032002c1e683c5043605e407f826104ca3cbc29f84f7083e06d401c816b013e37ac6278de51bda1254080409f843a31246cd809f1b4506d66978c371a82352404fc0e5013d03fe07f8d2f186e351c693803307b207844aa40ff807203fc10e8da1189236141ec8547036903fe6f58c4f01fe36ec1ec8fc703c31b9c5ee41799a8a367c10e8de882d7369c10e8df081ff37c40ba8c4e803b0f1400e40e381ae02cc76c90ab065100761e6801d07ca002c78580ff01c6351c7208deb01f61a24332865d07a2317c072824a81c70f4407140fb8a16400a071c3d906c2043c0718d1b186e15ac69781e1009e144c019808901ca026c32b864b0dbe19241be83b301fa03ec22a84931a92133469f40e387b200fc285803903e21a0434486870d1a1b7c332865d0e4a05ac0448939076a37c46c68b1509e6092c0ba82710b1e036c071867916bd05ae3798c65072a318c211856f18c103fe7198d451bd224e41e88c5c803b0f141e68f0b003a37a46fa843b072a37ba00ecf0b003a390c719843b072a38fa00ec00b1e160f4400e843b085e03fc6a28e351c72317401c80fd0112039404e845b0cad03fe1ec80ff064e05aa00ece3d1aa210a4633400b9e16002c00e8179087a111c72683951c7905e66698cdb08760e5466b401d80163c2c00e8179078a33520bcc43d02e20e541e28e3282e30f1471f401d80163c2c00e8d45192e10f40b5c3951a95007600e821b02d6142c220800b02e210f40b9c3d1184105c600e821b02d6142c220800b1e160f4462e80ff872a318a005c0ff001605e42188447088610f40b5801d04363c2c1e8817102e61104072832709d20ddc1ec86571cea141473d41718a1611040b885c118e2321c63f83d9092a07fc37886fb04dd07fe2858a7c82e305c4637839518fd05c628585690b1e1cc439b86f30d1607c400283c3092a321c1ca8c7281ff002c0bc8431087a007410d8f0b01fe142c0b883c51ce239bc2e0855a82e30d8400580ff0a16077c0bc8431088610f40b5801d048a086c01f83c507a20e547438e7f16fa36dc1398c7881ff05e42238f0b01fe0f1473940ff82f2111c21e8395078a3a22005cf0b001603fc1e28d5a81ff05e421e800b072a0f146b4400b87a205e421e8f0b001631041ca8c3a801705e40ff8431088610f40b58f0b001635dc1ca8d60801700fc1738d5f1aba039426a82d507ba0f6c2b485c100161bd437986eb0e622a34274858e801715a424a8aed080e0f0c22c845701fe002c378870d151a12bc25885450bf205c475d400b8cbe002a16ac49501ca022416a42e785ce0e546b742e7811212541ca902107b20b561d986f10dda197c328834883ff111c21e8f0b1aca0e546bd417982d6007410d81790876108c1e281ff1a1a328467f850b08820f4461541ff9e16007410d824502d605e421a842303fe0ebc1e280b100860b546528c9d1922327c1ec849507a2425460c80e5011223b42a98161093a3cbc34983fb02ca09848158a9485ab3c2c00e821b048a05ac0bc843b086a0f1401f83d103be0d9418682d519e6341c6568acf1852142c139c569009e144c072803505ce07bc0fc8199079e16ec2dc868104e617dc309854909e90b5624a82d519fa30cc214c3d9064f110427481b485ab142c22081ef184e1a041ec82d4861b34546178d030a16110216ac6df0de609be16a83b282f305e40b5801d04360f441e2832708520c34274826f0883039401a865906ed10a61ca8d00861b0f640da826f872a30b20dac0e501122a0c1bb417982f205ac00e821b1e1633d464e826f19fa110467c83d1078a309c67980e5006a0ddc32b865d0dbe) (q (ReplayFast.packedGroup 6 0x442403e809f02ca010c56f80c70fae044c1e2859b015203ac11483e920ca07bc19685b2813f02bc2cd80af0c8a01ec03e9109013e037c07581572156046c06b910f059e01040638ed9043d055e884826b01be295c03e80eb04c2046c2cd826b20ca0b1c18785b281d723f485590650aae016a06fd10f14ae01f456f8041058a0b3c2cb80ea813f02bc322807b023601f4132832d01be14fc8558f1301ae2b1c530809f0c823c1426484b51df1037e057807b01be055a0f7d0a512be166c2f08473041d055e114811b221213a42cd85b720ca39840ab850b060607bc2b18fc081bf0994057864500f6046c03e80df0505083e15782970256083c4de429787e226b206fc5ab01ae429c06f82bf20ca17747898a610c82027a10fca61013d083e148899c80f702bc2cd807a81d709ac87f80eb1f723cec15d40eb855a083c7fd407b815e03ac020807b00ae087c163829715be01ec029804900ae443c52b826b201625e429f90ab09ee0aec18885010b31087e075804115be02bc03d805700fa442488780c704ca087c14bc165087a178210fc0d7052e42ac76c83290b0a087c1c78fe11a690a5e3ad829720e220ec1c840eb80fa035c05780eb220e0594021906515be05ec3ad832881d70b3c13280af00fa443c075853f09ee169c28d85f70e7503ae03e80d720e203ac6298dbf010e15422c4c9830b1226222d9c8fd02ae11862308ffa89b3190485640eb9fc230d469e8d25192a00dc0758fee877f07a40858fcf04ba009a14bcc531a6636fc0fc83bf1c0102be0578f9700f9064e14b8192894724b483f447f852626321a6c34d051a0a64465434d92120a2c4fe42af92ce276c4ea812b135d0a5e14b828d0532232214bc9fb0516241a0c9c96b13b1041e1ae83ec81c70d2c14240af80fa035c07180af0e8e11fc08d8ed900a2150c03d8043161102be071807d055e041c08d807d01c63c5c0c9831d066a0cb476c86c1214e014406280af210a15b4235830305420afc172834d1e3213640218f050c5a2c242748e610462257c14b8991135626f44dd89b313720cf42f68151061216e47d04297852e404a083c07d01c6041c157ced90d82429c0628ffb055a15b2083c0e300fa099476c90a700a203142b681eb055e11ac01382e5008616ca071c19300fa035c083874708fe046c2f9826b00ea191c2a18a570922128c7fd86050c46038c58444a3a21e01d412c860311fa128c3118f0f0ca7109c814447f989e34bc01a85431be611fc7f080890ca6379a2f9c1070e8e01f406b819304ca0a0c2f9811b0a861d6c2a18b0901c6188c19445f3989e34bc6dd85430eb607e2083c193020e17ca31fc67306a117ce2f9844c820f064c226832d04ca041c31f46598cb2373a330c5330a5e26ea14bc29705220fcc4c9465992aa31b231fc1e70c8e124483d86ef082217d40d483028be7015478782cf092218fc8128eee8b673c64083897889b312d426c8ef9035115466298cbd1a6600cc23f44a3859e0b142bc83030be60d2c2d98526877f36441118d32841f083c1df41938a8601f40c985510e8e0f34251910716661d6c4eb853c8aa3064c03e90a7210a2ccc16f82e503d616cc181416382c617d2141cfbb00aa3ee40648282832701f40c987470cb215443ad85e513ad15467538fb91dfa03242918ed9214e18320c9c1930aa23c6a0c9c07d03261d6c82585e51399064e03e81e700aa01ec02085e5095e064c292852d8a5a0b3a0c9c4af129a3bdc8068193131603a232ccdef02363b5a329c3c51bd518fe03a863e8aa3046c155454da1b600cc62044a789a6129a1fdc5030aa102fe32780be8603031418043bf8c9e0c0a07cc03301f102ee2bc80ba873b3ed41fd4369866a0e721a7c5b506d10c5e327834e844b193c18b421d844a0872164c1c1141105962a6800a82c705941df40cd819a058a09ac1350591193e80b80b0835307dc0d4464ba1663e2a1a6d097069918fe167820f0a5918ce17d88e68c573b4c1079086843f364410f8d3282670b8c84b81328adb15b40f382de8c3708c45f6460f85be0b940f5846a86db425c1b644198ad210621edc82307b518362398cce8c0309ac3008ffa844b0e6c10f822515c1087610e839a8c1301d40634605868212441668311058a10fc163460186220b12120ce291bca09045f945fd8c0217f2301cefd09ee443c56f80410be5180688d8325063e26c22fec96912c2258a0afc15f21a500661308019217516be2d78fea8bb70c542364493854220da166c493093504ae191812a844f02f46978bc7044e346a05ec0bd059a08cc1188bda843b2c5c10e8ae48b33176c2cc45058a0a37ba2fbd0a705c914165fc82331a95127e16182bf0a0a037a1cac39f072a38aa0d4c39b093d02560d48095026517ce15d82c484772fec727823b1a990bbe09682ee890312047cf42ab8be60aac72e83971cd117ce1cf8395128117c601d8c188bcf0e7c76845db873e0e546fd45cf8b9e0eac1d18e2e8b9f2fd41d08bfc8b8f177421d85e28b8b43a41d48395179916ee3568395073e35522d7c60f1de515fe2bf82c68b4b0acc1824599a21a37f22c2cde7071e37a22b8d141043115be1d38e008adb11ac171456b9d96091a2adc3ed00151346123851b09a1129e53684ad094e261a2a9c27d048d15263118a1c8a8f17c41f145458a32) (ReplayFast.packedGroup 6 0x175c85380491f4e14a409e80c7834e031a012c075059e0b1c0818304804702cc03d80a700e201cc563802300420094071810906ba0adc1104109814e008c53081350941038e01285d70ba6038c26b83e281c700940ca402380f601cc0388023004e032c07781cf0372029c12290a700923e9c26c852902120eec0d380e3036a07643d482eb103d076603a831d036a21c40ec86d4818f086c06341a7834e06d443884830f5106d603a831d003e153c0da41a79086120c3cd410980f601c406580a701cb1aa41f480e9034e18642459092818f01d418e81e9018e038c07287a507fa1ea2072c2eb01ca0bba071c84307fa211a063c81b07fa207a011c07b014e01c403980231ff20ec4250848b0329029e03d807100e623d427380e30042029c1ac83b0814f3c2c03d807309ce038c0538021018e042426c83df214e18cc4a6846487bf038c05390a700f6008447a84d9048a124482583df083b1094213873a8213002c065870681c7139c03d807300e2009c26c801701c610744a640e381c6139c03d807300e2009c084801709b214ec84a8265083a146453081970922002c232c3291012289c17c90d881c702cc56384d901c614ec84a8ef90a2e163424d441d8a760f7c4f6854481c701ec039801709ce01c401380e3083a0f7e273853b07be1192071c0b309b201ec10d84910942038c130909514c220241948f97144e0be40728dee81c723d403d82450192038a304c3db07fa00722eec83b1a9516367cb864689c7379c41d8d2e89b313640598ed9018a3c5c005807b00e201cc27380271db2031478b87d703ae138c4cd84170781138e4cd83c909c6185416b44e19c0620ec69e418d9f8a4392049c4b3081e024c270861f20cd060e56e85dd0431051e0a3866d05b104861bf846e823b073c0c6811d0242060a0c3c4c50b1a126a0c1c1870c12060a268c4d1049d1b16840835c8487175c2a1423b848608ea35ec5a708e10ace7fd82b305891ad612e82ba836f0fcc5054091812206da0e5c1cd03951ab60e686ad0386238a358c9af131e0a4c45546ad839a072c49d445d8382117223ac2031ee5072e0e584748d43383470c84951c2103865f580e118a511de23b890c81cb318c6a58dc501ca07e234fc1a90431193e540850481cf039c34f42438486305411c8bd487bb0f74448421f8d6a1a82048c091043d038e32780e28b2719042c9427383d609ca339c1e9060500360f4800c8c5718ac82542ef85d60bba0bfc17f04160c0a04ac0950a41188e179839081cf039c0728bb08383071c0e0436d8406412a106c673041a188c1b646ab852623522d3c6170b4d18b62408f1901790dae235836a8c4f096c316431f92a21004313889b11b60c7c45246a98dee0fa42aa838c8d4b0a6c87e421587d6409410a46a3819e0d7437b46a187ce0fa402c90ba852b141c0ba8e7c84af095c14a89da8d3f2fbc0708c588d3708141a846979dee0fac30143e589ba0f9426f4693872e31a216ac3a105a9004e009904483130a04142826703111a4606783ec8d0b34e441d8dfe8cff0c9c68345b38822113a1dec25b04e90ec601380cf07790dc601b83710dba197c345809d1fde0ec42d9467b805e01ba33cc5f315b919de38f90ea8713431406880d5071119c61e5826a8cc7068c271466181ce03945d546338a8a445429d427f834211c2047cfeb011d09d613a827e8c5b0814013461b8532186a23fc47f134d186e4b7828b12cd12f614c828b13ed063e25e818e8c0b00c401d8bb48c073d7c7618adc842b0fa41f380d3042917de4a885fd04ae0a6444d45f39de23bdc11290bd04fd06260d581a3031115be13a8eae830b06142b742018d1a08022f8c3ff07fa22d2210c54f0e39033e06784208bbb01641f645b98b72225a0c2c3a9073e0e9c6044183830a060c0db42cd8c2e187c31182cc8b7322e419188aa8b67022469445a78c3e188c31282cc848708dc1218d7c84e336441388dfa8b2716a482445579d9e318a17bc2f70aad0c8645c88ad064222aa2c6c3110be9131e26388ac82cf0ad40b3457f8afe141228ec8b3112e22e409588aa887322b444b8325117107760ee8973121a0bcc4be4095835e02520e0c1cb0382220221bc439086e0b3a17bc2f705ea18ca17bc88905ee224a282c2c71fe60b3a13dd0df04f5130609182ce870f3bdc1c3422783d2016a093c5050982141411e851c817b049c11380bd2059148623582e4870f412c1c38fcb0a420b922b7c56f18260e84603456f87560e8c7344557910622dc17c88ac899b113c22984b709990b8623582e0850f06ac14344eb8b2613ac2c64551838a3bfa2a0c1250a8114765f682371a6d132e25588fa8983186c5e944b586ba0f9a050c17501410fc6196906a87c3241419088d680f701ec03e43b984be2daa03dc0b300f50c3e312861d0bb90a5e7fd830f04d50a0e14b82828723284448f42ad855a3c6a0acc55502b10ca686b894707e2255a16ac38f19f50abe56c8fdb0aaa03a210bc4cb042d0ab61cf856e811f0fa41f38f87034606bc04740eb807a03aa14bc5350cc228ea141c661137108a635280eb03d9087e1878260841f405426083b883df016c2a44157806e17c2075c0350072309204fc09f1fd5031e06382d481bf0fb4057c6230c42160c1ae409f8a3a0f8203dc0af0c8a01ec08d910f14ae))) (q (ReplayFast.packedGroup 6 0x185430f81b702c6111425b81a882c715d40f481950a8210cc12e8162832b065422541b7879a0f14223842f093a06a60c382c4802f06dc0b7400d82de00341e2843b085e1a5c2f290cb01fd003600b86730a3e14940b7807b03d2081c0af81a904ca065c0fb839b04ce01c40398009001a073c0ad82aa839f266c3234195877e0b1200bc265032e07dc1cd80170d8209f426b85970c8d005e2b9857909ee05bc03d807100e6086400b82e282df099c076412f85b610d427240ff81fe073c03d80710166429c563812f0012052c77b816f032a185c30f85ad054e032418b41959cda11ba07fc07b00122a8403d800901fe04bc05990a70b4e11c477b824881ff073c03d80710166429c097800903aa3e9c07f81eb032a118c58441eb839e3e9c07f800901920d8458441d5816601ec0e78071214e04bc00481d501920d840f5846f228215ec18141eb93da109421384110e7507562088413083a02cc8538195832a09220e7c3870166429c09785b500f60b8c0f586ef0b020c0c105904a825f0ca40978f97144e03fc17c88090166073c8538048839f02cc0978f9701fe0ca451382f91012094c03d90a704164214181412f80c60ca412081d5144e04bc15c81cf063a01d4152836901dd04be0e2847d1e6e19ac36786690dfa04bc8288f4721aa181c38b8a5085730754513824100c60ca40e2847d1e6e19ac367858920861672152cad900120f4458441d583aa2b640048ee30922253429e424195de0ff4573423f8aaa0f9c28c8525029503a62aa86f7034603a41f5823f0aaa0f9c2928519049108fe0888331047b0d540884223859617347e74221844208f46784221844608845e08241044608fc1528cfd0a3214fc11082b9048d04a65ee86e702510ae6152837519f90a96111822107322f0211fc22304422f0429d8519073233f2111cd17072e33f41118c33047e2f0402180b31ead088e11f8bc11952010c68b82a50436088c56f8cb0854b0f146838d171952141c2208cc88523086c03d42418752344211fc3ab1a2d08f61d183a11782345c110cca9199208f41108cf102360e3c67e423d848a08846788cc919621a3c15242218012002c03c83d7043632a466483d1078a19fc61941fb897612420f3c0610a4a0e341c58b0303ce175418185750af2133c2ac854a83b30c5435e41cd894e42ba0d8c4ad0995065656e8570826f04dc16f414588fe22a2034c97b0d4a2272000c09700d200040348139843a20ec04c409d8366069404e406980d204e421e8586827306c40d2843d0c3a3acc0bb862508620652034c2c3058207340a280b300d204e41a0833f016e17f2034c13907360d0c19f8b3d166a131c169891500d201f45424145816607640bb81cd06860b041cd8345067e07ec15c8111162e2c4c53f82d3028a24520fdc1cd00f5076612181cd8436025c2238099107600020dcd0ed031301540a5416587123e1a094c0351fdd042e094874a814b090411f823d180501be1668468809b09940c4404b8226146c05e40279a52370c0b28cb5004e375c0048be3027e08dc0258d890a3600e406b853b0b6e07b434486870caa1ae403782ff009a0b4433c8dd0804f059465a8dc305461a1c39286890cca08e42948039037237240258d89039a37642df82f1152e37042b48dd30846042c6ea85e10286009c1278920804f079c02a8043004e029418041cd887610bc6ea8acd1ba505966e181b91b9205945f180091bae111c2188dd90832374a0b2c1b91b9210f40b241b987460e845f180091bad04ee09d8678809706e45f181f70756375c1d483991baa374428c853b0bae012c6ec41b983ee06de004814a82cb0ea46ea404b80960eac6eb404b9b8608dc06b81650d1219546c4804b0cf605146ea8a91196a018c21e8dc9072637440dac24722390596285802f046e07c203cc07902c9069e02b848b055e01da0cac46d1299055e1a48076829b07341a9414b849201ea09ec0351fbe401208ec21b2156044e10d810980f61202072c5bd0b8617046c040e3891e1cd2063c2451ee5029e03d80ec813b01ec0784045890a071c022814a810b0cfc1a18746810703ac0ab40258cfa1cfa004c07b00e2091405380090016020c85380490049020e06583c701c90096041807b014e3e9c26c80730012002c799890f019601c429480630fae429c04280c7004902160058f310bae122c21e84a122560b2c0f58106810701ec03980a70012002c065807103d202cc3eb90a7004a122c21e84a1020e3fe48954025804a1284040c3ed203a041a012c13521460d741d840238a161434718400980f6029c26c824500c6008c78580b301c60424089811d065201ec2c282910012316c1c78c5c8013002401b80351a8500260048d45071e350a004c1c5066e00fc10d80d703f207b434086890d1a197404e8009010202140418025063a4354368819d025a07ec1328d84823b136405380231f4e289a089c4d9014e008c7d38a27022601ec05380230166429c031824509b2038c56387d7027a16240be8335023904f60118f0b02120e5426c90610b222962089c109014e01ec12280b3214e01240118f0b09b2018c4388a1512ae0e5409681c5029a044c335898914e61b3c821410980f6091426c80a7004602cc85380491f4e03fe1948a2705d603fc19482eb036e2bc2071c53900b6) (q (ReplayFast.packedGroup 6 0xc3a0a1c08717f201ec10d85dc810f06d41e88086824f0754187408780c60cdc72580870a7e091c0938def1a96318c1d18e2d028638dc1e28ef702a638fa0a1c1e91b8a352c63183a31c5a018c2ab814302e1021e63181e91b8a021c03181271bde352c01583371c96146428d8db51b4a254c12a41e9866e392c031913b066e392c03181e90a720cba0f4c1e91a96089c285805b1c99089e03182650aae37bc6a58c6300560b3434486870cba1c9433985630b6e38946a582271c9a162c2fd83771c920f2471f43378a523c32197cbf91fce0e6488e8e36827704ec7af4329807a181201dc03b0072406a049c4b3012507de77c81f6864f412c7e7431b98ca318463382f1186d08ce12380b10086004c119408f9f0e023a189c8d308020072051c67714f2233431780a283ab0f9c37b81d5026a033a187d0951e6a14ea185c547045909ee005826f04f508ce00580cf0e0d06d61d18e2c82e705440ce86c30615046e19d8337067227fa03cc11b19a205cc0da8079177106d664b83ab19b232e4031811b19a208cc1e28cd5064e0f5c1ec8cd31dee06d208dc11b07462ee208dccb906de0c4c1c7821b0236334a03cc31b197201e403d821b062501e6187821b00f10c6e66c831b072e334a18dccb90236086c1878cd10742336218ad0870ad90c4e668883b192d0c3e1e883c518423354187800b02a6325a187c30f17720a44189830f177233641cb82e719a50c4e66c80d707a200346108cb310d6325a187c3ab19b105de03d8184806f14640fb81771df100c601b8031007a2e9a186c123016e12fc4fa4137841204da06fc5d701bd0c160068f1286030ebc47942ff8b6e086c2a1821b0a620a64035807b17e1097e1f681af08dd094e020825f04a6015c1fb42fd805e2bd2178c03905e1078e37c842c8363078c0d888ff09522412178c0fb0d12199434086f3079e3afc2558ec685df1a94879401f84da007c1a5416f8492093c02a869e807f00fc0b7419d807e067216fc03f0e3904ce139813280a7014c7be41a583fa0c0a049c0930c2e18540d242d9891a21da169c70509610b3611981f08593021c044802685730cc416742a78a521d6a152cd471a9212546a6424d8cc6041a037c37d00ed0006000806e830f00040c3423d80021342048c0010121085e000821682b700040ad422d80021402115c00109fd087600084ee83fb000426b41f7800213220dfc001098906ce000831a835b000425c41a58cde103c87d41918be222cc20089d483170044010808c81e3004407840ef865e03ba078c0210779023634d839c808b121416487150e7a153c0c88711095a130c31b82f30c761684096874d20aa3edc35380f1008a144429585e9011906062d482fc82ef0eec1f7415f87920f4c25d859b032a14ec84a851907ce23c20a9c3d7064d050e1ec81288273166c260411780ea196c510820b00b5042e7d9822b0e92043c35d8493059503ce25585eb02a606fc36886750d921f040c08499092e03f408b40f1867a1082077c259062606ac08540e581ca25fc6a5409d840a09d204cc6870e4a2c8a042c15f220a11da000c0010366069404c808501de03c4314830d01fd0266000861d034a2c12042c085073607dc1248085073607dc12380010c5206cc173855a810b02141a2833f013a0442042cb1701322cac0428139165e0004312861d0bbe10f456285b707362b8410e850b01f61a0434380f30e4a2c8c5928fd116022c4a09cc59b01322cac042c001073607dc0d98085048e1c1c005409980020e6c0fb8341034a06b419f8529045a0264589813902860afc1248b19031617f20a1c52901322c4c09c8ac51fa22c9459785030b7e2c8c39b868b05462b8209cc39b03ee0b0412482a68133000404c844707360b4c116852903ee0d0c597830f0b7e09244d4409987360b4c562809908ce2cba04cc529000218741a186250876171c0bb85c3028624d2000c2d900020264294839b03ee052c04c8529073607dc1a2833f049a3ba40884099813204e416c81fd1622000455e834506823fac5c2821d15f63fdc22041fd80020ae41cd81f7068206941a28ffb0ad608f2000c097000207f209cc13904a202644ba81fc8273094404c800104d5026615282cd05b202641a2833f03fa025c15c82650e8a04e41658fd11076114425d8aff079223e428483ff06e104e615f81fd012e0ae409c42d981323f8457042cd80020a9416682b901320e8c1c78a7f0e122c82166c00105720af409cc39b06860d1419f813915c62b9416988cc8573002477442a7861e0212152c0991fc22bea13ec009018a01ec550830484f7002403b425d819e0fa2129c5a70bb504862d8812081271224049408386de020a00cc27d0031072e35684d3039501e6004807882f300240bc4241843618b20f5c21b0c35075628c827a839f2d8c12741bb801a09aa0dbc009218105be19d862f0b42184a0afc1bb037a06fc44440ad815a38ec1cc8bfc815b0e5c1d58bf6801b05bc03d826703d2429c1b5800904ca00340a5807b015a057a0d4d0bb15ba29820afc05503d20b3c163815f0206189c32740a381460b620cac00901d9058e03d90c082bf07a412e85a4802f449c127400d82de099403d807300e2005c00681f7073615d4339820b03d2081c0af816304ce15d421f8601058a008435a41638c42) (ReplayFast.packedGroup 6 0x13dc294800108e610fc212809f00c63b2c0098091011a0b8415f816e81230d6c198849104fe0d52046c085011a0994112809102c1023604282c505761adc048858502920772000c0c502b6146c2b580a3018a056c0af85190a2e14540468001081e097c276408d814603140ad853902be0f54045851b0a3214a4046809f00c6004c5b580d311e20d6c1f284df010a06840fa80ba813f031489c815a811b146428a82c30582049408f8691011a027c13540a3818a056c28d85390a3213dc29483d10166099c05b80ab079602d4112913b047e05e403180a3087e094c478835b010a02ee2cc810d0121028e062815b016614e489d80130a3602d40bc84f704ce0894055826907a2057c28c8529058a0a8405d83b908e610940ec80a282df07240168ffa82b7016c29d40c58162002485440978942438a047c1630322023c25289db018a272c04b89c31dbe274425584fd12cd03164ed808f094a024c24489d103a612ac4b34097811e129448f82db02f6083c065816320c622d2047c097011e259a04bc4bb09f9023e1ad89b913b60c9431a8163116a06f406289d10d2a12ec0b188b5012e023a062cedf1386058c1fa88b4811f01ec07340839612020c168815b1f0e07340ed80c501620aac606824900a2015485d8183043e0f2427b8013062605c439d85d50499020e10680c50162056c7c381cd03b60aac606897900a22334105834f005a0dac04782dd01061164248415b839a076c0dc80c5055630340fe8b09049201547be81e9010640441328429059e0b140c7831f005a0c440ad8312810706e40e684e9043603146068979049201547be82290d12197404181bb03b6438410e806982de01a210ec1cd043606e441d84bb0cb21a4c4aa81751b9907f60628c0d041a01547be81cd03fa081c05882650a59083612481cc83fb073406280b104922c2410383031ec2083410e8641083e42040fe421d83b60314189420d818a23c20edc64506b60aac24880c5181a0144880861706620d540d08f99057106e660680c5037106ee16a8ce7072e33ba0b7c2ef13b9036675189e5051e2362062c0b3181a036407f899b181a036407f8ed9018a1f5c1e483c11e0a185416b841704f90366606807b12f23e1c53086190c4203640dd824920ca127c0b741cd80f630320e4c46b1ec506c607e849508b60b4a0d6c1ad07fe10044ab41ad91220ff4447406f91fa01ba0b4c3c3074904de0cb807b1e81048e1c285e281d716ac84e402b8c8a065c01540e1857e13d2057c747010d02666218c8d185e320411c8098801f003c1064083810603aa01ec03d05f9024e2448092813b008415940538cc20382028c051057a0b0c21e804100f6086c0318473084e047c091826506620cb47be809d010a015409b814b0a52014c048831309c5024674e8a790cee2334317905280a701ec76580b1091e174429c81db060606b42c185ef02d1014621f8f7d00aa01ec0a58ecb00a602bc05882c700a20f8c15a82611ee60eba028c07b00a21abc29d82610122145c188821d09b6194c24840af816210f4020807b08e6109c545826b1efa014c009814b0796015c13a843f0a5205e405782c70d7a440c1508159014712441ad80a302c30c4c2c240a39d3a29e446682f301450566185857f045903a60d884010399037e05888f101a70eec0b082770d460dcc05a83d48197058c4ec8401116d022e19a85fe81032804113403987fe28da018c1c9038624f200ac4d501150046007801500221502017c8ab13560a6c4d7402b828a188c0c94003807202040188447010200c41eb80390862110c015802f006a2ecc5d78bb10ad2000c1e28bac800700140018495081a3aac1d9402b810200c401c843d00562f4c06583a717ad032e01c8081006210f421885c5078a447434b8246805700c401c843d00560ea4620403180621a645e5802b1871020601c8081084e032c0588f7d1d96015c028805504de3e1c1f685550296037c15e826b052e16ba065c081091600240748039010210fc004827a810300a4040800900f62a840148081001a00e401480810012178421980cb02b23bc4301814a81030204069807681033d5c058808084f74194530418983123f5a074cf5f029500e604180eb1d3600e4164843b00520f341e280e3034e09ec83283e703d100e61668e9b010603ac0058009016200a401c8473061e00cc0748c34861f002c00480b101d2325201cc473010603ac74d8029007200d41668009001602c40748c1e859b11cc5d042c9a1b600e42a640eb81d630e40198c9a850f3a9c31f902484ab0c6412c8286846325342488086844f035c164809a8427409410983ec82b305641f640af87ce097408180ae83df068c8a1419f833e0f141e8804304de06ec03b419f879a0f4402180750016089c0f485e509be13740f7807b05ce3b2c009819f0c2e186402a8527011a1182113c43d08760b3a0f7c5e51fad07a607f88f08133026407d41d5848a10aa0dac231046e2fa20b8c171082a0ffc1ee417188020ff446788e305d6223a0a9c0870bce0e9c717414392e2121c061412784de3f5a043c08717f2352c6f7812701ae00240598e4b0946318c283903f001a3712093c127028638b2093c1271c96021c5fc839705ce38da093c08717f2002405881431c5a002c0218def01d30f1409380e903de)))) (q (q (ReplayFast.packedGroup 6 0x3446840d3801a231a066c00d1111032600688e2818f003447340b3801a2412058c00d11f502b6006888c814f003405840a39bce34cc11b8bea8143123c2a1409b88fa021a04cc4a11ebe092204ac00d02ad022e02b8089801a3df2039cbc917e606d4039883b17fd01ce03983d1032a002a02dc05b0491020669d83a11a65016e292805a80fb01cc0cf8e571fc2354a039c00d0016408a025cf7311e1001603d821b00c6001200dcf5f0a4a04ec33c831508d9002e1b9804b0036002c0c4401b8096006c097817b0602005c03e854300e61d6c77b80ad05ee0bfc1074073811e0fcc20088ae8097006c097808107a20f1409380b102f60fac1eb804b04ca005c10a8111012a0c4c6978deb189e2ea40948dba809705ec00b82410222023c025840105ed012e6f28ba90871006e47883c5024e23c405883cd01a60dcc04083c500e6022400d830307060dfc025818d0321006e47880b109ee165400d80cf0dee186408e90650302025c0c8401b803604d41c6408991e20fac05883e7096a09747fc83e9023a006c0ae81ab034608f40c84073a276005c0394081879a0f440454073832203a411d4071818a0b2a006c00d019202cc0768ed901fe1564182400d8166029c076807100e61f5c0ca800d029602045508f3102fe06a2040c0b301da07a40eb8063032a02040a58ef701060f3426f800588760012040c21b02c501de7a980ef019a03440218f7a808f14bc29980ca808700441394035818e3c2a019c4dd03de137a013c0d913c61aac06c8a1a800b0f341e280a1087a108c0138009000a022401980350132142c021807903e21a0436f86f3008e342c6898569092a101c1d9845507b2020467d40478a1607c4341864d0d0e1c9434086df00ed010e0508033013210f42118027078a0024002808906c6010c1e680fb0d021a2434386830dbe199432e87250c9a011c04d824b01ae062204dc50b1d22391403bca970b7e13cc278853707e60ed2023c0fb0d0e1c94340803503be15a417880fd0c92011c03b80d7001a07e46e38a971bb5026621e8423004e0f14004800500660f3404c912d0a0e11043504099887a088401a8089078a002421183cd01323a4c7238e9502ea0a8c34086890dbe19743858924813310f41108089078a00241e680991d2e394415186810dbe1bcc1db84f30811026621e857d044100ce013843d08460f140048005079a00cc6bf82210afa35d2019c089078a0024211843d079a00cc6528ca1194e15a424a80990dda1944203845501020e5c64e4099887a0f346528423194212541d98fd907b2324c64e800d05cd00ce1e2800908460f340198d7d1a9a35c42df85030ad203f459187310de60e5c2058d6108aa020615782e6806700cc0448423079a0f140ba80811a920a940d880fd1d7e116c37a86570dd6026c1fc83b2810305d40198089078a0024211857d15e635cc2df80810de21bb437486670cbe1c9432680f90232045404d8a9709d603dc0e180db0aca159c2fc83fb033a157416f408188460f140048d7300860e5c6ae81a705ce00341578d2b09122f741eb8808800b0f341e88005188a30dc60c82891886311c61f8503164615a40f14005879a0f440028c8d0442319c6428c8f092a0a8c34086df033e3f641328c4c800b0f341e8850b010230c403c8c2f185616fc2b4849516461cc439b86f30d16103400281f28103142c1e683d10636020464585bf0131020607d86830c9a1a1c39286810dbe0f441788c830b7e2a5c27583fb033e0fcc1328bdd189500260058009024d009e211843d079a0f141e8802718fa31ec61e8c7705e230a2013c423087a0f341e28081004e028c093800a8147028c073810119e60e5c68241018a1603ec343872502023a047208b4d1d1504061788121072e39ba073c2211d1a3a3c14a8e848147356c1cb8d6c8103108c21e83cd078a0b9c013c00d01ae02040fc80268103327c6b58d67006605d407e808081430f341e283d1014610f474d81230202142c0f8868901423a6c28581f10d12197409e837701ce05d409240a1981e02845df4101879a0f1460b822102023042092c441176d048e21e80a3079a0f145e78bb517aa15f42118bd0814710f41e883cd1762108c05141219d1e34141788e8281bf037c074410d89ba137c30b90e6818b0004121403b8076326a05dc42b017902d67f08bc6815717cc04140a3974a2ebc5d982f1174d027e1038f72811b225c45984ad117101d60d285d30a7500de1088059042500ae03a8f9506620d5c30c81a3034200ac0468ecd016214fc04f84e507da00dc3ad82850a42023c06589d70156051450882f3010d00de8128ea71ebe18ac761402b89ee13ec03a80a306ba00ac30886431dc6027c19581a3006d00ae03a80a300f613942a1802b090202ae2a1808f0196275c2978e148057150c27d84f709ca0cc41aa83570342068c30b81210462041c29283890eb60b9401540a389ca04dc478408d811a01d429f8176811b01d427283d1014e23c203ac0751f4e02c404640758662139403a819706aa068c05188f5055202aa051c19701460d540d184e500ea052c02a8f7d0a5a0ba429280ab820e23c2051c0172152023604f80010119027e3218122811b190c0b64001818a056c29c851b036e08cc062815b036e14e40af80a30116146c28c85170a2a) (q (ReplayFast.packedGroup 6 0x3e201fc04d024200fc06482f901f100fe015802d809a048402d8043007e012c04680950202093c028809f049e00b419881cf03023fea04fc12120ba040404ac2f301f102360c7905d0425016e0258043023a0134090852f0436005c6a78005107638ba025c04d0a7600fc062851b0096010c00b80510571012e025818e807f11cc021811d009a0484297863702f202cc02d88f50a760784154809f0a36041c09380b9035e153c172856102021ca4393872b007e168439e869d0bd617b42e4827901620524109825106562ac202dc0430436047402681210a5e005c69d800510763802021c04d0a86010a026c04d00b6003c0058599223a0ab202dc05b00e6016c026808d00160aaa046c04d00b614a40008549016600ac08e8631024e153c064818f02f215841f687270e5e02e434e86d304f21cfc12880db00cf02dc870405b809a016c00a80670bc209242bc85250279019e00a85ab1eaa14e47e2805da10e3b0a02dc05b009a040456e8249016604743188529024e153c01580c9031e158439786d301f20bac0a6405b809a017402d85e080bb17cc12d8265000200d400fc247040a007a026c05d001e013403380c5011a025c2f9803506da09942a98158811b017402680739f0e05e2033c05d001e019c124843b03ce020a033c05d009a419403386110c863b84132898480cf0174007804d20ba040407c80c905d6002c0bc80830b9e3bc40b2838104ca025202ec179023a122c02e854f02ca049a02ec48b01f2191406481cb00ce14a4005805c80cf04745198a1705ea0bac18e81bb022a045c080405da0ae020c04c807a809b19140c740438212045201bc03700860a4c145808e8087010c022c00f0a85010e007819300ba013401b804300ce05b40ad808f1dea0d5c0e8835503ae185c30a815d03b206840a780450e22051435d90b905c607bc0e982a11f51019e02e862f006e010c14681b11dea074408e80e9038201ec0d98175029e029438a8323045e055c07a80d680bb06d4076404d868e044201bc04d0086044477a8037097a049a01bc00f0326013402e82991252019c03989e107f2143c4f88037054d01ce02681b5008601ec02e804d053224a40338073022203d40e889e5064607aa02ec11103a201340da813701fa071c0078193090a013417d80d30a6218e4088814f095a1c5438881f1045e1aec305859f026a03fc07a8ed302de0a840a8832306110136026899707fe0582026c0431dea0442021c3310221003e0078645022100f64da829b02c5003e2cd80430c8a030c03d800f03fa4194089808f009a0b1c16782a1021e004408182870c7e15bc1a8825104b201740178fcf0456046c0f986411346072c09c85ed0bfa00f403981731ed20374046404d801e044c04780430c8a07f48328365065a0cd4017803d01423abc128897701520132050c0d101aa085c3208d2280871914061800f03fa1784832836501e21d6c140828504aa023c12880b9035e03440178049067217b400f831d066a00f4042817312ee04b44d1848d1349007e1638043059d003e08f801f0022040c00790ab0add003e08f801f057a0b0412d82590086003c23c8504803f007c05082630181028600f807b07a23bc42f98179091e0552026c5a30229007e215801f02fa1914042807b059e07f418e86b7023e02f4047803d009a09448558280809b191401785ed05420c1c35d86cb12ee01340ad81150e72028407581c8809b1914047829b136e02840758fcf03c9007e35b811f0c8a03142cb82bf003e09ac215807b009a07340b480c2823f112400890ab0856047c1ce403d82ba0a6c4b1403980720462004c3c5001100ee194803d0075029e244845280b7029c02d400d801a0622005c00d001506b600681ac8097003402540df801a037a013c00d004d085600689e680eb029c03a4107814e041a046c00d01190566053815880a300340284213801a0bb2017c00d005d084605386c4841b00341894171801a05c20a1c00d028502160068084839f00340e74145801a0512034c00d00d107f6006825683f300347eb41f5801a0b9a0f9c0a70d790536006814c839700340e541f1801a11720f7c00d0d6107a605382e08027003400941e3801a19da0efc00d0a390776053869083b7029c1d841d9801a0e420ebc00d0665033e05380ce832300340c841d3801a16e20e6c00d0bed070600681c08393003426341c3801a10e20dec00d064106ee00683e0836f003417b41b5801a0d320c9c00d032506ce0068f10836300343a240c3801a030a0d4c0a707c5069e05383848223003408841a5801a23320cfc00d21e1067600688d2832f003446f4195801a29e20c7c00d11f1063605383668307003474e4181801a3b2a0bfc0a706b105e600688f082ef029c0d94175801a22420b7c00d117905b6006876e82c700344584161801a229a0afc00d11510576006889682b700344564157801a23620a4c00d11ad04f60538302827700344614137801a226209ac00d117504be00688ca8253003445f4127801a2312092c00d1115048e006889482430034481411d801a240208cc00d11c9045600688b28203003446740ff801a230207ec00d110903ee00688c881f3003444740f7801a221a077c00d112503b600688b881d3003445140e7801a220206dc00d11410366006890681af) (ReplayFast.packedGroup 6 0x2007c00f06b60642007c07b001e032c01a803100f6150c014802f002a00aa017c33500ee06f403e4015819600d40768037090e0054014854300620be40c881c5011e070c0ae873900fa0a7c87c86cb065a00f40af86bb005e12247bc8f4f04a217ca01bc037123a005c201808e806f0d6c03d80c300550016002835b006e27ac2008128800b00fc01b800513d100de01b8049002d00de01c8037080204ba01bc0370072012c024804701f60be401c804d0aa21b34399830d026e013c5618042809f0c3409b8325007218f425586b2809b011c07d830d026e0134243804701f60be4043404d868e12245618196809710040934047807e011c024c4010071011e0938017091e166c03282d9026a03fc175809a808703fc049813a807327f401c830d12dd00e6069803902f627ec4948ac3090e0be44f98489010d00fe1fe83ff01a500e61ff89f6806f134c0014031806e00c2012c93f122225740128936804305ec001401f804e01a40ca818303c6029c2288837032e101422f86be802b007c00a8038803f007c01f806b0041007e021801e806301ec015401f803e00c420080c6803f01ec023803f05f6007a023c0310802005a021c07b001f003c015403182f624f408c803100f600fc0358a3d1476083c2a182830c5e121c3a98c13091228ba01fc15b006b100404740298b6e00a200bc1ad02f6010c09180ef02ea03341868085007e02b40738325002e1cfc20d8195018603dc23a803480870d6c07c84d3035900fe0d681751dbe00d61f98124805314d4014402d810603142dd401b80a2006c00ec24f0056003c00e802d0016173a016c00306b606da00ec401003900ae015800b20ad00ae00d80488053011c047401b803644ea011c003223a025c89d8463053900860ad806d0199002628c80748003000c004801f004201ec000807b048a367410d8d43004612ec071802b04da00d4715804f0a2623d40cc802902fe01ba015c4bb00560d6c6f380e3042a0144043402b8976038c718807b048a367410d835b1bce350c03c80a70e3223d40098099032e1a04715837b06f2080439d40218012379c0018e2f1a8608d42af808f0492020c0a984891ebd002600f80090019007e05a800b17e900761278481011d006e247800280330c8c0854017864a03ca00ac40107fa0322008c1a71f5500161ad8003802a0044001803f048e09240288001059d000e00880190006005419683310c8e005c1238249000a014429d800103ee0b2c25b80e0802f0cc419a832d04d2004400c8003002a11cc2a1807b0eb6032c0ef8f1d17510046001801d0032000c00a8017000a01440cd801b027a148c28f8525040e004416782c5086e10940dc809d04d60aec7d681870122172a008c01b027a081c28f8003002e015400c832d0662191c34f85f502f20eec008401b8006005c02a819b002a0144002801909ee0864174826501550066001801500360064105813d0562115a00ec5430041006e001844d0029000e001801980f60644003c0bb0901000e00a821b003605e400182490422093c002805100220f24003401187d608fc89483e7069e2b72003c4f901be1a12001c01b0352158c0008179043616dc00a800b1d3200441348003000e1382008c0010352059c2ec82cf058e004402882b1056e06fc123802d019e0064030867107d1001e7e1858f000e34ca00dc645003600540d4800108e6059c00e818f03c6009c00f812b04ca04e4034401d803a01ca00fc01508e6063c0f18167004e04ac0338068803b006c00a848b012d006e124801506ea020c002824e802b005400e801f008600042a4800b02f205540d3802b1ebe018400d8265059e00440ed810512b500ae00a801f048e010a00ac04b003e0754015804d002a05e41ff8f73031d013600f802b03aa012c0438179035a3dcc241818e8097007c021821b0056002c02481d50b32025c825817109c50126005864a808710ac01fc07b017a064200fc01f0043044c0c8401f849e007c82e801d001a178401082aa803f007400682490bc2020c77b8add01aa02fa00ec02b003e010c01f80490492007400f8927040e0814039867904ca19cc00b808905d1012600e803f11ea0784154802b0092249c30681af062d0126015801f00871824043401d803e05e4015804311ea14ec1548107035e1514118801507b6100c00e4043807e005c00682ac807f007c2a1807b007e00ac3a380af1be60eb45f3403f803e00ac0a180ae805b156485d401f803e00b4257803f00f6302a01fc02d095e007c1248209010607e4605402d803e00b4124905d0416180c02f8314805b01ec00581848043092410586030aee04f200fc53b0a36183c0d7870702f10056016803f002a0ff406c4015802a007c215807b005602f40e4401f802a007c01080010a9214e40218247043201641f681788087005400f802100021524009818102f20fb40d581a302ee010a010c53900022b7412380090942015c09e80890b65007e0008549031601cc2f9803504ca007a00ac015223a10ac23c8179009206bc08340158b5614e47aa8021002a01741c64021800215242d58f55004205e4021c54907ce0f241e2845280430044099802103ba05e201fc02b0b6e150c000853b0a3607840ce8247069e3d540f4800901121332016c02d009a048401f8087090e))) (q (q (ReplayFast.packedGroup 4 0x34da013c0011aad00960008c9480470004697401d800234f200bc0011a3100560008d348023080c00240078002050416582a1004900060038001002a004400d8070802b005c0018131002900460058010800300041274013832a060c0d2807f028e067a008c0070002004412782470a3615e409e40118002093c00b8013059e006c0088002802b005400bc0012275005600081a9049d004e15e8012800f0004003800e802709a400980010029004e00980030002003c12782472276146c098813c802b086c00340139fc20004009821b090201140514013800200ec0f686890cba004c000801d0046014c1cc8ce7002e04fc7154013800200ec5d58beb12aa09945f0400180060d6c000808900ae060400d8291001e0104031817b097620ec01984dd0c2e063400a40018002004c006400180060d6c0098029059e0b142bc8291004e0a44031800f029604f4105883b041a0002014c2910026003c0a5826501063d7c1a78678804f164c0078099010500662668327089d004e148800f00520b2c15082cf00420914005801311ea000c154909504d209941ad817d0e760fc41148281010a0b44340868d005e060c0f18069004e18bc00c84a5003d00be41d82708053000c148800f00420914031835b018a14ec28c84bb1fc20434019801582d6) (ReplayFast.packedGroup 3 0xc400b8023003a0d7c36b868d055200540ff820c800f002c01082470022008c00e80290b82001a002c24f000a0034016802f0742009a002c0050876000404c848900050016006803b00560aac15c80210492011477b8039006a0014111844e80770034001808309120262015c02b008e07d401e402d873e0102008c2cb007e00ec22780111f9d003e089800e802709b4009401f84da007a000c0010059011e0008080808b00040724043800216ea020c00108f500fe0008140800b4174002403d80023e6a01dc26d032900e61368182806f000481340359de20012019c281000900c60008d32805f00046bc40298002)) (q (ReplayFast.packedGroup 2 0x10a001c00300c2000400d8089001600da001c0010116091a000c021000a002c001909500120002001c2b9000a002c001802105960b3c0be832d000e066c00c40038572001410d802122760b3c19682cb054205f42398021001614a40cd800d0006425413280330026412c0fd801e801b00840cd800b004a) (ReplayFast.packedGroup 0 0x200842a1800e80030004001800b0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22685 : (runProg 6 (evenMask 217) (s22685,get4 s22685 0) p22685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4352,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,Z5596,Z941,Z941⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6834,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z3200,(R Z7528 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z194,(R Z4733 u76 76),Z194,Z194⟩,⟨(R Z1177 u88 88),Z5978,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2259 36),Z7023,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3488,Z7804,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z426 1),(R Z4898 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R Z6231 u82 82),Z1447,Z1447⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z7147,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,Z3733⟩,⟨⟨Z695,Z5168,Z695,Z695⟩,⟨Z1809,Z6611,Z1809,Z1809⟩,⟨(R u113 Z2958 113),(R Z7291 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4460 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R (R Z5706 u120 120) u126 126),Z973,Z973⟩,⟨(R u106 Z2163 106),(R Z6889 u92 92),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u127 Z3254 127),(R Z7635 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4764,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1235,(R Z6034 u82 82),Z1235,Z1235⟩,⟨Z2345,(R Z7047 u82 82),Z2345,Z2345⟩,Z3547⟩,⟨⟨(R u90 Z502 90),(R Z4935 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1504,(R Z6366 u88 88),Z1504,Z1504⟩,⟨(R u113 Z2634 113),(R Z7183 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3794⟩,⟨⟨(R u79 Z743 79),Z5239,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6706,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u63 Z3025 63),(R Z7335 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,Z5824,Z989,Z989⟩,⟨(R u106 Z2179 106),(R Z6912 u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3296 127),(R Z7663 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4807,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1324 90),Z6099,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2401,(R Z7087 u88 88),Z2401,Z2401⟩,Z3594⟩,⟨⟨Z580,(R Z5030 u76 76),Z580,Z580⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6455 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2697 u100 100) u114 114),(R (R Z7227 u82 82) u92 92),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,Z3863⟩,⟨⟨(R u15 Z762 15),Z5288,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1923 u117 117),Z6747,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3087,Z7415,Z3087,Z3087⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4684 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1075 u117 117),(R Z5856 u126 126),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2214,(R Z6976 u92 92),Z2214,Z2214⟩,⟨Z3412,Z7740,Z3412,Z3412⟩⟩,⟨⟨(R u40 Z366 40),Z4854,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1389 u92 92),(R (R Z6178 u82 82) u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2503,Z7122,Z2503,Z2503⟩,Z3647⟩,⟨⟨(R u79 Z657 79),Z5061,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6551,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2881 u54 54),(R Z7261 u82 82),(R Z2881 u54 54),(R Z2881 u54 54)⟩,Z3915⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5440 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z6783,Z1989,Z1989⟩,⟨(R Z3121 u92 92),(R Z7496 u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4360 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z951,Z5606,Z951,Z951⟩,⟨(R Z2105 u42 42),Z6845,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3235 63),(R Z7536 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4740 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1187,Z5991,Z1187,Z1187⟩,⟨(R u106 Z2269 106),Z7030,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3495,Z7811,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4902 u120 120) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z6262,Z1470,Z1470⟩,⟨(R u49 Z2549 49),Z7159,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3746⟩,⟨⟨Z718,(R Z5187 u120 120),Z718,Z718⟩,⟨(R Z1813 u100 100),Z6654,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2976,Z7299,Z2976,Z2976⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨Z35,Z4470,Z35,Z35⟩,⟨Z977,(R Z5729 u120 120),Z977,Z977⟩,⟨(R u106 Z2167 106),Z6893,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3261 127),(R Z7640 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4771,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1259 u26 26),Z6059,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2352,(R Z7052 u82 82),Z2352,Z2352⟩,Z3559⟩,⟨⟨(R u15 Z513 15),(R (R Z4963 u76 76) u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1527 90),(R Z6386 u88 88),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2647,(R Z7194 u82 82),Z2647,Z2647⟩,Z3828⟩,⟨⟨(R u79 Z747 79),Z5245,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6719 u92 92),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u127 Z3050 127),(R Z7340 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4110 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4544 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5828,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2183 106),(R Z6920 u92 92),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3317,(R Z7678 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z334 79),Z4811,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6125,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7094 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3613⟩,⟨⟨Z587,(R Z5034 u76 76),Z587,Z587⟩,⟨Z1617,(R Z6476 u92 92),Z1617,Z1617⟩,⟨(R Z2724 u54 54),(R (R Z7232 u82 82) u92 92),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3873⟩,⟨⟨(R u15 Z766 15),Z5299,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6753 u82 82),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z3096,Z7445,Z3096,Z3096⟩,Z4170⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4696,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5864,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2236,Z6992,Z2236,Z2236⟩,⟨Z3432,Z7760,Z3432,Z3432⟩⟩,⟨⟨(R Z400 u88 88),(R Z4858 u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1399,(R Z6194 u82 82),Z1399,Z1399⟩,⟨(R u49 Z2510 49),Z7131,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3663⟩,⟨⟨Z669,(R Z5072 u126 126),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6559,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2920 49),(R Z7267 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5460,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2025 u104 104),(R Z6795 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3126 63),(R (R Z7503 u88 88) u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4426,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,Z5643,Z964,Z964⟩,⟨(R u106 Z2112 106),Z6862,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3244 63),(R Z7556 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4748 u76 76) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1191,Z6010,Z1191,Z1191⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7037 u82 82),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3503,Z7837,Z3503,Z3503⟩⟩,⟨⟨Z460,(R Z4919 u76 76),Z460,Z460⟩,⟨Z1491,Z6338,Z1491,Z1491⟩,⟨(R u49 Z2598 49),Z7166,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3758⟩,⟨⟨Z723,Z5211,Z723,Z723⟩,⟨(R u36 Z1821 36),Z6670,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7310 u88 88),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4496,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z981,Z5743,Z981,Z981⟩,⟨(R u106 Z2171 106),Z6898,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3266 63),(R Z7651 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4778,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1265 90),Z6070,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z7067,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3575⟩,⟨⟨(R u15 Z531 15),(R Z4987 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z6399 u88 88),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2665,(R (R Z7204 u82 82) u88 88),Z2665,Z2665⟩,Z3842⟩,⟨⟨(R u79 Z752 79),(R Z5257 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1891,Z6727,Z1891,Z1891⟩,⟨(R u127 Z3061 127),Z7357,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4634,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R Z5832 u120 120),Z1023,Z1023⟩,⟨(R u106 Z2187 106),(R Z6948 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3324,(R Z7684 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z343 79),(R Z4835 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,Z6139,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7108 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3618⟩,⟨⟨(R u15 Z621 15),(R Z5045 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1630,Z6514,Z1630,Z1630⟩,⟨(R u63 Z2821 63),(R (R Z7237 u82 82) u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3879⟩,⟨⟨(R u79 Z787 79),(R Z5304 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z6758 u82 82),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨Z3105,Z7453,Z3105,Z3105⟩,(R Z4178 u120 120)⟩⟩,⟨⟨⟨Z173,(R Z4710 u120 120),Z173,Z173⟩,⟨Z1132,(R Z5869 u120 120),Z1132,Z1132⟩,⟨Z2241,Z7004,Z2241,Z2241⟩,⟨Z3452,Z7771,Z3452,Z3452⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4880 u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1403,(R Z6202 u82 82),Z1403,Z1403⟩,⟨(R u49 Z2515 49),Z7136,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3670⟩,⟨⟨Z686,(R Z5101 u126 126),Z686,Z686⟩,⟨(R (R Z1737 u38 38) u42 42),Z6583,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2932 49),(R Z7279 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3990⟩,⟨⟨(R Z887 u22 22),(R Z5485 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6803 u88 88),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u127 Z3163 127),(R (R Z7508 u88 88) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4452,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R Z5650 u120 120),Z969,Z969⟩,⟨(R u106 Z2119 106),(R Z6884 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3250 127),(R Z7563 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4753,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1201,Z6019,Z1201,Z1201⟩,⟨Z2319,(R Z7042 u82 82),Z2319,Z2319⟩,Z3521⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4929 u76 76),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1497,(R Z6358 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2623 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3763⟩,⟨⟨(R u15 Z737 15),(R Z5219 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6679,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z7317 u88 88),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4512 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,Z5748,Z985,Z985⟩,⟨(R u106 Z2175 106),(R Z6907 u82 82),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u63 Z3270 63),(R Z7656 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z300,(R Z4783 u126 126),Z300,Z300⟩,⟨Z1277,Z6083,Z1277,Z1277⟩,⟨(R u106 Z2381 106),(R (R Z7083 u88 88) u92 92),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3585⟩,⟨⟨(R u79 Z556 79),(R Z5004 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6426,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2682,(R (R Z7211 u82 82) u88 88),Z2682,Z2682⟩,Z3854⟩,⟨⟨Z758,(R Z5265 u120 120),Z758,Z758⟩,⟨Z1897,(R Z6736 u92 92),Z1897,Z1897⟩,⟨Z3075,Z7389,Z3075,Z3075⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4648 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),(R (R Z5836 u120 120) u126 126),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2193,(R Z6955 u88 88),Z2193,Z2193⟩,⟨Z3375,Z7702,Z3375,Z3375⟩⟩,⟨⟨Z356,(R Z4846 u120 120),Z356,Z356⟩,⟨Z1364,Z6166,Z1364,Z1364⟩,⟨Z2492,(R Z7115 u92 92),Z2492,Z2492⟩,Z3637⟩,⟨⟨(R u15 Z634 15),(R Z5052 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1656 u88 88),Z6539,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2852 127),(R Z7254 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3884⟩,⟨⟨(R u79 Z794 79),(R Z5310 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 Z1978 40),(R Z6765 u88 88),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3114,Z7467,Z3114,Z3114⟩,(R Z4188 u126 126)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4720 u126 126),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1153,Z5958,Z1153,Z1153⟩,⟨Z2249,Z7011,Z2249,Z2249⟩,⟨Z3460,Z7788,Z3460,Z3460⟩⟩,⟨⟨(R u1 Z411 1),(R Z4891 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1413,(R Z6218 u82 82),Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z7141,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3704⟩,⟨⟨Z691,Z5144,Z691,Z691⟩,⟨(R u36 Z1773 36),Z6599,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2947 113),(R Z7284 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4008⟩,⟨⟨Z922,Z5504,Z922,Z922⟩,⟨(R u40 Z2039 40),(R Z6824 u92 92),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3189,(R Z7518 u88 88),Z3189,Z3189⟩,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4354,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z948,Z5600,Z948,Z948⟩,⟨(R u40 Z2050 40),Z6836,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3201 u54 54),(R Z7530 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4734 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1179 u88 88),(R Z5982 u92 92),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2260 36),Z7024,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3489,Z7805,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z440 65),Z4899,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R Z6238 u88 88),Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z7148,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3739⟩,⟨⟨Z704,(R Z5169 u120 120),Z704,Z704⟩,⟨Z1810,Z6615,Z1810,Z1810⟩,⟨Z2961,(R Z7293 u88 88),Z2961,Z2961⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,Z5726,Z974,Z974⟩,⟨(R u106 Z2164 106),Z6890,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 Z3257 127),(R Z7637 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4765 u120 120),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1247,Z6038,Z1247,Z1247⟩,⟨Z2347,(R Z7048 u82 82),Z2347,Z2347⟩,Z3553⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4953 u76 76),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1510,(R Z6370 u88 88),Z1510,Z1510⟩,⟨(R u113 Z2635 113),(R Z7185 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3806⟩,⟨⟨(R u79 Z744 79),Z5241,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6707,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u63 Z3037 63),(R Z7337 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4538,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R Z5825 u120 120),Z990,Z990⟩,⟨(R u106 Z2180 106),(R Z6913 u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3297 127),(R Z7666 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4808,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1333 90),(R Z6102 u82 82),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7089 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3595⟩,⟨⟨Z581,(R Z5031 u76 76),Z581,Z581⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6458 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2699 u100 100) u114 114) u120 120),(R (R Z7228 u82 82) u92 92),(R (R (R Z2699 u100 100) u114 114) u120 120),(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,Z3864⟩,⟨⟨(R u15 Z763 15),(R Z5289 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1955 102),(R Z6748 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3091,(R Z7426 u92 92),Z3091,Z3091⟩,Z4160⟩⟩,⟨⟨⟨Z141,Z4688,Z141,Z141⟩,⟨(R u86 Z1110 86),(R Z5857 u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2217,(R Z6977 u92 92),Z2217,Z2217⟩,⟨Z3417,Z7743,Z3417,Z3417⟩⟩,⟨⟨(R u40 Z368 40),Z4855,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R Z1390 u92 92),(R Z6182 u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2504 u104 104),Z7123,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3651⟩,⟨⟨(R u79 Z658 79),Z5062,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6554,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2912,(R Z7262 u82 82),Z2912,Z2912⟩,Z3922⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5443,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,Z6785,Z1990,Z1990⟩,⟨(R Z3122 u92 92),(R Z7500 u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4362,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z952,Z5628,Z952,Z952⟩,⟨(R Z2107 u42 42),Z6851,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3237 63),(R Z7538 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4743 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1188,Z5994,Z1188,Z1188⟩,⟨(R u106 Z2271 106),Z7031,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3496,Z7812,Z3496,Z3496⟩⟩,⟨⟨(R u65 Z452 65),(R Z4908 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,Z6310,Z1471,Z1471⟩,⟨(R u49 Z2550 49),Z7160,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3747⟩,⟨⟨Z720,(R (R Z5191 u120 120) u126 126),Z720,Z720⟩,⟨(R Z1814 u100 100),Z6655,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2987 u26 26),(R Z7307 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4472,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,Z5730,Z978,Z978⟩,⟨(R u106 Z2168 106),Z6895,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3263 127),(R Z7643 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4772,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1260 u26 26),Z6062,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2358,(R Z7054 u88 88),Z2358,Z2358⟩,Z3560⟩,⟨⟨(R u15 Z517 15),(R Z4964 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u86 Z1528 86),(R Z6390 u88 88),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2658,(R Z7196 u82 82),Z2658,Z2658⟩,Z3829⟩,⟨⟨(R u79 Z748 79),Z5247,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6721,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u127 Z3051 127),Z7343,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4548,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5829 u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2184 106),Z6940,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3318,(R Z7679 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z335 79),(R Z4812 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z6130,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7102,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3614⟩,⟨⟨Z588,(R Z5042 u76 76),Z588,Z588⟩,⟨Z1627,(R Z6483 u92 92),Z1627,Z1627⟩,⟨Z2806,(R (R Z7233 u82 82) u92 92),Z2806,Z2806⟩,Z3874⟩,⟨⟨(R u15 Z767 15),(R Z5300 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z6754 u82 82),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z3097,Z7448,Z3097,Z3097⟩,Z4172⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4698 u120 120),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5866 u120 120),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2237,Z6996,Z2237,Z2237⟩,⟨Z3434,Z7762,Z3434,Z3434⟩⟩,⟨⟨(R Z401 u104 104),Z4877,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1400,(R Z6195 u82 82),Z1400,Z1400⟩,⟨(R u49 Z2511 49),Z7132,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3665⟩,⟨⟨Z671,Z5090,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6566,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2921 49),(R Z7268 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3980⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5461 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),(R Z6796 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3127 63),(R (R Z7504 u88 88) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4242 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z965,Z5645,Z965,Z965⟩,⟨(R u106 Z2113 106),Z6875,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3247 63),(R Z7557 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4749 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1192,Z6011,Z1192,Z1192⟩,⟨Z2295,(R Z7038 u82 82),Z2295,Z2295⟩,⟨Z3505,Z7839,Z3505,Z3505⟩⟩,⟨⟨Z470,(R Z4922 u76 76),Z470,Z470⟩,⟨Z1494,(R Z6350 u88 88),Z1494,Z1494⟩,⟨(R u49 Z2610 49),Z7167,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3759⟩,⟨⟨(R u15 Z730 15),Z5214,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1822 36),Z6671,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7311 u88 88),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4500,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5744 u120 120),Z982,Z982⟩,⟨(R u106 Z2172 106),Z6900,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3267 63),(R Z7652 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4780,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u90 Z1267 90),Z6071,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 Z2375 106),(R Z7070 u92 92),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3578⟩,⟨⟨(R u79 Z550 79),(R (R Z4988 u76 76) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1540 86),(R Z6402 u92 92),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u36 Z2666 36),(R (R Z7205 u82 82) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3847⟩,⟨⟨(R u79 Z754 79),Z5260,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),Z6730,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3062 127),Z7359,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4636,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1037,Z5833,Z1037,Z1037⟩,⟨(R u106 Z2188 106),(R Z6949 u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3326,Z7688,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z344 79),Z4836,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,Z6147,Z1343,Z1343⟩,⟨Z2454,(R Z7109 u92 92),Z2454,Z2454⟩,Z3619⟩,⟨⟨(R u15 Z622 15),(R Z5047 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1631,Z6534,Z1631,Z1631⟩,⟨(R u63 Z2826 63),(R Z7245 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3880⟩,⟨⟨(R u79 Z788 79),Z5305,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z6759 u82 82),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨Z3108,Z7462,Z3108,Z3108⟩,(R Z4180 u120 120)⟩⟩,⟨⟨⟨Z179,(R Z4712 u120 120),Z179,Z179⟩,⟨Z1136,(R (R Z5870 u120 120) u126 126),Z1136,Z1136⟩,⟨Z2242,Z7005,Z2242,Z2242⟩,⟨Z3454,Z7775,Z3454,Z3454⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4881,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1404,(R Z6209 u82 82),Z1404,Z1404⟩,⟨(R u49 Z2518 49),Z7137,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3697⟩,⟨⟨Z688,Z5116,Z688,Z688⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6590,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2940 113),(R Z7280 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3992⟩,⟨⟨(R Z888 u26 26),(R Z5496 u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z6818 u92 92),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u127 Z3166 127),(R (R Z7509 u88 88) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z5660 u120 120),Z970,Z970⟩,⟨Z2121,Z6885,Z2121,Z2121⟩,⟨(R u127 Z3251 127),(R Z7567 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4756,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1202,Z6026,Z1202,Z1202⟩,⟨Z2342,(R Z7043 u82 82),Z2342,Z2342⟩,Z3524⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4931 u76 76),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1499,(R Z6359 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2624 113),(R (R Z7176 u82 82) u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3764⟩,⟨⟨(R u15 Z739 15),Z5220,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1827 36),Z6686,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7332 u92 92),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R Z5750 u120 120),Z986,Z986⟩,⟨(R u106 Z2176 106),(R Z6908 u82 82),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3271 63),(R Z7657 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4800,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,Z6087,Z1287,Z1287⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z7084 u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3589⟩,⟨⟨(R u79 Z557 79),(R Z5008 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6430,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R Z7212 u82 82) u88 88),(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,Z3858⟩,⟨⟨(R u15 Z759 15),Z5266,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1899 102),Z6737,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3084,(R (R Z7399 u88 88) u92 92),Z3084,Z3084⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4676,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),Z5853,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2203,(R Z6972 u92 92),Z2203,Z2203⟩,⟨Z3376,Z7735,Z3376,Z3376⟩⟩,⟨⟨(R u40 Z357 40),(R Z4848 u126 126),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1366,Z6167,Z1366,Z1366⟩,⟨Z2499,(R Z7117 u92 92),Z2499,Z2499⟩,Z3639⟩,⟨⟨(R u79 Z646 79),(R (R Z5054 u76 76) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6546,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z7257 u82 82),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,Z3885⟩,⟨⟨(R Z810 u76 76),(R (R Z5311 u120 120) u126 126),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u40 Z1980 40),(R Z6767 u92 92),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3118,Z7483,Z3118,Z3118⟩,Z4194⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4724 u120 120),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1154,(R Z5962 u82 82),Z1154,Z1154⟩,⟨(R u36 Z2250 36),Z7012,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3463,Z7793,Z3463,Z3463⟩⟩,⟨⟨(R u1 Z414 1),Z4894,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,(R Z6222 u82 82),Z1414,Z1414⟩,⟨(R u113 Z2533 113),Z7142,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3706⟩,⟨⟨Z692,(R Z5145 u120 120),Z692,Z692⟩,⟨(R u36 Z1774 36),Z6607,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2952 113),(R Z7286 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4018⟩,⟨⟨Z938,(R Z5506 u120 120),Z938,Z938⟩,⟨(R u40 Z2040 40),(R Z6825 u92 92),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3196,(R Z7522 u88 88),Z3196,Z3196⟩,Z4338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4356,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z949,Z5604,Z949,Z949⟩,⟨Z2083,Z6839,Z2083,Z2083⟩,⟨(R Z3203 u54 54),(R Z7533 u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4736 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1180 u88 88),Z5986,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2261,Z7026,Z2261,Z2261⟩,⟨Z3491,Z7807,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z441 65),(R Z4900 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,(R Z6246 u92 92),Z1464,Z1464⟩,⟨(R u49 Z2544 49),Z7149,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3742⟩,⟨⟨Z710,Z5178,Z710,Z710⟩,⟨Z1811,Z6618,Z1811,Z1811⟩,⟨Z2965,(R Z7295 u92 92),Z2965,Z2965⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4466 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z5727,Z975,Z975⟩,⟨(R u106 Z2165 106),Z6891,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3259 127),(R Z7638 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4767 u126 126),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1256 u26 26),Z6043,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2348,(R Z7049 u82 82),Z2348,Z2348⟩,Z3555⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4955 u76 76),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1516,(R Z6378 u88 88),Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3823⟩,⟨⟨(R u79 Z745 79),Z5243,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1834 36),Z6713,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z3045 127),(R Z7338 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4540,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,Z5826,Z1006,Z1006⟩,⟨(R u106 Z2181 106),(R Z6914 u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3300 127),(R Z7674 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4809,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z6114 u88 88),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7090 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3596⟩,⟨⟨Z585,(R Z5032 u76 76),Z585,Z585⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6474 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2717 49),(R (R Z7229 u82 82) u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3866⟩,⟨⟨(R u15 Z764 15),Z5290,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R (R Z6750 u82 82) u88 88),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z3094,(R Z7429 u92 92),Z3094,Z3094⟩,Z4166⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4692 u126 126),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5858,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2223,(R Z6978 u92 92),Z2223,Z2223⟩,⟨Z3418,Z7754,Z3418,Z3418⟩⟩,⟨⟨(R u40 Z369 40),(R Z4856 u120 120),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1392 u92 92),(R (R Z6186 u82 82) u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2505 u104 104),Z7124,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3652⟩,⟨⟨(R u79 Z659 79),Z5065,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6555,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2914 49),(R Z7264 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3954⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5451 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,(R Z6793 u88 88),Z2016,Z2016⟩,⟨(R Z3123 u92 92),(R (R Z7501 u88 88) u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4366 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,(R Z5629 u120 120),Z960,Z960⟩,⟨(R Z2108 u42 42),Z6853,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3239 63),(R Z7545 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4746 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1189,Z5998,Z1189,Z1189⟩,⟨Z2274,Z7033,Z2274,Z2274⟩,⟨Z3498,Z7814,Z3498,Z3498⟩⟩,⟨⟨Z455,(R Z4910 u76 76),Z455,Z455⟩,⟨Z1478,Z6314,Z1478,Z1478⟩,⟨(R u49 Z2551 49),Z7162,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3749⟩,⟨⟨Z721,Z5209,Z721,Z721⟩,⟨(R Z1815 u100 100),Z6659,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7308 u88 88) u92 92),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4484,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,Z5738,Z979,Z979⟩,⟨(R u106 Z2169 106),Z6896,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3264,(R Z7647 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u86 Z285 86),Z4773,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1262 90),Z6063,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2364,Z7060,Z2364,Z2364⟩,Z3561⟩,⟨⟨(R u15 Z518 15),(R Z4980 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z6391 u88 88),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u36 Z2661 36),(R (R Z7202 u82 82) u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3830⟩,⟨⟨(R u79 Z749 79),Z5250,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1838 36),Z6723,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z3056 127),Z7345,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4550 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5830,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2185 106),Z6945,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3320,(R Z7681 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z340 79),Z4827,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6134,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7103,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3615⟩,⟨⟨Z590,(R Z5043 u76 76),Z590,Z590⟩,⟨Z1628,(R Z6490 u92 92),Z1628,Z1628⟩,⟨(R u63 Z2814 63),(R (R Z7234 u82 82) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3875⟩,⟨⟨(R u15 Z768 15),Z5301,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z6755 u82 82),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨Z3099,Z7449,Z3099,Z3099⟩,Z4174⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4704,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1129,(R (R Z5867 u120 120) u126 126),Z1129,Z1129⟩,⟨Z2238,Z6998,Z2238,Z2238⟩,⟨Z3437,Z7767,Z3437,Z3437⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4878,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1401,(R Z6197 u82 82),Z1401,Z1401⟩,⟨(R u49 Z2512 49),Z7133,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3666⟩,⟨⟨Z676,Z5091,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6567,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2926 49),(R Z7269 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3982⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5462,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2028 u104 104),(R Z6801 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3128 63),(R (R Z7506 u88 88) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4250 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4440,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R Z5647 u120 120),Z966,Z966⟩,⟨(R u106 Z2115 106),Z6878,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3248 127),(R Z7558 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z244,(R (R Z4750 u76 76) u126 126),Z244,Z244⟩,⟨Z1199,Z6014,Z1199,Z1199⟩,⟨Z2300,(R (R Z7039 u82 82) u88 88),Z2300,Z2300⟩,⟨Z3517,Z7841,Z3517,Z3517⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4924 u76 76),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1495,(R (R Z6353 u88 88) u92 92),Z1495,Z1495⟩,⟨(R u113 Z2621 113),Z7169,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3760⟩,⟨⟨(R u15 Z732 15),Z5216,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6674,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u106 Z2994 106),(R Z7315 u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4508,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,Z5745,Z983,Z983⟩,⟨(R u106 Z2173 106),(R (R Z6903 u82 82) u88 88),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u63 Z3268 63),(R Z7654 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4781 u120 120),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u90 Z1268 90),Z6079,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2376 102),Z7074,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3579⟩,⟨⟨(R u79 Z551 79),(R Z4989 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6406,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u36 Z2667 36),(R (R Z7206 u82 82) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3848⟩,⟨⟨(R u79 Z755 79),Z5262,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R Z6731 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3063 127),Z7365,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4638 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),(R Z5834 u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,(R Z6950 u88 88),Z2189,Z2189⟩,⟨Z3357,Z7692,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z346 79),Z4838,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1356,Z6150,Z1356,Z1356⟩,⟨(R u40 Z2465 40),(R Z7110 u92 92),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3620⟩,⟨⟨(R u15 Z632 15),(R Z5049 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6535,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u127 Z2849 127),(R Z7248 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩,⟨⟨(R u79 Z792 79),(R Z5307 u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6760 u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z3109,Z7463,Z3109,Z3109⟩,Z4184⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4716,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1142,Z5915,Z1142,Z1142⟩,⟨(R u36 Z2247 36),Z7008,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3456,Z7786,Z3456,Z3456⟩⟩,⟨⟨Z406,Z4889,Z406,Z406⟩,⟨Z1411,(R Z6210 u82 82),Z1411,Z1411⟩,⟨(R u49 Z2524 49),Z7139,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3701⟩,⟨⟨Z689,Z5125,Z689,Z689⟩,⟨Z1765,Z6591,Z1765,Z1765⟩,⟨(R u113 Z2943 113),(R Z7282 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4000⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5501,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z6819 u92 92),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R (R Z3175 u117 117) u126 126),(R (R Z7511 u88 88) u92 92),(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z5681,Z971,Z971⟩,⟨Z2122,Z6886,Z2122,Z2122⟩,⟨(R u127 Z3252 127),Z7592,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4757,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1203 u22 22),Z6027,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2343,(R Z7044 u82 82),Z2343,Z2343⟩,Z3536⟩,⟨⟨(R u90 Z491 90),(R Z4933 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1500,(R Z6362 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2632 113),(R Z7177 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3765⟩,⟨⟨(R u15 Z741 15),(R Z5221 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1828 36),Z6687,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z3018,(R Z7333 u92 92),Z3018,Z3018⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4532,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z987,(R (R Z5751 u120 120) u126 126),Z987,Z987⟩,⟨(R u106 Z2177 106),(R Z6909 u82 82),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3273 63),(R Z7659 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4801,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1320 90),Z6090,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u102 Z2389 102),(R Z7085 u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3591⟩,⟨⟨Z568,(R (R Z5009 u76 76) u120 120),Z568,Z568⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6450 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2695 u114 114) u120 120),(R (R Z7214 u82 82) u88 88),(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩,Z3860⟩,⟨⟨(R u15 Z760 15),(R Z5267 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),Z6738,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3085,(R Z7400 u88 88),Z3085,Z3085⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4678,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),(R Z5854 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2204,(R Z6973 u92 92),Z2204,Z2204⟩,⟨Z3378,Z7736,Z3378,Z3378⟩⟩,⟨⟨Z359,Z4851,Z359,Z359⟩,⟨Z1381,(R Z6170 u82 82),Z1381,Z1381⟩,⟨(R Z2501 u104 104),Z7119,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3641⟩,⟨⟨(R u79 Z647 79),(R (R Z5056 u76 76) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1659,Z6547,Z1659,Z1659⟩,⟨(R u40 Z2865 40),(R Z7259 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3886⟩,⟨⟨Z811,Z5431,Z811,Z811⟩,⟨(R u40 Z1981 40),Z6776,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R Z3119 u92 92),(R Z7490 u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4202⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4728 u120 120) u126 126),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1168,Z5970,Z1168,Z1168⟩,⟨(R u36 Z2251 36),Z7015,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3465,Z7795,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z415 1),Z4896,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1415 u26 26),(R Z6223 u82 82),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2537 113),Z7144,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3716⟩,⟨⟨Z693,Z5146,Z693,Z693⟩,⟨Z1791,Z6609,Z1791,Z1791⟩,⟨(R u113 Z2953 113),(R Z7287 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4020⟩,⟨⟨Z939,(R (R Z5507 u120 120) u126 126),Z939,Z939⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z6826 u92 92),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R Z3198 u54 54),(R Z7526 u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4358 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z950,(R Z5605 u120 120),Z950,Z950⟩,⟨(R Z2104 u42 42),Z6843,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3233 63),(R Z7534 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4738 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,Z5990,Z1181,Z1181⟩,⟨(R u36 Z2262 36),Z7027,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3493,Z7808,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z447 65),(R Z4901 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1469,Z6254,Z1469,Z1469⟩,⟨(R u49 Z2545 49),Z7151,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3745⟩,⟨⟨Z716,(R Z5184 u120 120),Z716,Z716⟩,⟨(R Z1812 u100 100),Z6627,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2966,Z7296,Z2966,Z2966⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4468 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,Z5728,Z976,Z976⟩,⟨(R u106 Z2166 106),Z6892,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3260 127),(R Z7639 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4769,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1257 u26 26),(R Z6046 u88 88),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2351,(R Z7050 u82 82),Z2351,Z2351⟩,Z3557⟩,⟨⟨Z512,(R Z4962 u76 76),Z512,Z512⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6382 u88 88),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2645,(R (R Z7190 u82 82) u92 92),Z2645,Z2645⟩,Z3826⟩,⟨⟨(R u79 Z746 79),(R Z5244 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z6714 u82 82),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u127 Z3049 127),(R Z7339 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4542 u120 120),Z88,Z88⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z5827 u126 126),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2182 106),(R Z6916 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3316 u120 120) u126 126),(R Z7677 u92 92),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4810 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z6122 u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7091 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3603⟩,⟨⟨Z586,(R (R Z5033 u76 76) u120 120),Z586,Z586⟩,⟨Z1606,(R Z6475 u92 92),Z1606,Z1606⟩,⟨(R u49 Z2719 49),(R (R Z7230 u82 82) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3868⟩,⟨⟨(R u15 Z765 15),(R Z5291 u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1957 102),(R (R Z6752 u82 82) u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3095,(R Z7430 u92 92),Z3095,Z3095⟩,Z4168⟩⟩,⟨⟨⟨Z158,Z4694,Z158,Z158⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5863 u120 120),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2230,(R Z6981 u92 92),Z2230,Z2230⟩,⟨Z3420,Z7759,Z3420,Z3420⟩⟩,⟨⟨(R u40 Z372 40),Z4857,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1393,(R Z6190 u82 82),Z1393,Z1393⟩,⟨(R u49 Z2509 49),Z7128,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3661⟩,⟨⟨(R u79 Z660 79),(R Z5070 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2917 49),(R Z7266 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3958⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5458,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2024 u104 104),(R (R Z6794 u88 88) u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3124,(R (R Z7502 u88 88) u92 92),Z3124,Z3124⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4368 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,Z5630,Z961,Z961⟩,⟨(R u106 Z2110 106),Z6859,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3242 63),(R Z7552 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4747 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z6006,Z1190,Z1190⟩,⟨(R u106 Z2280 106),Z7035,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3500,Z7816,Z3500,Z3500⟩⟩,⟨⟨Z459,(R Z4917 u76 76),Z459,Z459⟩,⟨Z1490,Z6330,Z1490,Z1490⟩,⟨(R u49 Z2595 49),Z7163,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3756⟩,⟨⟨Z722,Z5210,Z722,Z722⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6663,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7309 u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4492,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R Z5740 u120 120),Z980,Z980⟩,⟨(R u106 Z2170 106),Z6897,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3265 63),(R Z7649 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u86 Z287 86),Z4776,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1264 90),Z6066,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z7063,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3572⟩,⟨⟨(R u15 Z519 15),(R Z4983 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1534 86),(R Z6398 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u36 Z2664 36),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3832⟩,⟨⟨(R u79 Z751 79),(R Z5255 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1842 36),Z6725,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u127 Z3057 127),Z7349,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4120 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4552 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z5831 u126 126),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2186 106),(R (R Z6947 u88 88) u92 92),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3323,(R Z7682 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z341 79),Z4834,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z6137,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7107 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3616⟩,⟨⟨Z618,(R (R Z5044 u76 76) u120 120),Z618,Z618⟩,⟨Z1629,Z6494,Z1629,Z1629⟩,⟨(R u63 Z2815 63),(R (R Z7235 u82 82) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3878⟩,⟨⟨(R u79 Z786 79),Z5303,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1968 102),(R Z6756 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3100,Z7450,Z3100,Z3100⟩,Z4176⟩⟩,⟨⟨⟨Z162,(R Z4708 u126 126),Z162,Z162⟩,⟨Z1130,(R Z5868 u126 126),Z1130,Z1130⟩,⟨Z2240,Z7003,Z2240,Z2240⟩,⟨Z3451,Z7770,Z3451,Z3451⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4879,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1402,(R Z6198 u82 82),Z1402,Z1402⟩,⟨(R u49 Z2514 49),Z7134,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3668⟩,⟨⟨Z677,(R Z5099 u120 120),Z677,Z677⟩,⟨Z1712,Z6582,Z1712,Z1712⟩,⟨(R u49 Z2930 49),(R Z7278 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3983⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5463 u126 126),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2029,(R Z6802 u88 88),Z2029,Z2029⟩,⟨(R u127 Z3162 127),(R (R Z7507 u88 88) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4450,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z5648,Z967,Z967⟩,⟨(R u106 Z2116 106),Z6880,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3249 127),(R Z7560 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z247,Z4751,Z247,Z247⟩,⟨Z1200,Z6018,Z1200,Z1200⟩,⟨Z2318,(R (R Z7041 u82 82) u92 92),Z2318,Z2318⟩,⟨Z3519,Z7850,Z3519,Z3519⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4926 u76 76),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1496,(R (R Z6354 u88 88) u92 92),Z1496,Z1496⟩,⟨(R u113 Z2622 113),Z7171,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3762⟩,⟨⟨(R u15 Z734 15),Z5218,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6675,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u90 Z2995 90),(R Z7316 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4510 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,(R Z5747 u120 120),Z984,Z984⟩,⟨(R u106 Z2174 106),(R (R Z6905 u82 82) u92 92),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u63 Z3269 63),(R Z7655 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4782,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u90 Z1271 90),Z6082,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z7077,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3582⟩,⟨⟨(R u79 Z555 79),(R Z5000 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6410,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2669,(R (R Z7210 u82 82) u88 88),Z2669,Z2669⟩,Z3849⟩,⟨⟨(R u79 Z757 79),Z5264,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),(R Z6734 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3071,Z7372,Z3071,Z3071⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4640 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),(R Z5835 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2192,(R Z6954 u88 88),Z2192,Z2192⟩,⟨Z3372,Z7694,Z3372,Z3372⟩⟩,⟨⟨Z353,Z4845,Z353,Z353⟩,⟨Z1357,Z6151,Z1357,Z1357⟩,⟨Z2477,(R Z7113 u92 92),Z2477,Z2477⟩,Z3632⟩,⟨⟨(R u15 Z633 15),(R (R Z5051 u76 76) u120 120),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6538,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u127 Z2850 127),(R Z7252 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3882⟩,⟨⟨(R u79 Z793 79),Z5308,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,(R Z6761 u82 82),Z1977,Z1977⟩,⟨Z3111,Z7465,Z3111,Z3111⟩,(R Z4186 u126 126)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4718 u126 126),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1148,Z5954,Z1148,Z1148⟩,⟨Z2248,Z7010,Z2248,Z2248⟩,⟨Z3458,Z7787,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z408 1),Z4890,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,(R Z6214 u82 82),Z1412,Z1412⟩,⟨(R u113 Z2531 113),Z7140,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3703⟩,⟨⟨Z690,(R Z5135 u120 120),Z690,Z690⟩,⟨(R u36 Z1770 36),Z6598,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2946 113),(R Z7283 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4006⟩,⟨⟨Z917,(R Z5503 u120 120),Z917,Z917⟩,⟨(R u40 Z2038 40),(R Z6820 u92 92),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3183,(R Z7517 u88 88),Z3183,Z3183⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4458 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z5700,Z972,Z972⟩,⟨Z2135,(R Z6887 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3253 127),(R Z7633 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4763,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1205 u22 22),Z6031,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2344,(R Z7045 u82 82),Z2344,Z2344⟩,Z3540⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R Z4934 u76 76) u120 120),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1503,(R Z6363 u88 88),Z1503,Z1503⟩,⟨(R u113 Z2633 113),(R Z7178 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3774⟩,⟨⟨(R u79 Z742 79),Z5236,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z6699,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u63 Z3024 63),(R Z7334 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4534,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,Z5823,Z988,Z988⟩,⟨(R u106 Z2178 106),(R Z6911 u82 82),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3274 63),(R Z7662 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4802,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1321 90),Z6091,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7086 u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3593⟩,⟨⟨Z579,(R Z5010 u76 76),Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6454 u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2696 u100 100) u114 114) u120 120),(R (R Z7215 u82 82) u92 92),(R (R (R Z2696 u100 100) u114 114) u120 120),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,Z3861⟩,⟨⟨(R u15 Z761 15),Z5286,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1906 102),Z6740,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3086,(R Z7401 u88 88),Z3086,Z3086⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4680,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,Z5855,Z1063,Z1063⟩,⟨Z2212,(R Z6974 u92 92),Z2212,Z2212⟩,⟨Z3380,Z7738,Z3380,Z3380⟩⟩,⟨⟨Z365,Z4853,Z365,Z365⟩,⟨(R Z1388 u92 92),(R Z6174 u82 82),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2502 u104 104),Z7120,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3642⟩,⟨⟨(R u79 Z656 79),Z5058,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u40 Z2878 40),(R Z7260 u82 82),(R u40 Z2878 40),(R u40 Z2878 40)⟩,Z3902⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5432,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1983 40),(R Z6779 u88 88),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z3120 u92 92),(R Z7492 u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4206⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4732 u126 126),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R Z5974 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2252,Z7022,Z2252,Z2252⟩,⟨Z3467,Z7803,Z3467,Z3467⟩⟩,⟨⟨(R u1 Z424 1),(R Z4897 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1418 u26 26),(R Z6230 u82 82),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2538 113),Z7146,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3719⟩,⟨⟨Z694,Z5167,Z694,Z694⟩,⟨Z1808,Z6610,Z1808,Z1808⟩,⟨(R u113 Z2956 113),(R Z7289 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4028⟩,⟨⟨Z940,Z5587,Z940,Z940⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6829,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R Z3199 u54 54),(R Z7527 u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩,Z4350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22685 ok22685)
