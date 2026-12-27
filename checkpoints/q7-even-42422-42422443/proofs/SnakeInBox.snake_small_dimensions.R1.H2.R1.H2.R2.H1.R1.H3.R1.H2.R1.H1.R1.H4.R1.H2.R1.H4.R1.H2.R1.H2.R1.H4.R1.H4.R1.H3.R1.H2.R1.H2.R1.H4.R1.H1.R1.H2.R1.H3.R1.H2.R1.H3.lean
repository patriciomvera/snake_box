import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s26088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877532305375248) (lf 57349) (lf 57349)) (node (lf 15369314469) (lf 1080959575597105180) (lf 15369314469) (lf 15369314469)) (node (lf 5704818709) (lf 15570821224) (lf 5704818709) (lf 5704818709)) (node (lf 1117027414004498644) (lf 891820483057057848) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9740061023700435124228) (lf 107214598045750) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142112669538808283150) (lf 1080959575597252654) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9224371956933029609626) (lf 1062977068226936936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105473)) (node (node (lf 10035389081661512712200) (lf 9150269686876188377104) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 516151) (lf 9150666041026793046100) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 8707601874500905631764) (lf 1892455) (lf 1892455)) (lf 3326247)) (node (node (lf 720660063086346376) (lf 83571205439512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15906463941) (lf 105013293219860) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 11409162282) (lf 1957999) (lf 1957999)) (lf 3178845))) (node (node (node (lf 1335431) (lf 89620398735384) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 1080983764853276700) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1098999269653364932) (lf 1099000916571226162) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 8707908145663846449220) (lf 2039929) (lf 2039929))) (node (node (lf 1138699) (lf 113260637044800) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 100059853570102) (lf 16308953267) (lf 16308953267)) (node (lf 1827031) (lf 120955406614536) (lf 1827031) (lf 1827031)) (lf 3227907)) (node (node (lf 10134659219) (lf 9150341744470226436112) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 860280996443275272) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 7748434233061047418900) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178809)) (node (node (lf 10478164982626875817996) (lf 819738699360550936) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 44535523139655) (lf 1004410480049553444) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 129754318340146) (lf 1974385) (lf 1974385)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 13086752796) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786378424328) (lf 1116985074618155048) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 135804116164759) (lf 1098986074036666436) (lf 135804116164759) (lf 135804116164759)) (lf 8255332443)) (node (node (lf 15944059559947) (lf 1080977171206242382) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772796967) (lf 1116992771468492854) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 7231862344203410636812) (lf 1876163) (lf 1876163)) (lf 3293453)) (node (node (lf 10182981046451145187332) (lf 9150404794865009737744) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12027736550504384708614) (lf 1098983321566609416) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803241) (lf 111061680865316) (lf 136905372803241) (lf 136905372803241)) (lf 3178821)) (node (node (lf 1826959) (lf 7822347312344609701912) (lf 1826959) (lf 1826959)) (node (lf 7583965201) (lf 1004413778718703654) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541480) (lf 127556503011396) (lf 140753663541480) (lf 140753663541480)) (lf 3309941))) (node (node (node (lf 4765048839) (lf 1080956277062393896) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 8855401018067335692328) (lf 11745452171) (lf 11745452171)) (node (lf 1549304248285167640) (lf 1062972121162809418) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 974959)) (node (node (lf 9731956871) (lf 1117012567442522202) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 131949717749824) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 891789696731381772) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 12282175639) (lf 8043735258429244735504) (lf 12282175639) (lf 12282175639)) (node (lf 15570878600) (lf 122604942393356) (lf 15570878600) (lf 15570878600)) (node (lf 16846250155) (lf 8707745998485074772004) (lf 16846250155) (lf 16846250155)) (lf 3342667)) (node (node (lf 303139) (lf 1116976278794076184) (lf 303139) (lf 303139)) (node (lf 8929206032956583854226) (lf 12819251250) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 129756465823826) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939293760)))) (node (node (node (node (lf 548869) (lf 1080971122617221136) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 1116992771199516700) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672045589) (lf 15839518828) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896951) (lf 1062958370958917688) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731907719) (lf 1080963977066709046) (lf 9731907719) (lf 9731907719)) (node (lf 96218744414351) (lf 8855364992568851546158) (lf 96218744414351) (lf 96218744414351)) (node (lf 8389369947) (lf 76974940848136) (lf 8389369947) (lf 8389369947)) (lf 8658067521)) (node (node (lf 720655664502898824) (lf 79169132396560) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1441187619047669792) (lf 9150566962934502342742) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 6912794663) (lf 765693304271880212) (lf 6912794663) (lf 6912794663)) (lf 3309867)) (node (node (lf 87971199090824) (lf 7600815246673852039192) (lf 87971199090824) (lf 87971199090824)) (node (lf 15906463885) (lf 1062954525352886292) (lf 15906463885) (lf 15906463885)) (node (lf 7449927727) (lf 8707664936990316838954) (lf 7449927727) (lf 7449927727)) (lf 3473761))) (node (node (node (lf 1597587) (lf 963859940656201752) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 7822203205952626606120) (lf 1384489) (lf 1384489)) (node (lf 1098999269653250196) (lf 122610311200824) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121131065)) (node (node (lf 2885902347) (lf 117660831105088) (lf 2885902347) (lf 2885902347)) (node (lf 1466533) (lf 954863182198341686) (lf 1466533) (lf 1466533)) (node (lf 843877) (lf 882780298319167496) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 12013723795) (lf 783705504295010320) (lf 12013723795) (lf 12013723795)) (node (lf 11953940565910645915652) (lf 1004400582565707784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860028456) (lf 1062930883168108564) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359035)) (node (node (lf 1319067) (lf 8855256894083166552088) (lf 1319067) (lf 1319067)) (node (lf 12322920481182758518798) (lf 945860936114782244) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129722695761) (lf 13556596792) (lf 62129722695761) (lf 62129722695761)) (lf 3244397))) (node (node (node (lf 10000375941) (lf 131954482479132) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 1116985074618204200) (lf 128104447385737) (lf 128104447385737)) (node (lf 1108007568553853078) (lf 108864469598278) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846250203)) (node (node (lf 9731940491) (lf 963886881576763476) (lf 9731940491) (lf 9731940491)) (node (lf 65424633159703) (lf 1080980466318344250) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892547) (lf 7748371178268217606156) (lf 1892547) (lf 1892547)) (lf 3457297)) (node (node (lf 10268876933) (lf 954842291477413904) (lf 10268876933) (lf 10268876933)) (node (lf 15503909063) (lf 860280996711710732) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 127554355527716) (lf 1925227) (lf 1925227)) (lf 3293509)) (node (node (lf 2214830097) (lf 7896161310237346398232) (lf 2214830097) (lf 2214830097)) (node (lf 102158438002440724053245970) (lf 1044957720237375526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255348851) (lf 129755660517446) (lf 8255348851) (lf 8255348851)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 95668450885678) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981793255562) (lf 9150566937645734903848) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133398212635) (lf 120959097602128) (lf 51133398212635) (lf 51133398212635)) (lf 2105583)) (node (node (lf 13892706443) (lf 131954482577520) (lf 13892706443) (lf 13892706443)) (node (lf 35737953443865) (lf 9150539936938691559502) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852564517) (lf 1044912086343680012) (lf 7852564517) (lf 7852564517)) (lf 3473695)) (node (node (lf 12282159239) (lf 9150548910053085855760) (lf 12282159239) (lf 12282159239)) (node (lf 50033081278475) (lf 1099000914021089292) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930667) (lf 97867675353126) (lf 68727060930667) (lf 68727060930667)) (lf 3539279)) (node (node (lf 1351843) (lf 927833887449874460) (lf 1351843) (lf 1351843)) (node (lf 5704933445) (lf 13154902084) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867093) (lf 134155183489116) (lf 68727597867093) (lf 68727597867093)) (lf 107212047613968)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212048400400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 1080977167783411740) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510330785941) (lf 1004410480989077554) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130791) (lf 1098989367538040888) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731907717) (lf 10939269178) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664260750) (lf 9150539919346505515054) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389369941) (lf 7231790284410349322248) (lf 8389369941) (lf 8389369941)) (lf 1056881)) (node (node (lf 87970662154376) (lf 6715371526736136437776) (lf 87970662154376) (lf 87970662154376)) (node (lf 565315) (lf 1080983765658763354) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 107762072190996) (lf 15638257831) (lf 15638257831)) (lf 3522863)) (node (node (lf 6107389979) (lf 9150341748868272947224) (lf 6107389979) (lf 6107389979)) (node (lf 15906611341) (lf 1004396186398179364) (lf 15906611341) (lf 15906611341)) (node (lf 16175194319) (lf 7453367404769078444074) (lf 16175194319) (lf 16175194319)) (lf 3162467))) (node (node (node (lf 2483101701) (lf 1116982327987077144) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 7600878305864728363048) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839151127) (lf 891820491177246788) (lf 5839151127) (lf 5839151127)) (lf 1153058410315284712)) (node (node (lf 11476770955) (lf 131952334995520) (lf 11476770955) (lf 11476770955)) (node (lf 16443138213) (lf 8043708257722201391158) (lf 16443138213) (lf 16443138213)) (node (lf 876647) (lf 81373255860236) (lf 876647) (lf 876647)) (lf 3227913)) (node (node (lf 14161436819) (lf 8043564121643404345360) (lf 14161436819) (lf 14161436819)) (node (lf 1613957) (lf 891817738707189768) (lf 1613957) (lf 1613957)) (node (lf 136904835915945) (lf 9003074038853966594068) (lf 136904835915945) (lf 136904835915945)) (lf 3350935)) (node (node (lf 1826977) (lf 954846689523875864) (lf 1826977) (lf 1826977)) (node (lf 1071978770998051014) (lf 1099000915631702052) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242064) (lf 15570108472) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3375473))) (node (node (node (lf 13221798021) (lf 92369915953192) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 8043708250025619996712) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5839167513) (lf 1062958376529264710) (lf 5839167513) (lf 5839167513)) (lf 70926889558125)) (node (node (lf 1155205) (lf 1080981569252753494) (lf 1155205) (lf 1155205)) (node (lf 135801968320663) (lf 1117005965339246656) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925283) (lf 9395699724) (lf 1925283) (lf 1925283)) (lf 3195157)) (node (node (lf 954846693886673028) (lf 1116971880478670864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15637995717) (lf 105012756152332) (lf 15637995717) (lf 15637995717)) (node (lf 7181262891) (lf 7305712384087305895972) (lf 7181262891) (lf 7181262891)) (lf 3227975)) (node (node (lf 4362346521) (lf 954846692208443416) (lf 4362346521) (lf 4362346521)) (node (lf 118211795902611) (lf 1004400584847409194) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 129755928952906) (lf 7718199347) (lf 7718199347)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 1080959575597105187) (lf 13355901063) (lf 13355901063)) (node (lf 1400973) (lf 1116985074887098408) (lf 1400973) (lf 1400973)) (node (lf 121510733439179) (lf 134153237332048) (lf 121510733439179) (lf 121510733439179)) (lf 2056431)) (node (node (lf 7600842263877932630150) (lf 6198790635077291409424) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308765289750265880) (lf 1080977168588996686) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15638241477) (lf 6567779561946705330196) (lf 15638241477) (lf 15638241477)) (lf 3195173)) (node (node (lf 1253401) (lf 756688302966538264) (lf 1253401) (lf 1253401)) (node (lf 15772278987) (lf 1004396185324437524) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 11140726822) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424599)) (node (node (lf 1351717) (lf 1080956277062172700) (lf 1351717) (lf 1351717)) (node (lf 51132995624981) (lf 13557555274) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250566740) (lf 882803388063350834) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 89619861815312)))) (node (node (node (node (lf 1335429) (lf 783715955561054232) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 1117009263874179100) (lf 127005875314855) (lf 127005875314855)) (node (lf 134705007206597) (lf 122607492530226) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 1098999263142838328) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268844169) (lf 117660831105082) (lf 10268844169) (lf 10268844169)) (node (lf 11289668611578869858322) (lf 8855419035764380090414) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12839492372788973043740) (lf 9127264264) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17249009904)) (node (node (lf 3422724115) (lf 7822176171160722800656) (lf 3422724115) (lf 3422724115)) (node (lf 1614019) (lf 1004384089891045384) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 127553281785876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309875)) (node (node (lf 15944730714125) (lf 8855220865286147522584) (lf 15944730714125) (lf 15944730714125)) (node (lf 129757137682572) (lf 860285396368900132) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040911055) (lf 107764085456946) (lf 16040911055) (lf 16040911055)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 95668450738204) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 819747499480105000) (lf 57728185999397) (lf 57728185999397)) (node (lf 65426780905495) (lf 107764957970500) (lf 65426780905495) (lf 65426780905495)) (lf 140754200477928)) (node (node (lf 13624369291) (lf 136352529055808) (lf 13624369291) (lf 13624369291)) (node (lf 2007189) (lf 9150539923744552026166) (lf 2007189) (lf 2007189)) (node (lf 106994141370981130044981282) (lf 8559955859918876213260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178765)) (node (node (lf 10182728842672787832836) (lf 819734300911386640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1630279) (lf 945860934235734024) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 97867541135396) (lf 16712016101) (lf 16712016101)) (lf 3473729)) (node (node (lf 1237135) (lf 963853888912883736) (lf 1237135) (lf 1237135)) (node (lf 8781650092016033906830) (lf 1004400584578973734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837160) (lf 111063828348996) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3539313))) (node (node (node (lf 1543577607) (lf 963877533915988008) (lf 1543577607) (lf 1543577607)) (node (lf 32438747488267) (lf 7896161319033439420456) (lf 32438747488267) (lf 32438747488267)) (node (lf 991317) (lf 122609103142986) (lf 991317) (lf 991317)) (lf 14020102025499227619420)) (node (node (lf 5301723147) (lf 117658683932758) (lf 5301723147) (lf 5301723147)) (node (lf 1107989974220062870) (lf 1080981565829988416) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7315726437) (lf 127552744914956) (lf 7315726437) (lf 7315726437)) (lf 3326229)) (node (node (lf 5838675991) (lf 8855364976076177129488) (lf 5838675991) (lf 5838675991)) (node (lf 15570878660) (lf 1004411577950584844) (lf 15570878660) (lf 15570878660)) (node (lf 15906726059) (lf 1044925280483213348) (lf 15906726059) (lf 15906726059)) (lf 3162443)) (node (node (lf 532513) (lf 9150566928849641881624) (lf 532513) (lf 532513)) (node (lf 133605361344659) (lf 105014769614890) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662515) (lf 15570108496) (lf 16443662515) (lf 16443662515)) (lf 3383707))) (node (node (node (lf 22541129293829) (lf 1116999921649516590) (lf 22541129293829) (lf 22541129293829)) (node (lf 15906152589) (lf 1080959575597203502) (lf 15906152589) (lf 15906152589)) (node (lf 120410684874907) (lf 1098993770618060882) (lf 120410684874907) (lf 120410684874907)) (lf 2023615)) (node (node (lf 44531361882121) (lf 7822104113566684741648) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751532957909018) (lf 9150548947436481200212) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906676901) (lf 7453223277486374420500) (lf 15906676901) (lf 15906676901)) (lf 3326245)) (node (node (lf 3825410057) (lf 954846689523630104) (lf 3825410057) (lf 3825410057)) (node (lf 15772246155) (lf 105013293023252) (lf 15772246155) (lf 15772246155)) (node (lf 1941739) (lf 134151559610406) (lf 1941739) (lf 1941739)) (lf 3391835)) (node (node (lf 10773348921001831055364) (lf 95661806960668) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241820741) (lf 1826896) (lf 6241820741) (lf 6241820741)) (node (lf 136905641205973) (lf 7748515314347014651954) (lf 136905641205973) (lf 136905641205973)) (lf 927848735286345744))))) (node (node (node (node (node (lf 90117) (lf 981874338628845584) (lf 90117) (lf 90117)) (node (lf 1351813) (lf 1116988373152940060) (lf 1351813) (lf 1351813)) (node (lf 7852433429) (lf 15571083368) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 945863679390810168) (lf 2023543) (lf 2023543))) (node (node (lf 9740061028098481635332) (lf 927841589735833654) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594852390) (lf 1116988373153087534) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9224371956382669815962) (lf 1099008066416705644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067577)) (node (node (lf 79724190736521) (lf 684626316519211024) (lf 79724190736521) (lf 79724190736521)) (node (lf 516143) (lf 1080980467123880020) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 91269397528596) (lf 7047274567) (lf 7047274567)) (lf 3375401)) (node (node (lf 87971199107220) (lf 6420223625954293252120) (lf 87971199107220) (lf 87971199107220)) (node (lf 13624713357) (lf 122605479264276) (lf 13624713357) (lf 13624713357)) (node (lf 7584211047) (lf 120957688315946) (lf 7584211047) (lf 7584211047)) (lf 3318163))) (node (node (node (lf 1597575) (lf 107212584779800) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 119855089664028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 990909030104334484) (lf 122608700391480) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147497) (lf 9003074065242245660740) (lf 8121147497) (lf 8121147497))) (node (node (lf 1006739467) (lf 113262784528448) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 1080963973643714614) (lf 16308920467) (lf 16308920467)) (node (lf 1827023) (lf 127552476479496) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 10403094675) (lf 756683910557270032) (lf 10403094675) (lf 10403094675)) (node (lf 1459221260487139394) (lf 12818907144) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282160193960349040680) (lf 882786895388934164) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3211577)) (node (node (lf 10478164982626875768844) (lf 7600878297068635340824) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12322920481182758551622) (lf 1004411579561197604) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856946281) (lf 134152364916786) (lf 62129856946281) (lf 62129856946281)) (lf 3342697))) (node (node (node (lf 10000343173) (lf 113260637044764) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 927833887450071080) (lf 92919941079177) (lf 92919941079177)) (node (lf 1108007568553951430) (lf 1099000917779185732) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8255332411)) (node (node (lf 1206973497100812292) (lf 1080977173353726030) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339772796951) (lf 131948912050234) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876131) (lf 7305649320498383061004) (lf 1876131) (lf 1876131)) (lf 3326221)) (node (node (lf 10268876947) (lf 79169132642320) (lf 10268876947) (lf 10268876947)) (node (lf 14430101703) (lf 1099000913752653832) (lf 14430101703) (lf 14430101703)) (node (lf 16175145129) (lf 11006509092) (lf 16175145129) (lf 16175145129)) (lf 3195205)) (node (node (lf 8191210140627507527822) (lf 7896134288639582126104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 122606687223846) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 129755526299716) (lf 140753663525096) (lf 140753663525096)) (lf 3342709))) (node (node (node (lf 9597689991) (lf 92369916493864) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 9150548923247225389096) (lf 15772016811) (lf 15772016811)) (node (lf 1794139) (lf 1099000918181838922) (lf 1794139) (lf 1794139)) (lf 14093889000144529899582)) (node (node (lf 11745239183) (lf 119857707188314) (lf 11745239183) (lf 11745239183)) (node (lf 31339772715033) (lf 136347764326464) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693637) (lf 909804095509299212) (lf 7315693637) (lf 7315693637)) (lf 3522845)) (node (node (lf 14429659287) (lf 8855391997673941401616) (lf 14429659287) (lf 14429659287)) (node (lf 15570862216) (lf 1004418175020449804) (lf 15570862216) (lf 15570862216)) (node (lf 15772246187) (lf 9002893903664964468772) (lf 15772246187) (lf 15772246187)) (lf 3359055)) (node (node (lf 319523) (lf 783718697226534940) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 14966734898) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 134154512400466) (lf 2007157) (lf 2007157)) (lf 734170311808974864)))) (node (node (node (node (lf 90119) (lf 1116982327450206224) (lf 90119) (lf 90119)) (node (lf 56628003282983) (lf 113254932676636) (lf 56628003282983) (lf 56628003282983)) (node (lf 64327135043605) (lf 16376127604) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 990902974870536248) (lf 7986798647) (lf 7986798647))) (node (node (lf 92919001325703) (lf 1080971125167358006) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384971431) (lf 927837189072076846) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241869853) (lf 6051198663690790535176) (lf 6241869853) (lf 6241869853)) (lf 8658034801)) (node (node (lf 79724123619464) (lf 927820693310242832) (lf 79724123619464) (lf 79724123619464)) (node (lf 11806492703664705568800) (lf 9150666042126304673878) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 8707628896098669903892) (lf 16040927463) (lf 16040927463)) (lf 3326251)) (node (node (lf 3959660571) (lf 7822176175558769311768) (lf 3959660571) (lf 3959660571)) (node (lf 15906611397) (lf 1062972117538930708) (lf 15906611397) (lf 15906611397)) (node (lf 7449731119) (lf 9002812842170206535722) (lf 7449731119) (lf 7449731119)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 963877532842246168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 783718702461075496) (lf 31338833174565) (lf 31338833174565)) (node (lf 1761367) (lf 129749620351032) (lf 1761367) (lf 1761367)) (lf 8121032761)) (node (node (lf 5033517067) (lf 119857706909760) (lf 5033517067) (lf 5033517067)) (node (lf 1466517) (lf 1080963973643763766) (lf 1466517) (lf 1466517)) (node (lf 876645) (lf 1062924286098341896) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 14161207443) (lf 7600842263873569800208) (lf 14161207443) (lf 14161207443)) (node (lf 11953940565910645915652) (lf 105012487716872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 7748515297854340235284) (lf 136905372803303) (lf 136905372803303)) (lf 3391803)) (node (node (lf 1319063) (lf 9150404799263056248856) (lf 1319063) (lf 1319063)) (node (lf 12322920480632667160590) (lf 1004418176631062564) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 111225898279995991999184976) (lf 655416) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3309933))) (node (node (node (lf 13221601413) (lf 136352529055772) (lf 13221601413) (lf 13221601413)) (node (lf 92919873962120) (lf 92367298756648) (lf 92919873962120) (lf 92919873962120)) (node (lf 9076798001593970114710) (lf 122608834707526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 138004951548122)) (node (node (lf 1155211) (lf 1080980469741125716) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407757334) (lf 1080981565829988410) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892515) (lf 8560027917512914272268) (lf 1892515) (lf 1892515)) (lf 3490065)) (node (node (lf 117108257235077) (lf 963849490866372624) (lf 117108257235077) (lf 117108257235077)) (node (lf 14430036103) (lf 12818939916) (lf 14430036103) (lf 14430036103)) (node (lf 8255283307) (lf 129753378816036) (lf 8255283307) (lf 8255283307)) (lf 3342661)) (node (node (lf 4362346525) (lf 8043735262827291246616) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020455122562727954) (lf 1062972118746890278) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 134153707094086) (lf 7852679251) (lf 7852679251)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 95662008434734) (lf 11208351879) (lf 11208351879)) (node (lf 1400997) (lf 981877086065737768) (lf 1400997) (lf 1400997)) (node (lf 12765561280206010400794) (lf 122610311200848) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 2105567)) (node (node (lf 11745222791) (lf 136350381604984) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023593) (lf 8855401038958056620110) (lf 66524816023593) (lf 66524816023593)) (node (lf 6778560549) (lf 1062926485121597452) (lf 6778560549) (lf 6778560549)) (lf 3490079)) (node (node (lf 14429642887) (lf 9150666003643397701648) (lf 14429642887) (lf 14429642887)) (node (lf 12175328513094792527882) (lf 860277698713649172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930661) (lf 11140530214) (lf 68727060930661) (lf 68727060930661)) (lf 3162451)) (node (node (lf 1368227) (lf 954855485616750620) (lf 1368227) (lf 1368227)) (node (lf 7852433491) (lf 14966882372) (lf 7852433491) (lf 7852433491)) (node (lf 13724936103172250681428) (lf 129757942218856) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 756694357259911184)))) (node (node (node (node (lf 1106053) (lf 89620398440472) (lf 1106053) (lf 1106053)) (node (lf 96218610196615) (lf 963886874261880860) (lf 96218610196615) (lf 96218610196615)) (node (lf 134704470319301) (lf 1004411580500721714) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130775) (lf 120952453726264) (lf 16712130775) (lf 16712130775))) (node (node (lf 92919001325701) (lf 13086752826) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176664227982) (lf 954858786836348974) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820701) (lf 90169080578056) (lf 6241820701) (lf 6241820701)) (lf 8657969217)) (node (node (lf 1204243) (lf 756683906128085008) (lf 1204243) (lf 1204243)) (node (lf 581699) (lf 1117024657305698416) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 108861583835156) (lf 16040911015) (lf 16040911015)) (lf 3162419)) (node (node (lf 14698111123) (lf 756688308603781144) (lf 14698111123) (lf 14698111123)) (node (lf 129757137682628) (lf 11006369828) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194287) (lf 8707746001783609655338) (lf 16175194287) (lf 16175194287)) (lf 3260771))) (node (node (node (lf 4630585349) (lf 1116999920173121560) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 7822239234749645635624) (lf 57728185999399) (lf 57728185999399)) (node (lf 7986667591) (lf 1004411581708681284) (lf 7986667591) (lf 7986667591)) (lf 1153058410315284712)) (node (node (lf 11476787339) (lf 131948912074816) (lf 11476787339) (lf 11476787339)) (node (lf 16443138197) (lf 8855364996966898057270) (lf 16443138197) (lf 16443138197)) (node (lf 942183) (lf 7231790286609372577804) (lf 942183) (lf 942183)) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 8855220860888101011472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14295801989) (lf 1004411577682149384) (lf 14295801989) (lf 14295801989)) (node (lf 15638257833) (lf 91270471270436) (lf 15638257833) (lf 15638257833)) (lf 3375425)) (node (node (lf 1269911) (lf 1116976278525132824) (lf 1269911) (lf 1269911)) (node (lf 999912930287337614) (lf 1004396186532397094) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323209296) (lf 15838576696) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 92369916002344) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127554691580040) (lf 8855364989270316662824) (lf 127554691580040) (lf 127554691580040)) (node (lf 991319) (lf 1062972120894373958) (lf 991319) (lf 991319)) (lf 68727329366109)) (node (node (lf 1171471) (lf 1080981571400237142) (lf 1171471) (lf 1171471)) (node (lf 855784546461073558) (lf 963886874261880896) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990851) (lf 107761535320076) (lf 1990851) (lf 1990851)) (lf 3227925)) (node (node (lf 1237015) (lf 79173159223312) (lf 1237015) (lf 1237015)) (node (lf 13356277897) (lf 882810539720867852) (lf 13356277897) (lf 13356277897)) (node (lf 16040960235) (lf 7748434241857140441124) (lf 16040960235) (lf 16040960235)) (lf 3260743)) (node (node (lf 270361) (lf 8855401009271242670104) (lf 270361) (lf 270361)) (node (lf 120410819158163) (lf 122606955462698) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577896691) (lf 134153975529546) (lf 16577896691) (lf 16577896691)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 1080959579020197934) (lf 13356032135) (lf 13356032135)) (node (lf 1941675) (lf 7822239238048180518958) (lf 1941675) (lf 1941675)) (node (lf 121510733439131) (lf 134155384815696) (lf 121510733439131) (lf 121510733439131)) (lf 2056383)) (node (node (lf 1187857) (lf 6715299469142098378768) (lf 1187857) (lf 1187857)) (node (lf 11511308769138242289688) (lf 1117005965608026190) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 15638241445) (lf 738671706507608084) (lf 15638241445) (lf 15638241445)) (lf 3227941)) (node (node (lf 31337759285257) (lf 783709901133414424) (lf 31337759285257) (lf 31337759285257)) (node (lf 13893197963) (lf 12819005460) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441600868452) (lf 120957419880486) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3211609)) (node (node (lf 1315073083908046852) (lf 1116985074618007580) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 64327135158341) (lf 14966931530) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320661) (lf 891810587452309554) (lf 136905641320661) (lf 136905641320661)) (lf 89619861864464)))) (node (node (node (node (lf 1597573) (lf 819744752580083736) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 116556554731548) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510330671253) (lf 1004418177570586674) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 1062977062656868408) (lf 16577781975) (lf 16577781975))) (node (node (lf 11342585993) (lf 131952334995514) (lf 11342585993) (lf 11342585993)) (node (lf 11289920813158002606098) (lf 981880384600621102) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832853205) (lf 107761266884616) (lf 14832853205) (lf 14832853205)) (lf 3162371)) (node (node (lf 5570207763) (lf 7895963147455695224848) (lf 5570207763) (lf 5570207763)) (node (lf 1630403) (lf 860277697908342792) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 129752305074196) (lf 1908841) (lf 1908841)) (lf 3326259)) (node (node (lf 51129237069837) (lf 9150368770466037219352) (lf 51129237069837) (lf 51129237069837)) (node (lf 1062970471896088716) (lf 1004400584444756004) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911023) (lf 11946033202) (lf 16040911023) (lf 16040911023)) (lf 3211625))) (node (node (node (lf 2483200005) (lf 100066497314844) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 92363272175656) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104419007622332438) (lf 122608700489796) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 140754200461544)) (node (node (lf 13624500363) (lf 10939760704) (lf 13624500363) (lf 13624500363)) (node (lf 16443023509) (lf 8855401025763917086774) (lf 16443023509) (lf 16443023509)) (node (lf 1892581) (lf 8707529812508821061644) (lf 1892581) (lf 1892581)) (lf 3195149)) (node (node (lf 10182981046451145187346) (lf 819734301314039824) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12027736550504854511682) (lf 1004418174752014344) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899561) (lf 11006312484) (lf 136904835899561) (lf 136904835899561)) (lf 3506497)) (node (node (lf 1564823) (lf 1080947480969347096) (lf 1564823) (lf 1564823)) (node (lf 7583965263) (lf 122606687027238) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837160) (lf 13153992772) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3178869))) (node (node (node (lf 2617319431) (lf 981877088682983464) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 8855392010868080934952) (lf 58827831894059) (lf 58827831894059)) (node (lf 696345) (lf 1004418179181199434) (lf 696345) (lf 696345)) (lf 14020102025499227553884)) (node (node (lf 5301723143) (lf 117660831416406) (lf 5301723143) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 1117010363385823296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 129751768203276) (lf 7852597349) (lf 7852597349)) (lf 3375389)) (node (node (lf 5838921751) (lf 9150512881256066826256) (lf 5838921751) (lf 5838921751)) (node (lf 13289160840) (lf 909832137485139980) (lf 13289160840) (lf 13289160840)) (node (lf 16040943819) (lf 1062939679261130788) (lf 16040943819) (lf 16040943819)) (lf 3195211)) (node (node (lf 10805780625) (lf 981868289972715544) (lf 10805780625) (lf 10805780625)) (node (lf 8929206034056162730178) (lf 1004418177033715754) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 15838576720) (lf 16577880275) (lf 16577880275)) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 95668451377198) (lf 22541666230281) (lf 22541666230281)) (node (lf 1941645) (lf 1116988373153038382) (lf 1941645) (lf 1941645)) (node (lf 9224371956933029675210) (lf 1099000918718709842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958111)) (node (node (lf 10035172900632860393480) (lf 7895891089861657165840) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957843482) (lf 8855419056655101018196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443547845) (lf 738671708118220820) (lf 16443547845) (lf 16443547845)) (lf 3162407)) (node (node (lf 84122774184073) (lf 981868287690506264) (lf 84122774184073) (lf 84122774184073)) (node (lf 129206509461643) (lf 1004410478975811604) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175177957) (lf 882796790993584166) (lf 16175177957) (lf 16175177957)) (lf 3440987)) (node (node (lf 1315106069256880132) (lf 954858784151683100) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7852499029) (lf 14094426194) (lf 7852499029) (lf 7852499029)) (node (lf 16712114405) (lf 9002893911361545863218) (lf 16712114405) (lf 16712114405)) (lf 954852740864573456))))) (node (node (node (node (node (lf 155653) (lf 981891930814890000) (lf 155653) (lf 155653)) (node (lf 1876133) (lf 95665833492508) (lf 1876133) (lf 1876133)) (node (lf 64327672045637) (lf 15838576703) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147507) (lf 1062957271447273528) (lf 8121147507) (lf 8121147507))) (node (node (lf 9740061028098951421958) (lf 963870386754863158) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11142328850567594852366) (lf 95665833639982) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810525) (lf 5460866824533992112136) (lf 1810525) (lf 1810525)) (lf 8658067569)) (node (node (lf 88520417976457) (lf 756683904920027152) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564855) (lf 1117009264142909524) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 8707610881700160389140) (lf 7047274535) (lf 7047274535)) (lf 3424553)) (node (node (lf 84122707067016) (lf 6715371531134182948888) (lf 84122707067016) (lf 84122707067016)) (node (lf 15906611403) (lf 1004418175557320724) (lf 15906611403) (lf 15906611403)) (node (lf 7584211023) (lf 134151828045866) (lf 7584211023) (lf 7584211023)) (lf 3375457))) (node (node (node (lf 1204363) (lf 927848735823216664) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 131949717749788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1098995421161226388) (lf 122608834625592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131113) (lf 9003074085033454960744) (lf 8121131113) (lf 8121131113))) (node (node (lf 2885787659) (lf 116561319460928) (lf 2885787659) (lf 2885787659)) (node (lf 133602945163411) (lf 1116992771199549494) (lf 133602945163411) (lf 133602945163411)) (node (lf 761937) (lf 129751499767816) (lf 761937) (lf 761937)) (lf 3293443)) (node (node (lf 12013707411) (lf 6715398548333900709904) (lf 12013707411) (lf 12013707411)) (node (lf 1459212463387459588) (lf 14966390792) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282196222757368004648) (lf 945837291111645204) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3277113)) (node (node (lf 221199) (lf 7822239225953552613400) (lf 221199) (lf 221199)) (node (lf 12322785372643846045710) (lf 1004413778584485924) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129856946257) (lf 13153894456) (lf 62129856946257) (lf 62129856946257)) (lf 3178861))) (node (node (node (lf 11074084997) (lf 117660831105052) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 954855485616947240) (lf 128104447402149) (lf 128104447402149)) (node (lf 999917328870719638) (lf 909835989198389318) (lf 999917328870719638) (lf 999917328870719638)) (lf 8255135803)) (node (node (lf 1206980094170578948) (lf 1117005970372755534) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 30239992635415) (lf 136347495432250) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 7453223273088327909388) (lf 1925351) (lf 1925351)) (lf 3375377)) (node (node (lf 117108257235091) (lf 927820693310488592) (lf 117108257235091) (lf 117108257235091)) (node (lf 15503843527) (lf 1004392886252634124) (lf 15503843527) (lf 15503843527)) (node (lf 16712016041) (lf 115459727441956) (lf 16712016041) (lf 16712016041)) (lf 3227973)) (node (node (lf 1318945) (lf 8855364980474223640600) (lf 1318945) (lf 1318945)) (node (lf 50033618214931) (lf 1004418176765280294) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 134153572876356) (lf 1990771) (lf 1990771)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 819750800632234030) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 963862687556223016) (lf 15771984011) (lf 15771984011)) (node (lf 51133398278219) (lf 115461539381328) (lf 51133398278219) (lf 51133398278219)) (lf 2105595)) (node (node (lf 13892722831) (lf 1117024662070427760) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136297) (lf 7896161339924160348238) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315693605) (lf 945832893065134092) (lf 7315693605) (lf 7315693605)) (lf 3359007)) (node (node (lf 12282159251) (lf 9150539902853831098384) (lf 12282159251) (lf 12282159251)) (node (lf 1663051) (lf 1004423672578670604) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 9003056033251550101540) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457359)) (node (node (lf 352291) (lf 819747494782369820) (lf 352291) (lf 352291)) (node (lf 1744981) (lf 1564728) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 127558113624156) (lf 68727597867123) (lf 68727597867123)) (lf 878285499884830736)))) (node (node (node (node (lf 155655) (lf 1116999919636250640) (lf 155655) (lf 155655)) (node (lf 30239321546759) (lf 131948912050204) (lf 30239321546759) (lf 30239321546759)) (node (lf 121510330785989) (lf 16376389748) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 1044946171204288568) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268778631) (lf 1116999922186387510) (lf 10268778631) (lf 10268778631)) (node (lf 855780147877691534) (lf 7896161322331974303790) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398294557) (lf 81372987424776) (lf 51133398294557) (lf 51133398294557)) (lf 1056889)) (node (node (lf 87970662170764) (lf 1080943082922541072) (lf 87970662170764) (lf 87970662170764)) (node (lf 1441222253865320480) (lf 1080981566635507798) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577798375) (lf 97866467393556) (lf 16577798375) (lf 16577798375)) (lf 3359023)) (node (node (lf 6107144219) (lf 7895963151853741735960) (lf 6107144219) (lf 6107144219)) (node (lf 14832672909) (lf 1099000914557960212) (lf 14832672909) (lf 14832672909)) (node (lf 16175194347) (lf 882798990016839722) (lf 16175194347) (lf 16175194347)) (lf 3514795))) (node (node (node (lf 872488965) (lf 1080953530968047640) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 819747495050919976) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839151175) (lf 129757338239032) (lf 5839151175) (lf 5839151175)) (lf 136905775554793)) (node (node (lf 9597722763) (lf 119859854393408) (lf 9597722763) (lf 9597722763)) (node (lf 2007219) (lf 1116992771199598646) (lf 2007219) (lf 2007219)) (node (lf 942181) (lf 9002893888271801679880) (lf 942181) (lf 942181)) (lf 3178761)) (node (node (lf 12013756563) (lf 7822203192758487072784) (lf 12013756563) (lf 12013756563)) (node (lf 1745093) (lf 882810539452432392) (lf 1745093) (lf 1745093)) (node (lf 16175145191) (lf 8560172037099036901396) (lf 16175145191) (lf 16175145191)) (lf 3506491)) (node (node (lf 1319055) (lf 819738703387082776) (lf 1319055) (lf 1319055)) (node (lf 131405532717255) (lf 1004423674189283364) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 14093533240) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342701))) (node (node (node (lf 11074183301) (lf 10939760668) (lf 11074183301) (lf 11074183301)) (node (lf 127554691580068) (lf 7822347321140702724136) (lf 127554691580068) (lf 127554691580068)) (node (lf 712789) (lf 1004418178912763974) (lf 712789) (lf 712789)) (lf 68727732084845)) (node (node (lf 9731940485) (lf 1080980471888609364) (lf 9731940485) (lf 9731940485)) (node (lf 100617327796375) (lf 1117010363385823290) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990891) (lf 8707601870102859120652) (lf 1990891) (lf 1990891)) (lf 3522833)) (node (node (lf 14295441557) (lf 981863889644290064) (lf 14295441557) (lf 14295441557)) (node (lf 15503777927) (lf 14966423564) (lf 15503777927) (lf 15503777927)) (node (lf 7315742795) (lf 134151425392676) (lf 7315742795) (lf 7315742795)) (lf 3162439)) (node (node (lf 270365) (lf 8855392002071987912728) (lf 270365) (lf 270365)) (node (lf 120410953392339) (lf 1099000915765919782) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 13556645962) (lf 7852679219) (lf 7852679219)) (lf 3375485))) (node (node (node (lf 13355835527) (lf 107214061174830) (lf 13355835527) (lf 13355835527)) (node (lf 11476967565) (lf 9150666016837537234984) (lf 11476967565) (lf 11476967565)) (node (lf 12765696388745191374874) (lf 129755190755408) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2105535)) (node (node (lf 13892706439) (lf 136352529088632) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023577) (lf 9150548944137946316878) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906709733) (lf 1098955282677432332) (lf 15906709733) (lf 15906709733)) (lf 3522847)) (node (node (lf 14429905047) (lf 1080943083728535568) (lf 14429905047) (lf 14429905047)) (node (lf 12175328519691862294538) (lf 1004392886789505044) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639371844329750628) (lf 107763280150566) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3277139)) (node (node (lf 1400995) (lf 963862685005709340) (lf 1400995) (lf 1400995)) (node (lf 5704933397) (lf 13289119814) (lf 5704933397) (lf 5704933397)) (node (lf 13724918087124272316500) (lf 134155988795496) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 819744752043212816)))) (node (node (node (node (lf 1138821) (lf 107212584484888) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 981901273039798300) (lf 127005338443943) (lf 127005338443943)) (node (lf 117112149942421) (lf 1004413779524010034) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 1044956066809086008) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268778629) (lf 113260637044794) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959233624260750) (lf 8855401021365870575662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8389369885) (lf 7231862342004387381256) (lf 8389369885) (lf 8389369885)) (lf 1056833)) (node (node (lf 1543675923) (lf 756683906530738192) (lf 1543675923) (lf 1543675923)) (node (lf 614467) (lf 860264503768612872) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 9932767252) (lf 16577781927) (lf 16577781927)) (lf 3195187)) (node (node (lf 14698111115) (lf 7600842268271616311320) (lf 14698111115) (lf 14698111115)) (node (lf 120959836651660) (lf 12819136548) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943823) (lf 9003074050948594499626) (lf 16040943823) (lf 16040943823)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 89620399226904) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 8855256902879259574312) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839052823) (lf 909834889686761540) (lf 5839052823) (lf 5839052823)) (lf 140754200477940)) (node (node (lf 13624270987) (lf 131954482479168) (lf 13624270987) (lf 13624270987)) (node (lf 1351829) (lf 9150512902146787754038) (lf 1351829) (lf 1351829)) (node (lf 942187) (lf 7305577262904345001996) (lf 942187) (lf 942187)) (lf 3293449)) (node (node (lf 1220629) (lf 9150368766067990708240) (lf 1220629) (lf 1220629)) (node (lf 15369674949) (lf 909832137216704520) (lf 15369674949) (lf 15369674949)) (node (lf 136905372803301) (lf 93469494558756) (lf 136905372803301) (lf 136905372803301)) (lf 3408193)) (node (node (lf 1269903) (lf 927825091357048856) (lf 1269903) (lf 1269903)) (node (lf 1071978770998050958) (lf 12819152934) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132188991568) (lf 16375513144) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3482023))) (node (node (node (lf 1105927) (lf 927833887449874467) (lf 1105927) (lf 1105927)) (node (lf 127554691563656) (lf 9150512894450206359592) (lf 127554691563656) (lf 127554691563656)) (node (lf 712729) (lf 1099000917913403462) (lf 712729) (lf 712729)) (lf 114852675792889672658419804)) (node (node (lf 3154255887) (lf 1117010366271782998) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220161190) (lf 1080980466318344256) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990819) (lf 9395896332) (lf 1990819) (lf 1990819)) (lf 3277077)) (node (node (lf 1677910035) (lf 7822347307946563190800) (lf 1677910035) (lf 1677910035)) (node (lf 15637995657) (lf 1004410478438940684) (lf 15637995657) (lf 15637995657)) (node (lf 16846266603) (lf 90165322645540) (lf 16846266603) (lf 16846266603)) (lf 3293511)) (node (node (lf 4362346513) (lf 9150548914451132366872) (lf 4362346513) (lf 4362346513)) (node (lf 133605361377491) (lf 1004410480452206634) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 14093533264) (lf 16846332147) (lf 16846332147)) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 1080959575597277230) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351821) (lf 95661807058990) (lf 1351821) (lf 1351821)) (node (lf 138003542139083) (lf 1004423677276291154) (lf 138003542139083) (lf 138003542139083)) (lf 2023663)) (node (node (lf 9346855575561) (lf 684626312492679184) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439015923739) (lf 8043744303011894837332) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443613413) (lf 7231862348601457147924) (lf 16443613413) (lf 16443613413)) (lf 3260709)) (node (node (lf 1677893641) (lf 819738698689249304) (lf 1677893641) (lf 1677893641)) (node (lf 15772377291) (lf 14966489108) (lf 15772377291) (lf 15772377291)) (node (lf 16175177963) (lf 127554489745446) (lf 16175177963) (lf 16175177963)) (lf 3277145)) (node (node (lf 1315106069458231330) (lf 92367298560028) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 46734814781461) (lf 655423) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114419) (lf 1062947375842525234) (lf 16712114419) (lf 16712114419)) (lf 107212047908880)))) (node (node (node (node (lf 1138823) (lf 878301993096364056) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1080981565829988380) (lf 127005875364007) (lf 127005875364007)) (node (lf 134705007206549) (lf 1062954527366152242) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 1099008059235991608) (lf 16577781943) (lf 16577781943))) (node (node (lf 11342651529) (lf 136350381572154) (lf 11342651529) (lf 11342651529)) (node (lf 11289920815357025861650) (lf 1080959576402952238) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832845012) (lf 111059801817096) (lf 14832845012) (lf 14832845012)) (lf 3187075)) (node (node (lf 3422740499) (lf 8043537100045640073232) (lf 3422740499) (lf 3422740499)) (node (lf 1663171) (lf 1004392885984198664) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 134150351650836) (lf 66528037642343) (lf 66528037642343)) (lf 3359031)) (node (node (lf 51129237020685) (lf 783709906368053272) (lf 51129237020685) (lf 51129237020685)) (node (lf 129757137633420) (lf 105014366765092) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040714415) (lf 115460666966066) (lf 16040714415) (lf 16040714415)) (lf 3228009))) (node (node (node (lf 4630683653) (lf 10939219996) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 981877083783774248) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804116164807) (lf 1004418178778546244) (lf 135804116164807) (lf 135804116164807)) (lf 8389615707)) (node (node (lf 7453250302387237781643) (lf 13087244352) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152365310100) (lf 8855419040162426601526) (lf 134152365310100) (lf 134152365310100)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349)) (lf 3244301)) (node (node (lf 10182981044251920580612) (lf 7822239221555506102288) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12027664488512300269574) (lf 1004423672310235144) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241449) (lf 107763145932836) (lf 15638241449) (lf 15638241449)) (lf 3522881)) (node (node (lf 1826967) (lf 1116976278525181976) (lf 1826967) (lf 1826967)) (node (lf 5436465169) (lf 1004410480183771174) (lf 5436465169) (lf 5436465169)) (node (lf 132507124990184) (lf 115461874925636) (lf 132507124990184) (lf 132507124990184)) (lf 3195253))) (node (node (node (lf 4764803079) (lf 1080956277062172707) (lf 4764803079) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 9150539916047970631720) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120868889) (lf 1004423676739420234) (lf 8120868889) (lf 8120868889)) (lf 1056879)) (node (node (lf 5301985295) (lf 1080983768276009050) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558569) (lf 1080983764853276736) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258181) (lf 134149814779916) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 10268893331) (lf 927820696397660176) (lf 10268893331) (lf 10268893331)) (node (lf 127556637982856) (lf 1004413776973873164) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943787) (lf 1098968476816965668) (lf 16040943787) (lf 16040943787)) (lf 3244363)) (node (node (lf 10805772432) (lf 9150666008041444212760) (lf 10805772432) (lf 10805772432)) (node (lf 8043744303020015894674) (lf 1062954526829281322) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 16375513168) (lf 16846315731) (lf 16846315731)) (lf 92369916026920))) (node (node (node (lf 79790579942186610048679940) (lf 100066497347638) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129753781928076) (lf 95665833590830) (lf 129753781928076) (lf 129753781928076)) (node (lf 8191345281055680184474) (lf 1062972122370768988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1958079)) (node (node (lf 10035389081661512728588) (lf 8043465042451602014224) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 532543) (lf 9150566961834990714964) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 7748371182666264117268) (lf 15369543845) (lf 15369543845)) (lf 3211559)) (node (node (lf 88520954912905) (lf 1080947480969052184) (lf 88520954912905) (lf 88520954912905)) (node (lf 8634058124478159274122) (lf 1004411578487455764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974509) (lf 11408965674) (lf 1974509) (lf 1974509)) (lf 3490139)) (node (node (lf 1384613) (lf 963865983540641820) (lf 1384613) (lf 1384613)) (node (lf 6241820693) (lf 14966997074) (lf 6241820693) (lf 6241820693)) (node (lf 16712114389) (lf 9002902918560800620594) (lf 16712114389) (lf 16712114389)) (lf 954870333050617872))))) (node (node (node (node (node (lf 286725) (lf 1080953530431176720) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 100059853537308) (lf 1368103) (lf 1368103)) (node (lf 51132995510293) (lf 15839256684) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896983) (lf 1098986069003108408) (lf 7986896983) (lf 7986896983))) (node (node (lf 9740061028098951421956) (lf 963877534855512118) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11142328850567594819598) (lf 7822347324439237607470) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241869909) (lf 6051162634893771505672) (lf 6241869909) (lf 6241869909)) (lf 1056893)) (node (node (lf 720655664502898824) (lf 783705503086903312) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1564847) (lf 8855419057754612645974) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 93468420816916) (lf 7986798631) (lf 7986798631)) (lf 3162411)) (node (node (lf 87971199107208) (lf 756688304577249304) (lf 87971199107208) (lf 87971199107208)) (node (lf 14832722061) (lf 1004423673115541524) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 801734195918815274) (lf 7584210991) (lf 7584210991)) (lf 3408225))) (node (node (node (lf 1335443) (lf 954870333587488792) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 136347764326428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002017000365523092) (lf 122609103093816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528306077753)) (node (node (lf 5033271307) (lf 117658683621440) (lf 5033271307) (lf 5033271307)) (node (lf 1089971177395601554) (lf 927841584031465526) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1585337443753263136) (lf 134149546344456) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3318163)) (node (node (lf 14161191059) (lf 783705503892357136) (lf 14161191059) (lf 14161191059)) (node (lf 1459221259480481796) (lf 860285394489851912) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044840) (lf 1044916484390191124) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3309881)) (node (node (lf 10551816850932691550222) (lf 7896026202248525037592) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12322920481182758551566) (lf 105014366961700) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 70926084186217) (lf 13288128568) (lf 70926084186217) (lf 70926084186217)) (lf 3195245))) (node (node (node (lf 13221568645) (lf 131952334995484) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 1080956277062369320) (lf 128104447402121) (lf 128104447402121)) (node (lf 1108007568553951382) (lf 1004413780866187334) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846315739)) (node (node (lf 1206980094371930116) (lf 113260637421646) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 65424633258023) (lf 1080977167783411770) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 738667310071709708) (lf 1990887) (lf 1990887)) (lf 3440913)) (node (node (lf 14295408787) (lf 927820693310537744) (lf 14295408787) (lf 14295408787)) (node (lf 13893165191) (lf 1004393985764278284) (lf 13893165191) (lf 13893165191)) (node (lf 9150666052579048063144) (lf 120957285662756) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260741)) (node (node (lf 2214830105) (lf 9150512885654113337368) (lf 2214830105) (lf 2214830105)) (node (lf 63227757748243) (lf 1004423674323501094) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986913395) (lf 13288210502) (lf 7986913395) (lf 7986913395)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 95668450836526) (lf 11208302727) (lf 11208302727)) (node (lf 129204361715851) (lf 8855419032465845207080) (lf 129204361715851) (lf 129204361715851)) (node (lf 67626206978123) (lf 122609640030288) (lf 67626206978123) (lf 67626206978123)) (lf 2105591)) (node (node (lf 11745222795) (lf 131952335093872) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 8855392031758801862734) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564549) (lf 990868890009927692) (lf 7852564549) (lf 7852564549)) (lf 3408159)) (node (node (lf 14429642899) (lf 8855401004873196158992) (lf 14429642899) (lf 14429642899)) (node (lf 58829979639883) (lf 1062972117002059788) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 9003074047650059616292) (lf 1941613) (lf 1941613)) (lf 3490127)) (node (node (lf 417827) (lf 92363272028188) (lf 417827) (lf 417827)) (node (lf 6241820755) (lf 1826872) (lf 6241820755) (lf 6241820755)) (node (lf 68727597867109) (lf 129757136912476) (lf 68727597867109) (lf 68727597867109)) (lf 89619861569552)))) (node (node (node (node (lf 155659) (lf 89619862355984) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 136347495432220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 134705007206611) (lf 122607492333618) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130803) (lf 1062960569982206008) (lf 16712130803) (lf 16712130803))) (node (node (lf 11342520455) (lf 100066497888310) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 8855392014166615818286) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605853) (lf 666607515399782408) (lf 68725718605853) (lf 68725718605853)) (lf 8658034753)) (node (node (lf 87970662170760) (lf 6420223621556246741008) (lf 87970662170760) (lf 87970662170760)) (node (lf 1597507) (lf 1117010363654537302) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 9932570644) (lf 15638257863) (lf 15638257863)) (lf 3506479)) (node (node (lf 3959644179) (lf 8855193843688383250456) (lf 3959644179) (lf 3959644179)) (node (lf 15906414733) (lf 1004393987374891044) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 1098971775351849002) (lf 16175194343) (lf 16175194343)) (lf 3539297))) (node (node (node (lf 1409359877) (lf 1080971123154092056) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 819747495453573160) (lf 57727112241189) (lf 57727112241189)) (node (lf 7986667603) (lf 134155384815672) (lf 7986667603) (lf 7986667603)) (lf 141303956283625)) (node (node (lf 10403029131) (lf 131948912050211) (lf 10403029131) (lf 10403029131)) (node (lf 12013838485) (lf 100063880151094) (lf 12013838485) (lf 12013838485)) (node (lf 827459) (lf 6051198665889813790732) (lf 827459) (lf 827459)) (lf 3211529)) (node (node (lf 14161240211) (lf 7895990169053459496976) (lf 14161240211) (lf 14161240211)) (node (lf 1876165) (lf 1004410478170505224) (lf 1876165) (lf 1876165)) (node (lf 16712016103) (lf 8707754996888236507156) (lf 16712016103) (lf 16712016103)) (lf 3522875)) (node (node (lf 1564833) (lf 83567179153432) (lf 1564833) (lf 1564833)) (node (lf 113813078204559) (lf 1062972118612672548) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 14764703800) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 819747502097350696) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 7896134297435675148328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8120885333) (lf 1004423676470984774) (lf 8120885333) (lf 8120885333)) (lf 68727732019293)) (node (node (lf 1187981) (lf 1117009268907638868) (lf 1187981) (lf 1187981)) (node (lf 135801968418983) (lf 1080977167783411776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 765688906225369100) (lf 1925315) (lf 1925315)) (lf 3178773)) (node (node (lf 14295408773) (lf 1080943082922835984) (lf 14295408773) (lf 14295408773)) (node (lf 8486466157489704943750) (lf 1004400582834143244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 801730897383931940) (lf 7315742763) (lf 7315742763)) (lf 3211591)) (node (node (lf 2214797329) (lf 9150539907251877609496) (lf 2214797329) (lf 2214797329)) (node (lf 133605092925651) (lf 12819185706) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896947) (lf 127556905664586) (lf 7986896947) (lf 7986896947)) (lf 3391869))) (node (node (node (lf 11208417415) (lf 954858789453594670) (lf 11208417415) (lf 11208417415)) (node (lf 15906201765) (lf 1080956277868068904) (lf 15906201765) (lf 15906201765)) (node (lf 12765696388745191309338) (lf 129757338239056) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2056439)) (node (node (lf 13892968591) (lf 684626310076760080) (lf 13892968591) (lf 13892968591)) (node (lf 66524279021593) (lf 9150666037728258162766) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443580645) (lf 90169885884436) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 7896026202252887867526) (lf 1116971880747565072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14698537163) (lf 1004393986301149204) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441600868458) (lf 111061815083046) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342675)) (node (node (lf 1466531) (lf 981877083783626780) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 14966898758) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936101522781798484) (lf 134156257230956) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 878301992559493136)))) (node (node (node (node (lf 1204357) (lf 756694357796782104) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 1080980466318344220) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704470319253) (lf 105015306485810) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 1062970465587003448) (lf 16577880279) (lf 16577880279))) (node (node (lf 11342520453) (lf 117658683621434) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 963865986091106350) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 91268592222216) (lf 68725718556701) (lf 68725718556701)) (lf 17249018097)) (node (node (lf 1812111379) (lf 7600815242275805528080) (lf 1812111379) (lf 1812111379)) (node (lf 680003) (lf 860268901815189512) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 120956211920916) (lf 15503777959) (lf 15503777959)) (lf 3277107)) (node (node (lf 119857170497674) (lf 7822203197156533583896) (lf 119857170497674) (lf 119857170497674)) (node (lf 129755929673868) (lf 14966620196) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943791) (lf 11945836594) (lf 16040943791) (lf 16040943791)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 92369915805724) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 9150404808059149271080) (lf 31338833158153) (lf 31338833158153)) (node (lf 7986667543) (lf 1004413780731969604) (lf 7986667543) (lf 7986667543)) (lf 136905708437736)) (node (node (lf 11476885643) (lf 136350381572160) (lf 11476885643) (lf 11476885643)) (node (lf 2007205) (lf 8855392018564662329398) (lf 2007205) (lf 2007205)) (node (lf 942115) (lf 666609716033650700) (lf 942115) (lf 942115)) (lf 3326217)) (node (node (lf 46731190542357) (lf 783705508321542160) (lf 46731190542357) (lf 46731190542357)) (node (lf 14295801989) (lf 105012487913480) (lf 14295801989) (lf 14295801989)) (node (lf 16175145189) (lf 7453250307880231714852) (lf 16175145189) (lf 16175145189)) (lf 3440961)) (node (node (lf 1564827) (lf 954846689523925016) (lf 1564827) (lf 1564827)) (node (lf 1071978770998018190) (lf 14966636582) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192107241) (lf 108864805060676) (lf 132507192107241) (lf 132507192107241)) (lf 3506545))) (node (node (node (lf 1006706695) (lf 963862690173468712) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 927833890537193512) (lf 1400875) (lf 1400875)) (node (lf 8120885273) (lf 111063492853834) (lf 8120885273) (lf 8120885273)) (lf 14020102025499227619436)) (node (node (lf 5301739535) (lf 1117010368419266646) (lf 5301739535) (lf 5301739535)) (node (lf 1107989974220161174) (lf 1117009263874179136) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8929278100447367282850) (lf 120955675049996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293461)) (node (node (lf 3691192343) (lf 7896134284241535614992) (lf 3691192343) (lf 3691192343)) (node (lf 15637979273) (lf 891817738975625228) (lf 15637979273) (lf 15637979273)) (node (lf 15906726091) (lf 990882084149461028) (lf 15906726091) (lf 15906726091)) (lf 3342663)) (node (node (lf 270353) (lf 8855419023669752184856) (lf 270353) (lf 270353)) (node (lf 133605092909203) (lf 891817740988891178) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 14764703824) (lf 16443662547) (lf 16443662547)) (lf 3359103))) (node (node (node (lf 1122313) (lf 1116988376039227438) (lf 1122313) (lf 1122313)) (node (lf 1941669) (lf 954858784151781422) (lf 1941669) (lf 1941669)) (node (lf 138003407855819) (lf 1062972121699680338) (lf 138003407855819) (lf 138003407855819)) (lf 2023647)) (node (node (lf 44531361898509) (lf 7600743184681767469072) (lf 44531361898509) (lf 44531361898509)) (node (lf 67623924949035) (lf 8855401042256591503444) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906676933) (lf 7305649324896429572116) (lf 15906676933) (lf 15906676933)) (lf 3309861)) (node (node (lf 3825410069) (lf 83567178907672) (lf 3825410069) (lf 3825410069)) (node (lf 14698504331) (lf 1004400583371014164) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 129753513033766) (lf 16175177963) (lf 16175177963)) (lf 3359067)) (node (node (lf 10773348921001831055364) (lf 95661404307484) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327135158293) (lf 1564752) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662549) (lf 7305793456577180106802) (lf 16443662549) (lf 16443662549)) (lf 927831143100301328)))) (node (node (node (node (lf 1204359) (lf 89620398686232) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 1117010363385823260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134704470204565) (lf 1062972119552196658) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 9002956971651933814852) (lf 16577650871) (lf 16577650871))) (node (node (lf 6198790635083801870468) (lf 10939760698) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12282388627) (lf 1116988373421981742) (lf 12282388627) (lf 12282388627)) (node (lf 1827035) (lf 9127460872) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 5570453523) (lf 8855193839290336739344) (lf 5570453523) (lf 5570453523)) (node (lf 1728707) (lf 1004393985495842824) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 7231925398996240449556) (lf 66528037642281) (lf 66528037642281)) (lf 3424567)) (node (node (lf 10478164982626875818004) (lf 819738698957897752) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1695823) (lf 122606552809508) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 127555295051826) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260777))) (node (node (node (lf 4630814725) (lf 10939269148) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786378440712) (lf 1080956277062320168) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 118211661586583) (lf 1004423676336767044) (lf 118211661586583) (lf 118211661586583)) (lf 8389615675)) (node (node (lf 1155085) (lf 963883583041880142) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 9150666024534118629430) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 738667308461096972) (lf 1990885) (lf 1990885)) (lf 3260685)) (node (node (lf 10182981046450943836164) (lf 8855256889685120040976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12027736546106338197510) (lf 1062954524547579912) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 108862657576996) (lf 16712081641) (lf 16712081641)) (lf 3547567)) (node (node (lf 1564815) (lf 83571205734424) (lf 1564815) (lf 1564815)) (node (lf 62127843434513) (lf 1004411579695415334) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541484) (lf 120959433146436) (lf 140753663541484) (lf 140753663541484)) (lf 3277173))) (node (node (node (lf 4764852231) (lf 1080956280485314600) (lf 4764852231) (lf 4764852231)) (node (lf 10994736881380117200906) (lf 954855488301465640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 991257) (lf 1062960575552520266) (lf 991257) (lf 991257)) (lf 1007727)) (node (node (lf 9731956875) (lf 1080983770423492698) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558553) (lf 1117024657037197376) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258149) (lf 882782497342423052) (lf 7047258149) (lf 7047258149)) (lf 3473693)) (node (node (lf 10268893319) (lf 7896161305839299887120) (lf 10268893319) (lf 10268893319)) (node (lf 127556637982856) (lf 105012756348940) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250187) (lf 7748515306650433257508) (lf 16846250187) (lf 16846250187)) (lf 3293515)) (node (node (lf 1335331) (lf 1080947481775046680) (lf 1335331) (lf 1335331)) (node (lf 8929188018558074372242) (lf 1099000916034355242) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 120960372670546) (lf 16309182643) (lf 16309182643)) (lf 13086752803))) (node (node (node (lf 9739988966106397196292) (lf 100066497396790) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 954858784151830574) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 1099000919389798492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445859000902036996286)) (node (node (lf 10035389081661512728584) (lf 8855121781696298680336) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 516155) (lf 981901275321548884) (lf 516155) (lf 516155)) (node (lf 9003074085041038983332) (lf 8560027921910960783380) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309863)) (node (node (lf 720660063086346376) (lf 1116976278524887064) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14832722117) (lf 1004413777510744084) (lf 14832722117) (lf 14832722117)) (node (lf 1941733) (lf 107763548586026) (lf 1941733) (lf 1941733)) (lf 3539291)) (node (node (lf 11342749829) (lf 981880382318559260) (lf 11342749829) (lf 11342749829)) (node (lf 7852433477) (lf 14967079004) (lf 7852433477) (lf 7852433477)) (node (lf 16443547861) (lf 9002956961756329164850) (lf 16443547861) (lf 16443547861)) (lf 963859940119330832))))))
set_option maxRecDepth 524288 in
private def p26088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af63e286bc8ee71f2c3b947238f961c8a376c7c90dd91a6e3e4869a8ed71f243b546638fb6198a3c8c7d70cc512e63c984b88ddb1e4425c46eb8f2a12e20d3c6eb034d1ba637481a68dcb1bb40d346a98dca069a008c6a900211a9635280108d431a84008469b8d36004217cc2ff05f10bee17f82fa86db0c541b643cb862e0f2a3cbc2430f2d3b660f58ed89d6f128475b4aad83da2ab2770c31f1dc13a9e0eb8ea69e2b1a547134e9b8bbe3a6a730c3111cc13c4e2728e7083230bfc0c84e8186263a022b7c3070add0a3e183828e852b0c1c14a43b989460ee223dc49f08f50df618e837c8767128c1d943b189460ec21dbc4a3076d0b5618282d485b30c1416c42db860a0b6a1edc31f07b508960f58224844307ac110422783d6089a1f1c31f07c50f7618f83dc843f07ac10f444b8942112a224c4a10891111e250844685a70c1416942d7860a0b5a153c1ef054d09a60f68268869f0c6c1a743e1863e0f82221c4a10885111625084449e2316447184483893e120a23fc49f08fd11f624f847c8903127c2404efd86363bf276bc31f1dad39762508e5c9ccf0c147334f0f8b261702148c21f044a144c1484f0d851a03ac071809e8dcf1b9c0d34f0b9d5e0ca2382c7c70e091c7e3e3871e9e13394c14d4f0783b6043a782c5ed06523c0e3a487c09e0304647714eff8dae1f021afc06706bd3bf60398517069d039e07580e700550ca618883289df70c1430a816105ad3be62c785b89a570fac20183ff1a550f7e18f83de9def058c7744ef583963bce0c5819e9de307343c7819f0dc71cfc371458f8b1e163426b4a2f860a058416949a1934228bc4c382e1130928be17682e7145d268617782e505d62682777c5110a8d3bb60338043013d3b8e188803d027a3abc19443df8bbe0f7a51bca371dc53bae18f831908493ba6250861b06921122773c4a11c663b6430d84489bc7371468e83f51bc50f7e09883de9dcb29744e7807b12c92ab618e856309ad1e5e0228067013d1c2e2a780a5097209743cb87310e1528de55682e905be28da556ca4905c62ab2771c9ab13220b744de4ee1824e0f82011c01b0046027a76fced51db13b7602181511db7007c04f4ed980ce089276bc49f09420f6a76ac5150a2619fa14dc1e705353b4e18f812707bd3b4618f83de9d9f140c02e852501063b363d086b58f061ad26e5cdcb1ba60e846ee4e4d83d61444110470d9c9a1c32765c0d5050d173e28385cf058e12e410786ab0f2d0a4e18382929d9313742924ec7851e3b162cd859709ad3b0e2168460864b0c441924ec183ca029412f4ebf993203e46684ebd9a1e05d464c4ebb8cde199431c4eb98d0a196275bc163088d0cae01c84e306551d263c187489d6b06a40d981869d67396c09e46d78f061b5a758c2ef0bd93abe3a586d98e621b62756c4c5098e192a719c5171c653aae2c3830301aa0a12754c68906153a9e34883c1094d3a9618884e3064d3a8e13a8cd29d43029473b4e9f8b9a100c08c813d053604443674e9d8636128c250834e9c4705d4201813c8e2702ac12e41118f921c4a085c111035a042a6b0c1751a2106260c484e909ca388a0c4cd6109c2358a0c2c1850356062274dc13107c501fe019832700fe3a6635787429c4f0bf47134e9780660c9a74ac31b00da03bc1a742a5805638dc15282d69d271ccc748c7d90e193a3e3c386dd8fa21b72746c163030d3a2e6a18d71045a327a111c1eb044538ce0f58e329d13161c2d943b5894603bc1da4e8783b2389c742c4a70e761e2e3c6878a832319140c882f89ce712e473985709d07102c08c813e83f3137c0fc4e818a1201841a04e7f845a39f60fb80811cf71bc4357c7cb0d5d18ee2c985be86bf01cc1af46378c76199c31b4e798f521bca73bc02d01f2030a73ac69d0e8139ce3d287c90f2139c60f0803703f539be2d48e6d8a9a15b2735c54f0ad939a619385711ccb1d143d4c7c50f511c1e73287068d471a8c3df85ee9ccf187c0b682d68eb31d64732c7c90e81398e0be817b03853986273803d08160caa72fc4e903f5397630f816d088d396e37a86d58f5e1b5272cc1a70ef21f443734e57818a1d643e486b88b8718b4317867e818f067406345738b2216fa2b7c593052512ae2b984ab0add16f62de86690b8539562a685709ca312c42914007800e00147284123824604840e14e538e261f243dd43b58b3a0ed2721c3070521002600480031c8539462e6829a8e03128c1da46ab8d561c023aac7830ea9393e33185b30fae39363ec87b08e9b1f243ac469d8d3a1d3269bc54f0a9a34da725c7c90e0d39263a7875a9b23153c2a68d908edb1a8c3b64e4780120004722c503067d1e6e292869f8d3e1e6a38bc6a30e2d1d3e34f874e9c8715341b54e418d4e1c2271fc7590f921e923afc3511b8d1bf63e586fc851b0c1c14646a78d4e1d7a37dc7c90df538f637d87c90e4104060808e3b8f121b263da86c89c73059c0b5802a9c6f05a40b2802a82bf057c0ae802a9c6b035407f4e3380e60892718c49f06de0ed23e6c7290fb21f32186c2fd061938be22d8459089a2752716c96508a6257a715c1eb0046132411341f783c207da714c06b00de070a584c459089a2c22643c31108020c92642cc87190a00b40188cae990b321c64580371909321e01780350076321a713c1d90615) (q (ReplayFast.packedGroup 6 0x1af4379503383ee40c637b8749064d40be09e8e5b03f140b6281902b80ba0d02814c03b027a396c0fb5027813a061a812c5d1023e0f22811c1fb0bda1e4c37a50218b9a17b280fc14d0305407618283072037019c10f50198b0e16c280bc2ff0c7e1e4280ac6931edb07547b6501383da07ac147501187ae112a807c63f0cb5403615181330bae0af27ddc02b01ce3eea805c03b03e54026721829304c6085426b50078ace0e5a7cbc0dd1f2d401633386750b75400e05a80ad072d4006018823709d23ffe0418ffd9cf607da070c05b0066020c74c832481bf037c070802a9e8f3d1c1854ffb831618fc17c4ff98d0e1224253434d869a14bc1ac4fa383ae0ef47d14ff78c1a056c1654ff5892a06827f9c49514bd3fc611b8d489fdf13ac1944fbf83163efc7c64fed9a9608e46f54feb993236c411d8d3a9c4b38dc015829f05ad32ae65581751a51386e7f58e1b0c5238927f5c6250c5638727f4c16d0895260624489809fcf18f47ac4fe5825e04ac0e14fe3879a110a7d5c0ed0b223eaa7f0cae9077a25924adc95b12d60ef4577495b87820eec4ad4fdf8b3a03bc1db4f5181d23d427eec35306a209527edc2fb0e571cac39a4f4383b23d0a7dfcfbf03413e763c88f9c9fb3035c0e483bd1f1e38ee71d80fc81d703ac10d82929faf05140a5802a8dd31ba407e4fd5879a111a7e9c05b041d0f4e1e984229dcf16747734fd1851a06e416d4fcf8c7a196a7e6cfbf033d1d963b287889f9705640d34fc982da11227e3c16308913d663438f589f8b039c1494fc3863e0c7423e4ee781de0a4a049c377032a1202045c08b030e06140a5815e8117022c049815f1dce00aa7e0cf6703413efe370872c9f7b13741934fbb84c2390a7dcc1631cd13ede17f87290d520be40a9829705ad3ed60c6846c9f6706d424046a787520e9c28186a706d93c960778f249f63030c361874a9f5f1a7c3a14edf9dbe027a218c731031a18f40d3843108d93eb67268e3306c13a160ec8e849f570d1c1db4fa980f603fa7d3c30d03423e96370873a9f47035c07e4fa19efa0ca27cfc20704a51ba636486e89f3b1ec42d84f9b8d861eb27ccc6170cfd3e5e2c583a6850b162c1424f958a4a1bae34f86f08d4f1a9c3754ea981aa161c7544f938d120c327c8c1c90b123e3e24a8687094d3e360c5863f05f53e2e344830d0cb63e263ca87349f0f3c441b780ed01d211f41e9802a8d770314292869f0d753c763488f1d1d4d3e161b283a69f0713ac7c0c03f06463dfe0fb8f7d8df21d2a7bdce910d893de671b82d89eef03741d440cd819a03240154f758afa16f22c4c63f03160bfc24a8687039a1e143c387290dba1e5417d82f9033e068432d8659190e02942a785cd023215b43d28e4b02221bb412e829b0c1616243c84f7387823a127b8c16105ad3cf62c28f3c9edf03547b6c30d1e8e03f27b5c57d1ed3150c2de4f678dc61f527b2c09b02153d8e19684209ec309a413e4f5f835a06e40c04f5d82c20b62783c0991e0d3d6e03382229eb33c742534f578a22088a7aac18d091e11be31e846e9ea713947898e790ae13d461b980bc9e9f1edc2d9465d86860eca2dac343076e19d422445af8b6a19742d74f4d839a129a7a5c1cb1e931a4c1864f478d961cea7a2c0e31c853d0e34a830c9e83067468c4f3f81c63c9a742c6951d0a0c3279ec0d7074d3cee3d785b29e73062c0d04f2d8d2a3cb279bcf0306453cd678185f09e67033c1ce47b98e7a1ee2798c69b0e813cbe1ff8da49e5b0ba47134f2b894e3ca63c587b69e4f164c7214f258b3a390a6f1c58b050d34ae6958de29e4703fc790ce9f0b653c7e0dc81869e3b196c3ca87869e373a9c71d80fe9e3308d46a44f178e921baa773c14503053b7e031806503851a9635286ea9d9713b42a34101878204047534ec7834e198a754c0fd0b623a7e36687b89d2f16441db4e87803a027a741c4e71e0912e63c984b89cff13b47774e698686112272fc0d701fd391669e84e71a9938d601e8f049c47164c147472f8e5e1e3a643c65909c2196a385c1e50e150a9618282a4946f0c44734429183d60a422e7c1e30b9d1f6e1838ec68fb307ac76f47d783ce3a7a03fc31100fd1f460188e7e8f9f07ac77347cb805e388a063c035018d1f2617e8e868f8f0c0c76547c5934228da3dfc2fd1d511ed61888e968e27154438947b3862639123c6c03b1cbd07e60f081f88f0700f4741429983ce0a620f9c1e103e50a16181828484bf079412f425d83ca09723bec1d51c690cee189833a86830c4c1a042cb86020b2a107c1e3041d0a1e181828685030c0c140436b862a0daa141c303050507d60f081f483f707840fd429d83ce0a72185c2fd06150c2617e8308864f0c44193473f807a321a191c31106450f2618b83c8867b0c4c19e433f86260cfa372c73f0dc91cf639f873c8e5f1cfc39747118e7e1c42366c73f0d99069e3c681a68dc31e3437047678f1a1d9a398c78d0ef91b2e3c686ca80231cc400846f98e621be2361c7310d851ade39886b68e371cc438d46a58f061a92360c7830d811ebe3da87b28ecb1ed43b247718f8e1dc23cac7d10f9d1de63e887788e571f4439547918fb21e42354c7d90d511dde3ec87768ec71f643b147298fb21ca238ec7d90e391e4e3d787be8eeb1ebc3ba47258f5e1c923aec7c50eb9) (ReplayFast.packedGroup 6 0x1bc434e86b50d3e2fdc5f68b278a0601742918081077e0cfa590cb21036e2ed41828307098a1334113801f00ce0a9c5934b21836e2f845da8b23060a0c1c0338bcf044e09a42638025054d2c560018b3909be2ed48288b2d164241ac5fb8b490a9e2c545eb4b49967216a400184df16692c860018b3909be2ed48288b21189231142d4854d166b07d4595ce790ad92c860018b3909be2fdc58acb310f471e8c339c6f903e906de0018b3909be07845da9051037619cc0db8679162a2cac5908383071a12045d483130a062cb40fb86ef0de61bc43d4869f166a2cc462b8c690a9a395437686530b8a17446388c65082611241ed4b3596562e74590cbb520a22cb45908bec965b2ce40018bb5045208ec5964b2196722c8458a800309be07dc378869f17ee2cc628185a90a452c866038b4b037e2cac1c0838b162a000c59c84df176a414418283071c5607ac0db8b21203a019c023822903ee1bbc37b874d0d8209cc05e802b179e029481b8b1b1892315c5c08551024e0db482f836a963702945da905117da2c6c5f84b21962a000c59c84df060e2c8c11d905d03ee1bdc360906f01862c84050908e96432c540018b3909be2ed48288b4917ae2c845ec805d047603e473e4b2b97d22c540018b3909be2cac11d8f7f095d2cae58a80031672137c5da8b2b03ee08a4596d01d16452cae0018b3909be40c258dc55107420daa58ac003006200dc01f8b3909be2ed458a8b170eae1be40fa8229047240745a8838f16592c5e5da8b39000600c48368037007e00048288b1b18622d4c1c48c35162e30e258dcbb51672000c018906d006e0004828838f07022d5c5af8b1716b52c565da8b39000600c48368037007e137c58a901d045207d4378869f16962e645d34b15800600c401b803f16722ed48288b2d162a2cc459f8383166e2dac59a4b1787420cfa3d9c177027912be0018031064d000e5da8b2b0f662c5c58d84af176a414459c800307060d72001cbb520a22fc45f680030f662fdc5b5c3a1001239247234b1b96562ed2001c7b3172a000c5da9089162f2c8c0168b4a8007000c2578bb520a22c5c1c1838f18da317c6408c510742391c3a8875d06d615441368bdc962f2ed48448b168f672c6c3d98b6b174f2fa45cec38f180d2dae3d98b6b04522c6c2578bb520a22e548448c0117da2fa4591838300ba2e745fb8bf10f320e8482947b396d612bc3d98b951802301c5da908904522e9c3d086b517522c8c5a5805d20ba02025d4cbb520a22fb25d3cbb5045241445f68b9d8a062e6626c85230b522fda062c0c51f3639523d9cb6b163612bc5ca8c0117d20e045da908904522e645a58bb520a22c8c82e80810d5a1a745f68bf717e20e843d94b99976a42248288b2300ba2fb25b5cb6b17292de6724836a8e131c24360903696d72ed480e84af035e06ec33683050cf20adc15a817f0c661f145f24b39895e300258dcbb516362cae8448b9496372ed41908b17895e41441ae44af976a414418283071c9a091428882470452089c02a9091095e2c6c5ce8b6b20c205cc5cc80830d661b5409e867d037e06bc2a18545076e2e9c087845912b512be8488bb5060a0c1c288822700aa39341148247048a2ce40f986f7095e1ad458b904b16f112be5da9091060a0c1c7268b2b09d22f9427284eb095e09141238b3903c21444113801f00aa08a437786f720e22ea45968b3f0d360e3c1c08b15014e2cd2838c6b520e12d0673d900a96570c145da83071c9a09141239091167208a459581f6967300ec8308b169657425c8488bb5060a0c1c2888227003e39341239051037619e437b86d720ee2cac58b8b4100762ea42248177027a0f941f68b392133175c7684ba98232046c5d48b26a0ef2ed48488be5060a0c1c288822700aa41dc5b95093823604f2848d0932122425e2748bb5060a0c1c288822700aa39341149097006207dc37b86b5010605e45f25097860a2ed41838e4d048e2cac314866d0cf2178c31a90510cfa06fc0d783b7021e2cdc2a1895aa12b05e480050938572302a848c305176a0c1c7268245172931e62eb84d697530c1481f82a70bb231e25ccc11902362e6481f8ba8a11f1564134508d8d6e020a383c707064d422e35a9078a113090c80e5087860a04941535085a0321c343e3508385ba2ae2840c7470b9a41fe3c985eca0fb11c41ed507b88163c0283cc05d010541de01d8173046e3ffa83ac5d7024e105c768507380ba41c60b98082a0df0294061506da0a20c1418385010a06089c0338b30a0d70c1c834c563017609a2833c03103f141962a786ec9f2b137c11c8f94a0c715441b55061806200bc5b5505f874231a42328c64970331a40ce8b80a0bb03e45fb4eff8232415477f87caa0ab136c82a505b89be3e567ca81f8a0b325a422a8900a0af03740d348f391e60b8447a502f823240ba82ac5cd2089414e34e87b2a0a30c14183904f8a2e01cc113504d8dde1bdc379874d0d821ea41b580c3077e15b2821c4eb007e410a7d2cfa5033d412e0bc80829f433e840fd50498b5215b2823c0ab0aa20db2822c625080617b2821d03103f541062eb8600a07f0c1481ec1310bbe0a9a81dc1f3206b40d40614eb195be0b9c55547198b9a046481d829b0e32044436b87bb1d6204f281dc2e305ca40e609e8eff0bd940de05280c4a06b))) (q (q (ReplayFast.packedGroup 6 0x2c7e25084a316663bf458f4b49807e3c1257ec4a10946309477e8bba8e2f08ec83346fd8942128c62443ef8942128c57e438996ea42c40848c03082e1bf45d58b4507120e3c1c88ba517422eb426e83ef16920c8a37ed0bd217e42ec5ba84170212300c37e838b083e0e041c78b6516ba42245b146fd89be105c82f8c3d177a308c1598c110ba2047c160829b0e2a1c5c37e86f5041e00040fb50bf8946128477e8109169a0e3c1ac50bda176300c26f8b14882f105c62b50bb980608e45f350b9970a31445bb50b797320d6285ac7990a4142ce34e8e808203075c08050b1856a2dd2588cc6108ca31da512cb111449042608490a4a15f103c62f50a1856a2eba3e8c05b0fa104260848fa1214207c405f827ca15b1d2c361906e9623122c58850a1806e300c26f90ad0e960c9c85050ad98061be473850a182120e045f5410982122dd485290ad006e300c26f81e117e63024789854d170e421c1f2841b083a4282856d08718060f9420e838b006e2fac6068b8717fa137c31285cb1e0942ae1d0905ca1530ad45d850a78576320a852cb75056a2e5a851d0770e85428618a86ef0dee1d241948c3d1886417c2e586eca13f13646398c3f213739bc1d087a50e9a2f62843c49f093940ce1d0842d1385313e24f841d09392e1e2088c5695fb141428183c5971e3bf45d1410982120f145c38c4f171a2e1c5bd8405180619ac33b849f0c6210a4312903315f9313e5c68c030cd619dc318862507f6313c196903389162862627c49f21350f1608483c52066421c62790310cd619dc24f8631065a423c23283e715f9427659d83531899426e1968afc989f0f140849033210e40c419684a1093e426c63d83e7189d426e3128c02a12f18943158c2ea1230cb457c4c478942128c282850317823bf4623506d801a0f2282fc4a1094614142818e79977a3bf46194c6588d2119c7634c4f88ca114c57a4c3f8942128c5e68efd18a92cf6250849f18c90f1608483c5065a40ca1e2cc7f1806315c63a8c5d167a30fc1f583c4967b02fc190839492c3128425185050a062f1c77e8c4e821341b48198c5f1806421c8488c75078a31ac05f81c1037a12840d8845b089a11644b08c4f06a6042459e80f9030e23ea4b0c66b094219dc25183a10c722bb21e2cc6b014e0c5425084a3078a417c62743c598d602fc0e084a10362127c2518efd06a62f1c0848b3d03c6016c11a8e79005a03e404089610d5a0f1434d509198be4224847c4a518cd42261f38465093e128457a866b0cee114c31c8afca10f31742528c589ce3137c738506da0da2dd283bc69f0a4141c615d8baa969311943a0876b16920acc5cd506d883e40ca760c76d1d81418621683a120c141ae22f84a108aa2be2830c4a10946116c572505f885a0e84572505d80c2142419f505988be2bb2829c75d17b141462e58e82a09b01a474e4e579cae0db2822c41318bd40ce05f8394a063105462b4fe9899a0f8a7d3c4e31dc5286e24f8a1b09162bfa51bc4e3146d3e8624f84a31eff02ec2b1837c9e771b54760c7470649036e4e083bb1399036606c80db0d35195e7c4865693b7128424f8c5092f725ec245849513b531c62738ee297531cfc5d4874a850b037414249578942128c4ab8aeb18e20ef44b34eb38942128c4e183bb13a5320664084a68ee71dcc3a14e798942128c57283bd12bd16ee33d866b0b7531c60e081b118e131b6636830a9c571a441e08ea719033ca42d94957838212840d884a307760f044ab8c7181320422636cf3b0e7131a67c4865898cb049c1f14c578942127c62b4c5f8bae3b5a62bc12707b92d3e5b18b4f18a30c7c74d4c4996b23bf45a34c45943628562448a14962f138c58b498183d607a4126497b930225ea620c6970c7130e626e8c358c5608cc2924c3188be416260ec4db2089305e25a83ca980f029c2a6904c8d7f1b5435f4bf18ed61b3a5f6c0a3034d2f7605380c297b3029c2a6836a97af153c7604bcf8a0a3f4a5dac5030a492ea636c813c974f3acc7894b9d8c3e3fa25ccc34f00d20d8a5c4c03f1fdd2e0634a84a696af2d5c5f44b5f82221bba5abcb5717292d6e354873296af2d2c2008b7296a7072c7d34b49823e2d225a8c4eb007e07ea5a5c4eb007e3e825a4c5d107952cfe82b8662967305d40414b3789d600fc1934b2d8a9e15c2593c68f06152c86259829a895f12bc58dc2a9172912be25784eb09d20ab462044af97d20aac5b9803f08020ca43a586f9007e07dc2578002962f0ca4732856c962b00fc819467386720eda257c22b17c90c1e31385ec80072cb400141b7814e11941b64003962a06dc0018b3909be2ed41828307164219cc6368c1703ea1bbc37b869d0d821d2458b84af166e019c11384c7210e2c6c1938c3896370e3c1c58b5f170240da257cb150ce631b40018b3909be2ed40fa86ef0d3a2c5c378869f0dee1d2435a8e4b20a231242818b2103c2017425785230a4a0cfc0408c390d1616141c090850e26315a339c0031672137c5d48673006207dc37786f70de21a7435a869f164d19ce58a80031672137c58d803b167e2c5c3398756967f06dc5da8305060e307459f8b8900ce421c263822696372ce458a8b210006137c0fb86ef0dee1d343a4832717d2301c1c7838116362d2a590c0031672137c5da9051164200c40fb86ef0dee) (ReplayFast.packedGroup 6 0x44042125123804a0542890c49b08f5445e0d591168f9b1f34807511f88a6269a88ec82305ce22027e8c1ed03d607bc7e8511b854205a288cc09d222505a616b82d502d2088a88bc1b902193d9e24b8f66a22b17f431a5113829a0612087c1b9021d44461968428a21f0d0c221510d83d607bc16a510b8a16151a884c34321e531ae2cc8c6aa20f084415082d4a20b19a433a85f50c65440e18f831b088544060f7831f0bbe135a87fc2a105ad43f61508f70a1f719a433a85f50c6943e62ef8424a13707b40f5909aa1ef38e422450f5879e3ada879c3cf088543c604e8254a1df03c40e150ed839a2422875c099021543a631e818d1ecf19647b3819ea1cf14dc2de50e582da0b6a778cef1094d438e22a8a62a1c30a9c15e50df85da0b7c55f4ffd8422093203ecffd00f94376281905a8bff115457b43358bfe0cd286dc64d0f2143660b682d8a1af00fc0fb50d58ef21cd20d1c4950f1a3a3c0d150d388162d2a74acefd1d2a0a32585c9dd08aa2c2a868cb0115aa0b8455b50cf81321f1251aca4705c228d248bc91f0776245a866c2ef1375432e037822489ff263c52382df14690cd619a84fea193116c52d50c7a182277422d8b00a18b26f422d8ad6a18701cc1114acf877a2b3a860c45f08b2273285fc49b079a108285ece3306b51d5637f87551d0142ee33486750bf614ec3194c95805e325284fc1b9020d020601980809e2f3c5c730408181023a6674c87b4a137038c14645ab8f121ebc2d5459f8516167a847c03d081642262e68e82a10b046420f4b3589ca2cd27ddd0131f7540267629008854b134c1524ff18c2e3fc2183c4db060d41ce26e8f80a0d700e4193504989b241227f3c4891fcd40be01d902ea03b161c8424ff5839a3fd27b7c1d51edd1f6680e87d8a0cf0ffc8134c5f83ae317a5d6c48b1759418601b81f6a0af00ec0fb4c398a0a30e2598c4d9166139be26c8e6ea0230c0c82b4f7383ae3dca10bc169042d2f2e1f28bca979f08d45e74f938c2e40427c7c1cb1f251e360e68f8e86570c44195471383ca1c4a0f0c1e10f19417e09a90b0a0ab039474b4bc9968e2f22822c1a9036a0432818c0a50a9e0972813c4e706513fc626a84d31c7200ac1a584489f930dcc07483b29e3b187c7e44eb38a16143433f4e3b892a3c7263ec0b1015a390a3b2c4a70eca0ea210bc21705b120ae11e8ff0905320a441584d698eb072c0ea81d111dd235622a88d498d7165426b4c5f81aa0f0471d8ea68f931a543e44c5d81ae0efc2c283a8985317f431b4bdf8b0a38aa5e5c3ed080610046218c5f18792eb60c68b64974f07340cf4b65839a068206cc0d701b22bd635c80c292af07040d8810c88cb318c7d08bde883f173414d438988ca2f2c8228bbb0cf619ac251851b15ea0e245b18c75021210641bf838b1892316c63b85b918ce0e842d48ae687132bd45dd84651796146c2168ba7026a107c084838916ca16ec1bf8b5d16c241844ab8eb2974f146c5dd8bcb085a12842518b751892046c5d3841907162b942dd8af707762fe25d3cb7518920f2c5dd8bcb08ca2bd45b282b7175a2e9c0bb8c28974f00d45d3813d18fa1b3c1c0869d18ba31ac1d0833a95eb2eec5e5902707ce10b42509031065a122c57a5031865a284a813cbcb208a423a232cbcb208a2eec1c683830cf619ac25084a30a360e3c2dc846518d631d462e8c7d162316a41d0842d15d5119633d866b0a3616e48138b11065a423c250842d07ce119457b85a918b1409e847832d15eb128424f842d07ce2bd2812c76b07913c2621690249e0b046c08c8c1a9d37114c52c4c7f8942127c60bc5d707c52f2e5dd83390a360d625e3ca4d0776296a5e1cae7077a258a0dbc465182e06da5a3cbbb0672146c1ac8bc3168e3a6c1c68bc697873c145e1838b17952f0e28d810918923c245e08bbb0942159c63f8419215e2f142dd842d178616a457b4c7f977619ac33b84a30a3618c463f832d15d20e845e14f0997760ce428d8f0506fe0d62782cbc71d3712945e14e7982321734784905498ff18945e64c4988020f9463f8c5f18920fb461e4c7f989210042018c4298930f945dd8c4907160e341bf8e9b18fe100c1f68f0518be39e2782c4df16c6316c633909b18ed3a6e15b8c4907160dfc1c684031cf3318c5b4909f190531fe1f283ed1756100c62f8bb098930f946248c5f07fa100c63f4c578a360d82624c3fd07da31d2623c02f20e50f1625084a3078930fe25084a31cf12eee5f784a309423bf45db4afd894641ac4e780991fc11ece08d83ed0f6525861fb85ec8dfb0cb421246d18d5e1b421f7c03b02790f2e28185050a363a6c08486fd18ae31241e583e707d225841c6905e879714142818c5718922bf428d8e9b21620fbc11c8b7502121bf431586770cd618e425484b31f02417c1c18c471e0a30fc5dd87bb0f861dac37c81f7000a0f2c232838d12c13c160de81b1083e41ac4e7902714b9315e74d90b107de2dd4282850315fa18ac25484b3082e40c462b8c3f20be0f945a44e9b8a0a140c57e862b0cee146c3358639037a12840d8849f094604d40bb818310663c1408d811918923a6c6098efd17713c160de81b1026a060c281850515fa05dc33b851b0cd618e431584a113aa11344e784a91dc60cb482f4c498942128c5e28efd18992eee25484b3060d)) (q (ReplayFast.packedGroup 6 0x2d7e08f8b5f23b1464e26f81f48a7719d48c982d88a6314c429d84d6a37b0e548de839ca19b0bac866522593ba0ba456f5223806e301a910c4c5097a151a90fc4c90982151a90ec4cb0986151a8dbc1ed236d486e78e8f931f85486630a82d6a42f0a7c1695215813a0612909c4e5165643d2908c2dd241f08246b54f0386463c0c183520d8a0a0b0411985250f321bec088820f001a0a6a905c1e5014a1a6a35fc6bf02791a960f186a4a41319ec33585bea2db0d5c6014fb19f621ed27dad16d166d33c601f803d19e112362468fb4a40f17e42f984d6a40b0ae40c15203855a399a900c5d7082618028facc691f1d06560ca91f49f833f0432c4f899f120c327d9c36f06863eca8ffc36f072539a63098e68a3fb13bc30051fb868647ca8f6c31d23d947163348667238947e633486750c6947de1a18fb90cea0ec28fac193005544861ba9120a3e7111422181b90cea0eda8f8c3450b320eda8f7c043227147b61b884d69f670ec41d986711f65301e6038f12a3d7191c32484d6a3d3164438051e781ca0eda8f2c019004e0542891c0152245478e286861709ad478634b85b8a3bf007c0a850b58d3a42d28eec34306b5476e0348358a28f08e482b425f824e00aa0c7c319065e451a054ce4b0152097c0c7869aa3b3174414d51d78a9a0db28eac4951ee538a634884a6844f38a411350238c3611227e6c4e9204517760c58fcd1f19176e2ee85db0cfd112e30b867f0bba112a2eac5110449174e2ea85d30cfd474e29f85b8a3a31a5c31d4de381ba378a8e7c58b04121f1a8e6c6110c1e135a898c5452261472e2c283bf0b613d1e0ea8f469e47075406b86930b0a0efc79151c98c2618c28e3c613238b0d0c8e1ce6903720eda8e0c1d500f63d1e7a380fea37f0d0c7ef43d98c261122043c3d90905021604380010109469e6f483f91b89468e8d191a7047208cc69951bd8aae0df28ddc0f919b946e6809802b01ce019c14951b783d60a528dac1d50f71305e2148c17084546ce0ea830c9cb73d1c07e4139807607dc72d8138a363134c26a900d00550f6e2eb83da880b10146df8de90816345a8d7c3bf2029468e6d891a31a7546b633886650b7d0e261c48c028a83150434b85c0828313ac1fa811b205104ee0a080050275320634881cd19013d067a08cd8a3570a2c8c951a98d221a1c570515b89c641aa2cfc55d0b3d45162b3915aa20f073c8a250ff8c3243fa87ec619220d43ce30b90f29eef162c7bb50678066419a87ac4e520c1436630c90fca187185c87a4fc38c3e43627c9c517218503660b38f928147028c06c4f879f863e1a8d3cd75045635228d2c14d0851468e1178d6aa3430ba417589ce9efb36cc6d28cd11a76138c8d08f7d1e2546861938b37007232fa8cfce65064542b601c90ad064d2356314862b1bd920c68cf88d51061467e22f8453105145be8b7919d87fe100468e519b8e0a1cda8ccc3bb15d2117c4e051979a862d2c6dd519586863c72839c22f20e5464e0339176a16706cc23f5089a1661d0279ac4e7007a102c79a440780724222202c4071a3a101468844078812101c6e2519185c228ca8c7c18d031628f28c6c0e3020d144e28982208bff17fc4e6844d13a517fe22d85fe9e571a4479585b0a1c7438c4c884531319438e22f90e28b571a442d584a6a317262c22f8a5c8b3f144c2cf5189993236c411a8d6aa30f13cc8854f299bd6329411d8d4a8f733d243dc8f28a0c702ac8315185997a33bc0ce8d469e6b3cd419346a580c21a928c1c81708aa215a8c0c237192d45fe08d83f51dc545f65a58c9aa2f70d1c1ad517989d237ba8bbc513044545d66f7840b1a3545ce117905a9c8b391427484eb1b8945be6e284031a213c6678c8ca322de324a78cd1731e3234ca8b9c23b045a35d28b8cca30472324a8b7c23b045e325a8b6c75906d528d651a8a6c93470b844d1516b82be061a8b4c03d08163a0a81dc0a52075459e01d8c90a2cb13940fb51638ab60e5a8adc4e3031145361738aa692eb25d48a650c5a18a117c8ad51359fca0f724bac2ed12e9447688e9134a2c3049c806515f8d260c2a89eccd90c4e337288ed13d05da4472794c6930b6116be79485aea2bb04940a8515b88b226da57ccaf908aa273a2d6c6930b5a45663dc8f48a2af44e42f0512788be1164893515586360c641ad515384c2032413e5151826210928a7c63d031a123c236514d94120b7c4bf513b824e1782397c78d0e5e3e32552c9b305be2a9289ad13b10652b064f082df158119f60d981b9017a057a134c67d0cf6157413491350166070a8a5c57d22654526030820e8f9b1f347c651479dd2135a8a2c1d1038e24228a1c09d2261450609a82bc962b13ac58a48f3a28223cc17682e7127545064a8890105be250289fc49b07c61092884c675221231aa618c171186125d64bb82e112e9267e4d782e1133d44f688e82e1103944ee45c82df111944d605b9134a273049c0a84b0b9616117c22989d2a26f03941d94e7d806239f286fc9a905c226ea758d0df1d6144a6037912883a707640e681d312ed085e10b8e24a26b1574134509f8356427a87bd10321ed043e0d5810ea24b1764892513383da07a413e513183fa0952897c0cf021544a633e86710cf619a4894512d8cfa19ec895c0af015a070a894ced5044d449e22989c8a24b) (ReplayFast.packedGroup 6 0x8e3dd92832512205418d91030cea0c7418f844503720ee40d9866f09062074180860325124a0c242885900464a3c22f88e1118a23b447288410c7a0eec443c6630f164902011d28906360c7c222831906b6008c1ac485986320c6c18e8825039a0d6c1ac83970a36159c2d5882f0047150c88b80228b570eec2c285aa8f771eec464801b052e121426984c1099e132422d84591052235c77d8887014622e445f9155013202744008859077a0b743e447bb89a6130426784c90f76235c22f88cf10511eee24284d30982133c18c84c9063e028c2fe8425108a04d40a687bb105218dc36e87351e5a151442c4827889a1154413489386320c7c2fe8892919f188418c831b063a44641ac83970afa487a45cc31b063a22e489b880091733dcc07188d2916b3e948d9443185fa10c43bc48ad86320c6c1ad83590a8a008a44cc31906360c3a446c3bb061e234a3bcc73b1f1d10be0d386e70cc61de4217481d86360c7c9449283173a207422f888c8f773bd444c45ed839606340cf40298c7a1a2432c401b9172233c1558da31172233c456802919e2006c26784c9029a1304269882908be0aac18c8d9909ce22d42e585ed1d061eec002902499e3233c456801b029a0aac67848159096117c40a4cf1a5060c6c18f8b9d223a365a014c2ab19e20c6c45a842d1aa237cc6fe803f0c52414200dc02900360c6c18f815105564a244648cf11a3e10b45a58d529a3f2d2c6a84cf186320c6c18f8df9085a37da467c8b9119e0af2395c72b1ff5233e77588ad19e2209c2698029054e121418d831d063e2e740b088c9030606a40ed87fd014612747b9845309062334467853f1d7533c64569278917322b415c88b8917b05dc77148b9855a0c646cc88b519e2343408d88b91a9e3cec3d948b989d63b8c0bb8d96916b0c7c6ce48ad863e22b41f48401116a0ae41568d20916b22b41ff83e906320c7c69582ab1bfd22b618c831f115a34ac1558319063e37e41f58dfa915b0c6418f82b9055a347c1f68df8915313ac86b48a58c2a0b52451c6fb0fbd1d661d0906b0eb22f62449c14d0849220679b85ec8013138c2a6856d0f4a1eac3a6874900120c9a43cc245044921b627187b49083161c2c288c524fe21e2411ce9901051fd633786650c691f7e28491488c1702648aa443786360c7489b40a3917a028c420442f885e11b2187c53f06b1028e05188b908a6117c45492891045028e30580a310da0c0c34381cd092a4a0c454830f115a063431e84310f6e1f7c451858b0cc610bc21b8e5908d91f7e18c831b063a44dc1ac83b10fea146c29f8581116a0f042d9460b814621b418d831d01aa03743fa913711450c3e1878319063e126c946430f914a113494188a881c70c6c18e927c814722f4449863f1082062c07188b50d0a49fc45185850fbe09fc18781cd092a0eec7148ef10f0a1e1c39490170dba1e547fd86031e72182c08c80351102028c7db40e3a502038c78788b91e0e117c411529587763caa949c0bf1e714a4622f8455118a4a0c45f528f8d1a1a44472528d8bfa1082461c3bd0782230a945c455102916262c4878ca50b1ab40415281a50215f494251d38d2e474a942d27f11461fd418c831d10820e5c05f8fd911794a069429280a5130c6c18f928782c61112942c07722a94a0693f88a3116a1fd494088bca507184c881527f8b3a49fa940c0d7077e075c07f86c90f121e34420527f86360c7407783b8a4fb16441d8527b9f463dec142527988be115493c88cf0c26232293cc45522062322295c4bb098e14ac77c44779c663b9a1f0c67f08ee0f8293bc5fb0c6d0f862ed83e0a4eb12547acc1cd1eb1490e05c837c98f311dc213455586360d2463c92428aa7154c2aa867ea1df44ac87752738afe15e426b518b88b2462a938c6650bc149be238849c9e8b154c2ac8f4494a70ef4529526d819609f2935c4011f0549a62eb83e0a4cf19d4334863886f703a41bd52658286060a931c371069d49861b88564a4bf11642268a62a4bb002c12e525b857618da92cc61505b541ee273907aa47b133491e50c386360d2486184d6a4af00f41935255808a07f404f43d786360d240b3844707ae135a89fd13f0851494e6ac86251ab9494648a82e11221493e01e8119080205dc5d4524d8cce19d42e0437b86f61c02925cf931c663c947338efc938b0ef44e252499bba0ffc6dd524781c60a4a922c1632487184c2235241839a122c2534f0f8d2e14fc78751c9a40e472291fc161219548362e6920c9e173c2c09d50e58c3e4392384c70917ad48f613187daa477141461a523982f241e291bc05b246d0f1e02e83170d3a1a6c1e3902ca46f08c4825523584fe40c2919c2251c9a01ac721508ba1161bda0a5c1b9035a02540a58180a46318547ae522f89261f228e5c015008201147b04f858e761d9c1df858501ae3e1406b83bf0e761ce436587af01fa472c84fc0bf0ace0e627ccc4a11f313fd605f8ff48c171ca424a863f03163e3480b900f190e3fd4304860b0e1540e62e5811b2071039607285b50686427c1ad922d870644da915ceb113b9097e021825e8dcb0c040ab86e4a4530ff41fd8d1c8cab179c2b58654a44f1a240c6848f16a546be06b91ae9fb73d2c0c58fda8b5f0f042d78ea6a44708ac1168c98a30346046b551d989ca488a08fc11f23b1)))) (q (q (ReplayFast.packedGroup 6 0x45aa33ec01b0cf9232600d9108842f006c10b48c5803631aa461c01b1f75037e00d80de9183006c80448bf8036389245cc01b1fad22b600d8ec4819b006c066408b8036022a2c7c01b0b1d1f6e00d87da9133006c71b415f8036057a449c01b1c7100ae00d802a89af006c26b488da08a02f2255c6530955222e0f481eb234522261968358910f00ec2e68fcc8e1b1c34744430985ea0c0c0f781eb111e227c426880f220e22ec872818b01aa0c2446c8fcb0e7520d6447887b1069220e188906b00723cc243dc1ef03d628ba03fc4e300fd206e16e881b08aa221243bc1ef03d6496242cc4bf10b1202617588088b57161c2d5475989c61d6226ac03906490a9626a82a4854f04b4153487389be451a0c9c165242d021e0c9808690bf1a548d4437b8b2a0dea073c01b04fe0bd40734859898e4492420c48f21d120c624d8f86905b00dc81d42a58c320a9240ecf251d2913262648d331a7608c4649415983de07ac0ab8159109e439442b46e380f603ea128c09d04a1173e7a18e93050d1346448818b107d038e2c386911d561c3407144cb892a20fa21cc63f11210be634491b31f1e1f9a12dc2f904b60bea1d5c763202e1aa421c83aa875307bc0f588a484b7096c2e743a783de07ac87284d5098613442658a2f114a20c217ec16307b10bde34885851e423e8a128c1e903d6094217ac6e305ea426c420887b077a21cc40342f58dc60bd40f581ed2136404c146867501a63f443f987f10fda203c3f3863f03b20c040c5878d092a1e143e487290d520b0c17c42f585ea216442982f503d607a41258981013a208422f8545116d0bd60eb80f310b21b8c40e81eb03da1a5443b82fd10663d0c17b9013051a19d42c080d31fa20bd444142fd90f621cc42f80d703ae07a40f581ed20260a3433a85810ce206d40dc8fd111120bf416f824b013a20b217ec69505fa3c543e4873b090a1d9c1d483a706720d94224848111a22374306815b18c921de371887703d607b4711889a90f720740f581ed1c46230243bc69503ae20747428f43112a0bde2428f8485eb0c040f781eb03da1a4c0ea8d9b1b0235c417a82c785ee0b141638ec690e707ac0f68e2290b31b8c0f581ed1c462162437c32d072d21a630182da90cf1a248d948598dc6207484d88591082219640383bd118121660f481eb1097350c6b8822b1b5521264108455114d211606b8f4690831b8c40e882f878220ba41cc0bf1ed920ce7b98e85105f0eec3fb4829892a3a12413c1d9252920961dd8e848a3f0bac28f85e4852b06e414a482385d2470240ec0ef0b3a46da40cc35107251f560ba902e8dc721ec3ea857d107221a4433818b092a44cc05f86e316c9204631f8f8a8fab21ec41c88110fa9205624291108fab21a40e587bf0e7a1f52408c83910f6204443481ef03d207ac15e881d10320bb416f881510ed2076433818b026a21a40e5814d10de125c0cf86e38dc61f52408c811107120564528864902321a4439887b0bc61a4c433863f092a47d2128c54504a1203605f91328fab125434387d503de07a47c7873b0dc2203409a82bd0bc6196431f8866901b12540e68ef310cd202628f87fc900b2484229891a900314441238ed88e3300f427387188ffb07641dd85850bc91fe600d86970a7e3be23f7c4591d351fa61f68d448fcb48a468b46118c2214623b9c68918d2389a352c5090d491c8e1fd83f907ce387a305c1cb03921fca2f3c4950cb517963498c6c89a70f0475444cf8a8a094a264d223230113063a69062886f1df47bd87c6872b1c8c378431f83fa092a18ec78f06371cf47a443198c2a0b62187c0331045068e2f385e51e2d04066f48ddf07e636fa071c3c10b61028e2c58b3e8037006c18c831d072609ec1ca401b861e038c18f81a3089a114c00d88cd1126239200dc30f003602fc242831906360d6c03b8099014604043f440a3863e068c226801b017e12140518f730ffa126c408922710090c3e071831f0346115441784c1115a10dc18785850776121418c831b25160d6428d8c8081c70c7c0d180e311321306229845510650c3e948882481c70c6418d830f0c160c7c0d1801b017e130422988ed1096038c7ec88c489830c7c0d1845310190c7e941928906360c7c5ce911d220619d4333801b06320e441ac835b0b7e487c1148249077334ec58a8da48347028c46d88450772133c26484c109a61f9441481d1003602fc242831906360c7c3b988b90bfa22fc2128135111a068a1dcc3b90fcb006c05f848511b6211445c9155117e02647ec88008f7706cc0c1477389a6130426784c9104e232422d88288037006c18c831d04ee0e5a217c77306490ee626984c1099e1324414845f11ad006e18c831d003615f41cb401b86320c6c00d83b906b1008e0ad86a88037008c00d8297090a0c6418d831d089a114c22a88cd11ca20bc24d8efb11d2212446f888b0d0e07340c6863d0602056c1cb835b0ace026440487bb085e230a3ddc63d1eb116ae34985b28773146c011801b052e121418c831d077216ac80385ae8b571a4422a8453089a121418d831d0fca20343fe8efb09361fbc40887e9100a0c040ad860d039a18f40c685ab0ff210be1d983b101a6160421745ab8d220eec2c288868773146c0118455090a0c6418d831d086e0d6c1cb80990ace209494581cd0b55) (q (ReplayFast.packedGroup 6 0x22ec21c81590afa38ec458415382b2067c12891330ace054c31f84951f15054e128913302b203140a9857d11cd09460c5815905ea031405f827b04a2054c47385730d022d4c2528f6e84a302fc0c58689092a2d4a0acc80f0fe61a2417c87f10fce1cec39a81cb0dc21e5412d8567226602fc24a8f3880470564011880e833f07540e4883e8047056417a80d50046031418181ef1176227c42681d50316054c47385910a8223ac34791b30e76069c0cf825105c2365a128c1eb05860b146b5419f917620d4176830882a7062c0ea82f501aa0c0c0f781eb0b0e1a4c7a5873b0e663a4439487c71d56067c47181910c8a069c163879102a621a4447419f8d260bd42c3836f07823dcc7b791b5090a427a0acc02303de07a40ac8251100e1fcc3f382f90fe2072c39d87350c7e062c3708795092a3ae40cf85e32281096e31f85e684a3150c128880b08b21fec88c845f0fc509461288c290fc6116c3fd415980463dac062839f02b222c4423889b03aa1a24186818b0c7e1cec39a86e10f2a096c46e836f092a2d945d385e70cb202fc20185671196126c1cc425b8d120c3439a87950e761cc431f848f244e3d547c58c871cda38fc8318bd90f99056634282f50b0e075c12d870f0e5a1cec75587c71e92056212dc78b04b6132c753425b83ae0bd47a4824f8e721ebc34285870782475480c86230b65056617a80d5060620fc44884d1114e3fec163887e80470bd43f580d5018a0c0c41b886310a621443058f8f03161cec3998731049e008c40b81590d51008e17a830310f647dc427802310ad093e1b2836f1eaa216a07ec1d701f9066e34885b2818b093c0cd88650189093e127825b1086225446388a110ce062c39d86e10afa3fd4899425b849e0ef4062424f8fee1f9c40787f30d120bd42c587ed0fe1066e41780c585ea20f4127825b018a038e0eb80d50d22161c3b487630e221b343d88eab050e03fc07e90190b66016c016854f09b208d42b887a50f56392c37d86b50d822f5c5e78083206e062c37240c5907a093c12d88c703ae0bd434885871e7a317407180c51e56119c23482da818b0bd4062836706d20c5406a81df03363a9c5ce8c5f17be1e14016805d09b2140c3bb85711ce61e9432080a9078e11b20cdc2f5018a122c23384690336075c17a80d506721a4417a8587060607bc0f582f70b66393c3db87b10c0610cc8088e9102a60b2414342f78a361364281888b1caa1e943d587a70d3a1b0434f90370a4a00042298340818b0da40eb80d50d22161c755927b0e1e3a443c586cb0f62490407f90190b6600b426c80c485b70ce417a8587060607bc0f5901d0b623e743db8603086640440a982c985920b6c22488848337075c17a80d50d22161c1818fa305ee1ba4362851b086a3a443c8888b050e0b243aa40e384b620f412788c71e7a0bd4348858701c61c3c3db8eab203216cc26c8b2d1c7e411a071c2f5118e075c06a86cb01fa03fc348878b094e0c0c79e8c5d014e0e9c21a844d034e066c24c87810e9a475c82380e2874f03542c383a70f623a447558287208e392474043a78b0e40642d991d71c9240b212dc80f049f20f434882f50b0e0c0c12787f70fe620cc7a181d90f721244244864f0e761ccc3fd88030f221d9c3018f77067210cc7f187fe849f20f434882f50b0e03540eb8507049e16c42698fe70f6e1ec436587671d2203fc01682f511420e9c45b887e849f093c2b382f5092a203462f424f85ea161c06a869110861aec7a782f501aa161c0eb86bb0e1e0a1c75585690ad61a440f481eb0a3618143b486cd01fe03f403b823500b6096c12787dc8c0b0bd406a85870d761c3c1438eab0ad215ac348830303be3cf462e831501560184302823504b63e8c62f86c50912193c3c886a70c12181c3aa460585ea1c3c7558f3d01560c5406a8587050e141428d85690ad61a4418181df173a1224327888b208e1a9c331875b0c0a1e6a12dc72d05ea0c0c0ef802d046a1c2481b863f0d72198c054825a8d7715a40eb878b0d961d9c7fc80ff01fa00b479e80a71cad188e2b5858703ae035434883030e761ccc3c586cb1d22129c07f80fd1d560a1c327802d046a029428286230f21141e17a883d0b0e0354348830323aa46d480a88331e86173c2b5864f0e761ccc39c87910d963a443d785070efa3aac2d5802d046a0294311c6230d751fb60c582f501ba07bc0f5860b0fe60c3439d873320223a4480b8153050e180c16482db0fd920f6678883d11223a1424a889e99e333c43f387f31d0a12544074cf199e2353c2be8d209a9f077c41f87e11f2222ea690c2f50d2a20347b748b79f2e3ddc1428de3239e411c3b0875b0d6e1d3c83c84551d01229e0f781eb21ca0ea44538453116d33c64238cf111cd347e196839a99e3125474288b08303057c0c04af9a24e38bc57c4c6d8a7214bc26b4c6b8d223d32634c2b305ad3196076802a973b0f040eb8f1a967f0004006813c9673139c71a498188223b4a3aac7550fbd23b62eb84131da114a628881eb09de18bc2e185d30ac2135a293c5290952149a474c02f1671006e00d92728a57006c29548e580363f12470c01b2479237e00d91c884bf006c12f4531803614c246dc01b240d236600d91ea91af006c8f1419580360652469c01b2371234600d91cc919f006c7bc48cd8036) (ReplayFast.packedGroup 6 0xf164ed8bd086d30cb457c435f8062016c1168082858f4824777425b91f6114c4804259975610b41e240e181c20ae412c40e181c2300c84b825920be0f1c1f2848504b612645cf8c2f18460b1c2e2836884b70f1c12c80e11806425c82f825b079612140de8499058e131c2e290ff082e30d42928b4704520d7c112441781c2096482f8c0304b60f1c1f287a10f3e1d243c98323060e310a12ccbe716ea05dc12c8b75078e127c0a6897a84b3038412c8389180615c411784df078e0f9482b90290dee044c36b8c7f082d09660708c030ae2137c1e383e5090a12645f382390c1604d481784271f020962305cb7501c2300c2b88be70472126433b866b0c66137c1e383e5093e3e046218627029a25fc24589d88c070b041588c108ae30f1c1968beb0ae200f4852457181c2300c26e83c707ca0ca43a1869f172e417c30185710c1630e41588c0e8c1703848588c0309ba0f1c1f28f008c07038482f83c7090a0e2488845ad974a09dc63041b78e9a1dac0db457b9cc21d0408881190b9a42142738e6118e21d1c173907e882f0fbc1568f0485ef2eac8498b6c81c30f1c250832d17ce0bdc20b864506aa0f2402a864f0af641d415d80e10b5a180c01f8b370e8204443058b3b1652166458f460b846e412a301cc3f165e08ac0bc8031010516b635686b702221d2c59b8c3f182230f42ccc2c1023d15ee32283c90c060d5417b8be7078e0cb424284210c1615ec2cc827901c30f1c1f28ba1078a2c740bc823101c1166632283c9078e0cb425084a31dfa01541aa8be703e216642d69095165d193e35083c68c8b105c1e3832d090a128424f864f05ee0f1c1968c33082e2f9c1f281bd0cee0b5c609864517460aec62a862909ce17344404645962a08ac11b8bbf10022cca20bc2f717ce0f1c19683e5090a128424f8c170226007c1e48c330d522df21e4c4a109460d3a17bcbe7078e0cb41f28485037a12840d88677093e0bdc4ed82d70792060c60b8113003e105c5bd8c1102ee19141608bbd0a2220043558225165e2e8411483ef0d771b44623441789420f1c1968485093e0f2460b811305ee276c5f383e5082e1aa45bb441789420f1c1968485093e0f2460b801f004a044c0d881bd030619dc17b89db05ae2f9c1f284a3082e1aa45b686ab16de0b043228179163246f406792548c8b1284322911f13551aae28888788d5305dc211c03d1751105e25083c7065a121424f83c9182e044c0de867705ee276c16b8be707ca13ac58a822b046e22f45b7880116310f2617b8b3d0b8a105c5f383c707ca108c1e48c0c8d4f18a47414423878e0cb42528c3a879318a4273888085ef0f1c242832d084610840de867718d20f1c242832d084610845f383c905761a9c1f282b310020bdc5d58ba117362c7478480331d810bde17b8c3d167608dc58a42f7878e0f9417b8c11165e3c240bc805d046e00c4846876e85ef0f1c1f2803f166e1d043a5876b0d6e3c24594817900ba0bda353c3c7065a0f945e28b8f177a0acc59b8bb90e821dac78443c9878e1214196842108460ce415983c91d02181417c8c3d05821a9c3ef86ff0e922cdc83843c9878e121421084230d3a1d043a9876d05660ce41e383e50d520be46088c1b06460c94256800507911aa63a9876d0eae1aac1608f090fbe1a9e11590708d431214250849f0c9f31441598420869f143c1a74645878e19ac33b91148c833144626462398fa00aa305c4a1093e128c00e801f1fd20df2304c48913dd181e01e8f0a8c0b10b4740432b971e2ebc5d18ba1168a2eac195842d2111180e1e3832d090a127c251850f1d3a00748de45e7806e3f322d9c0f91f6116b61e383e5169516661e383e5179a2ec46218b4309d608b47c04595828e00aa2c5cc371f422f522bdc485103115d62e585cd09a7134c5d545738a9a153c5d28fa1172115c640a83c68ad3128424f8c1518a2316a283c4a1093e307c6288c7689a7276c5cd44d185b62f8a265c32d1885126619683c688eb06f425081b1030e2be2234c22f172d119e29984d688730bac8414435837a19ac25081b10cee060c31c8af88867284c2298a1887bb305460c83a118250f1e1ee83c714350f76243849f0926124451143c7893e125450a43a7807645ca1b4c4e716910d9e250849f0226046c1ee8c7a862b023401543098b8a172c2e68ed718350be660d842d18250bde11b808285b731445fe42c9837a06c40c142c788522cf421042c380b601745dd425b89b6137c5d8425993b63042128c47518f1080633a86690b3216540ac863483ff3ff410890fd03fe08040c988ad11c9077e2ba857b09ad067e0208ede82b317ec2fa84d682a7054c4cb845f1521054e22c845b133504768c58a5d08b6264207dc0fb138e114c4e140fb88aa4162062c0e901da22e203cc11b07ea0f22011c02305ea07ac03c8891018a07bc0f590e510f60ea444b881f08ae2272062d21110f901e601182f502b203540cf8079109a20fc17c873b0d96031407d80bf2266159c2be88470b0e16b428d888a818b0bd40f5807b102621ec908883a80f305640cf802305ea0354062839f0606077c0f5818b02a622ec3f08251017e132c79c86db0dbe1b7439487770d921b9c7c68ffb01f6047412c805900f601e435088210eba21ec831887f1eaa0824455836f1add09460a991330ace))) (q (q (ReplayFast.packedGroup 6 0xb1c60181a308d2004401e8c031f7a1d1c3c98389176215d460e42c797f2004401e8c031f7a1d0434e83cb034608bc5dd838907420cfc0058fb5096a004401e8c031f7a1d1c3c98c1d181906f60708bff19060e1463141a383461cfc00841a38586068c1638621062e0bdc1248135037a12840d8818321c50c5e16381a30e861a7c3a081110b16004460183cb09ba148c5cb82c301c22ffc18b8243181a2f9c5e490af05622ff42cc8be2862f128c5fc84a1077618c2163c7430d3e00441638c0307963b22163c1a317f20b0c25182c705ee092452a83bd1242033c4ab42f78e961b643a0869d0b16004401e813501c22ffc5d890af17560fd417b817105860d545d184a121c618141238b8e858f068c3a586d90b16004401e80e117fe105c5d890af17561ecc5cf41a38e861a7c3a0869d0cd619dc2f183c917de180c18b84b9034618d4161824917f203845ff867b03820b1c1c2826f1c860b6c5f990ab176d0b1e00884a10a0e438c0b8907a83470b0c3018317049213cc00884e70e8a1ea40d184b10a0212cc2b691690b4218842a341a38022178c205803d06420c4416384b5096e28dc0d183c6858f159c00884e70c060c5c161824909e61d0c34f83c917de1d0434e91690c4215cc2a6854f058e19142298e808c8b2f047d08bb28ae71d143d4874117f2004418884a30ada1bb41dd8854862f180c2c587430d3e0f245f7801109ce1d0418882c30aea193c5d785730c8a091c5c781e3062d1916008858b0aea45a431085e3094212e45d590e313b605c4322464f8022162c2ba91690d3a2fe416180e117fe12842518385174a0e848558b8f048e18c62298a4e8c071d0c34f801118060f2c764862717cd0f2600884e70586413403483c90a02300c31285248b7700442f184b9189a276c60985b98b9a41ec22f91688b172c5400844b9802204d419080e117fe127c1e1842509390d9e01c8e82861341cc00842db80ce091c7ab42c981c22ffc0de81b1093e407c24e401181c22ffc5f5838b05862fac1ab801105b60fac1848beb05920b0c3358677180618c4312832d15f90b6e008830917d603845ff837f05860d4c164867b0cd612842518c551906318c21683a106ae300c2dc85a915d500461848beb01c22ffc1bf838d05860d4c16484b918aa320c5b48c6318f60c4c1d080a7170e276c2068bd905b62e34610835706ce1d8401a81e7180600440308c4889730c245f582c9058603845ff866b0cee12e45c3840d06ae300c5ba86310c4a100c57e44b986122fac0708bff06fe0e34161807718ee316c84e8b63074215345ec874d0f4a41248b6430997d603845ff837f059231cc6378c5909c2153425c830918cd12e61648beb18e60b0c1a98c4b085a0fac8b68beb059231cc33584a10cee146c312863121210c26161835318960c4c0708bff170e276c2068b83061230641ab81e718060f2c25c8c1c898340d4738443589821bba18bc5090dd90b6e161866b094219dc2518ae508a618d457e42c981c22ffc0de81b10592313c0c142c985b6308c0708bff09420c5c57c841d16f605dc1648c0307120f2c31583a7056e2e82164c2db05922d543198c3701c22ffc8578c3d058612842518355186640cc61d431781c22ffc24f85fd09390b2621a85fd086a03845ff90af05b630f425182c3062e0d54619842d09420b2461d841d16f600d42c58c2302ee1ecc4e186d3077a1af40614317886a0b2416d80e117fe10745bd81bd0cee300c1c483cb040e308c16c862b02ee0e9c18b89aa859303845ff8435083a0b2221ac2db086a1a845bd443585b603845ff90af187a0b0c2508135179610d41aa8c33085a0b246118177139110d609a84348b17029c052858a862f180c5d042db81c22ffc85782c306a60e341c5837f06ae300c1c485bb05b60c5c1618077213a316c6338c7721560e848298750862f0b0c0708bff08320d5c8578353071a0e2c1bf8c030b760b6c0848135037a12840d883171896314c2d481830bfd0c5e16180e117fe0d5c8578353071a0e2c1bf8c030b760b6c084811b062e00d41c481e30c0a01843ab80110db2029c265c7b3184d0b6e25084a316ce2d745b08b6316222d62161cb250cee2f9c335864f0c6a06f40d8818705b608dc250817915f238bc7c184cb17ce0b6c16190008c9f03845ff90af17ce0b6c11b80310d421aec1f284191f06193a35dc0e1210e2ffa327cc3d0c9e2dec35986d50f651a860708c4f17fd193e91b9239187d191683d8b9a8c6703841c38bfe85b70b6c5cb460b86b6143c2a3457182ea41ea268c4bf0a8d1266250849f217111d60708bff17562e1c5b6442781c22ffc5e5842718862e341f48b8718f5109e5e580e117fe0ffc1f58b7b170e30f21e3c4a1093e30341e385cd0b96134216dcbe705b60adc3148c0c85b719dc33582b70c6a2c942138475037a128424f817913aa26441188bbb0f8a10b416d82d6884f2c940bc84750cee109c33582b70c6a126407084a1094618a44de89c70a8620945854499856e3032213c2b71806425c85882b70cee19ac319822908ea109c1f281bd164a05cc017849905520b5c61089ab02320b0409e86bb177512668588b2502e600bc601822909b63b3c7cf8bba860f173416090851ca60c1a23ac1bd0362061a213c475082f0adc33b866b0c690f1e5f58e831819) (ReplayFast.packedGroup 6 0x2d413c4417a0de482c35c43f58abe0df21f0c03507bb0b043eb41b791b2120209fc11b033a00d40db86cf027d0f2e01a86bf17b90f260ca837701790f1e65f8d57033a33ca1e2c1430292039a1b5c8d721ed0a765568559072d071e1e69120833301bc03581b080bf139c01c85cd062604642058e6120f60dac3a08747038e3a0c0cc81110f26421414e85ef02ae18fc341865b0f9a1e54905805f0dcd0e4601985b28713136c906436b88161e0c757902681df03bc74b433d816e06c2195c57d1e6500460088ede833f00440cf4325802214a218bc01121dd0c26008855285f300441f042f7802244d2164c01108950b1e008912a858b00442ed42c38022174a113c011044d09e60088e6284db0044759420d80223f920f3c0111da9070e00887d8838300442e141238022048a0dec0110cfd06c600881c2834720ac8b84109a4be2972070c44d137102c6058845b08aa2962058c98b089a263203cc037006a33ca008c0e117fe0b0c008832117f201e405880bf007204241aa826d041a159c0d88b6d17462e1c3ac81a31d4a2e9419587411f420b6c7259235172106c61618079016204241aa801100720c840708bff03622df45c382bb055e3134612842718aa304c2e886a68363004419081b10382109c1f481bc836306c400880b10072083475287410d3a0b0c03c810906aa03845ff82790c0a3a0424c8b87055e0be20e0c1b1002202c401c820d1d4a1d043b58f09037a0ad40f38011016200e41068bf91d4a1d043ac84e300f20c445bf8b6f171a3e8428485cd20ca2dc20d8c2c3016202fc0e081b100ce0b24086925484f301e45b782af17710966258836a841b09b403c820d16da09dc5c5420d84da03845ff820d070a4282106c20d04da16b40088bf9016213543a0876b0d3a03845ff8c4f170e09b4161807902120d5415a90a9174611d42e590ab04b209e2136c011041a2d2a058c0b1041b09b40708bff170e00441f48bfc834701e400883e908e902c65a680b11806068c008830917760ce41908358816302c4161835517dd02c60d18011007e3fbc3a081110d3a03845ff863304da2e1c0588c5b041a18145e0420d81c22ffc5c3863318b60b0c020867b03d6019c40082db057e047c60a81250c4502c60d18011007e3fbc3a0869d17f242ac5db8bf90022068c01f8fef0e821d3434e83a1041a044413682c30cf6070416d80b11c8509e683682f681630b0c40082bf00ce07ac02080b10056044c092829b17c509b603c8b74834701e400881a309c6139c1368b6d04f22e2a136c26d04f2429a136c0e117fe0e445d741a38c6601e45fc801101c22ffc0d18c0316ea42c41e58b87174a0c8c3a0869d04da2eec1d08259067509b600881a3180601e485883230e861a7c1e58c35173d068e16183550c66010403c8bf9002219ec0d1880105b60afc1368ba3174a2db423a832307421d04088874d023e418c5cd8b91024a02c4469426d85860b6c33d81c104da390a0d1c2c306aa0b140d1827517450b1613a8b8e834718cc13a81a2837b01e40708bff215e0aec5c241a397f200445d283231cea42aa03cc011058a0fd45a581a300220b141fa803d00f20c943a08e4b0c6603845ff83851f420f0c16182c706aa0c845c8832b175e2d14818827f05b5068e15b8011007a0b1408d83f500f20c943a586d9027a05c437c86c30e8218cc1b281a306220b0c23281bd16d23c4c90580a501862ec402a80f324a901e600882c507ea00f4192874b0db2132c008803d058a0fd4192874b0db20b0c16383550f66309400882c507ea00f419287410ed61d3434e8bf9085a0e84106807885ef10b41d0833c858b068c60680e117fe42bc5fe420d896a12cc17b41a3858a068c00884e7007a102c1948741041a0e245f1420d8e9a1a7416182c706aa2fe40708bff0942127c0f7829718a2141c626838509da15a41e290ab062e2f142ac88010a220a8426b41a38022139c01e840b06521d043a682c3058e0d54250849f03460b141068389078a18cc5a743c597f2128424f856920c60f741d08640871316e4008420d83460044273803d08160ca43a387930e961b643a0811101c208342e6907b02321e0c14e85ef038e3efa17bc36b00160cfa106c2c50022139c01e840b0652159c3a586f900222d440088321041a3e841cb826d09a50b1600884e7007a102c19487410ed6172c8bf807908ae45a20d1c01109ce00f420583290e961be40f082f70712068c05f856700220c841068fa1072d08365c882a917a1068e0f1801109ce00f420583290e8e1e4c3a586d90e8204440d185cd20f6046420f8783058a0a742f781c7060208340cc8f8d11062fb4396438985ee0044273803d08160ca43a081110bc60b0c163835517f212e42dd87590c8a200415f90850ad23e8418bc3c517b50bde00884e7007a102c19487450f521d2c36182c70a362fe407080a51cd6169471580c2858f068c008803d01c22ffc6018fbd0e8a1ea41638fa1070a0bdc119801109ba2fe45e9831718590bde16380e117fe0e141b28bf9002200f46018fbd0e8a1ea426e838905ee320c23283178b5239aa17bcc0318920e2425c862501c22ffc163838517f2004401e8c031f7a1d0c34f84dd0796148459c85a90b9a141a163cbf3058e2fe4008803d18063ef43a287a91cde3022163cbf304ee)) (q (ReplayFast.packedGroup 6 0x1d666688dab1b4a369c6d987591b511d762de80ef0216495424f8023008a0d5400e90f70a7e2be42de80ef0216495424f8023008a0d5400e90f71f560d5c15b9255003e00742dcc815099a44fa255c0ef008a16f424f810b0046164c25588c3004a22fc400826b1c45128669f8d411a66350c2a88d3488fb35dc6e486051bc103be41085bd0eba0b6c077808d012a0d5c1aa810b004611f40be817b028600ac89682c70cda16fa23ec271093e3f1c2de85370a5a14fc35d80cb08f90f5e085802307ad11f605f8b57093e3d740b891ad0216008c015870f022607140d485b90b1e135c2df85650d020e1c1ba8783057a178c30083e508fa20d43748757231e1254250483590662d2c3548cee906735b41158d3c8f07044c0b882ad02624694695810908fa10e621c8aa905ca2b5a23ec47d1b4a2d2c2718ee319e5128625087831f81208613e85bd0eba0d5c410475d8b7a127c0778593011a0254461810b00461d74417c801105715bc40cc3c50d751d7601288be8a130fa42008d2481df16f41aa88190a7e1f14085802301de010424f809f003a43dc2de83570a7e369469d8e2f169503be40c80ef04fa16f41aa835705b614fc3e28d6b1b5636946d98d3b1b4e33440308509162a2cdc3ac87410eba1a742b180bb067e3a041cf842b103d20660778818904b44fc57c4821a0d20e5a40cc5bd060a0b6c1ab85370a5a127c08582d9036606ac0cf801104fa15d48e540ef8b7a0d5c1aa85370a5a14fc24f810b0046164c25580ef013e0054020827d04c6135c40c856f0372112440fc81515f12066255809f0086200478e82a1057a17dc57c48179b8a366469e88871a2120561cb837d1027126c1ce46cd85ae443444c410b819e042a195c6cd03d60b4a06fc02b01be2232085c57d0656445c085849f05ad042e067810a901f0bb44f3410b8afa07bc19591170216127c2de82d905b6019c79f8261012222fa406ca5d148a0bb44c5480b85d60ba44e34807890626040db46dba21a233a195c6db0655200e30b84428fff0bb417089ac8ff729748c88a448fef099413e412d825a06c2195c0cf06551fce001823116450cae195912e8f4b1e944c5432b8656170486747eb800608ac5ca447185d20b744d2432b8afa44cc7ba88010b4203cc875852d21ce14fc1ab808901220d5424f91ad222e112482a832b072e1fac242826b056e0ad415484710a920de4301802b07ca044c352855f0fe11a966918cdf1c0a37c46c68d7b1c0e380401a80a509c217343524471890a135c2e285e108e249bc1be83e501421fb43f884e306461d2c3a286c30f5239ac667803901851fc66758c2b1c3a3824694805f1be91fb66918cdf1c0a37c46c68d7b1c0e380401a81190a9e138435247eb84fa3dfc24d8af88fcf283c1728a068f7f28ec51682e114811eae3d589be8ba317444c946578d12195c3df467b9126111a1ebc58f0cf508b66508d73045a351a013c02707ad1f8e067914a8b7716ec0de452b8d2e14aa3f0c5930a251f7e0f5866f09aa070a3eec53709ad1f667c9835a8b8314fc2e047cd80ce1842311c66f0c451eb60a4814300551c6e2ec858e8abf138c8cf856c89831c6c3d6447d9c0a2d2c6ad42f9806e13020f3c00303cd09460de82f9058a09442af43f1832a11f209fc3f1027d1ee67f989ea8f6706cc05e88988f630f7c69547ab94960b8c55745c18d2e499c2e047a5948a0b7c51947a1824605423c8c493092227d20d1c1a31fd51e0e31f8a3c8f030b0c300477789ba428c191476f807a32ba335c1670cd51db651882e114851dae69d8da5162a468c3b4ce3306b11d766a08d6f045636a23adcd431b763454425926a80fb00c403e475793e6279417089e6890f121c51147558246083421247539e3a0da23a8c4bb098e180239cc2ef05d2283a388c2371b5515462a880ab07422de4855455f8abe192a387c15f0056048c0c147099a1636246c9907b1b291a9618986a48dff109423891a48dd328e452582e114e11b9e15482d68dcb150c12a43a78a0a0e9a36fc4dd09b2370a36dcf651ed2026c1c7854306c51b4e01e8cee8d9f13948bc46cd89aa0b5a35fc4d51ee11aee0dc81ad03051ae615a81848d432ab41cb467f881631c233dc56509ad19de322824a8cd70f44222465b9fe20f5c06c464f89ce13ac8a28d668c8b1444113414182e60502320ca25092a122451046338a1e408a318c67903761122311c56511ad186e337856509a9180e1cb839d06ea12722f7c3730e0104263f781088273137c09c45db80d60892255c01d0955174e47882df1221174616f8a388b87252447c82df127912ae00984aa8b773e6430d84d68b73057c8d845b38572455a070c0e10b5b26dc22a8ad2896f12dc57140e188b603822ccc94912ca0b8449e458b8776255225cc4db097115d6266829c8ae711c47bf45698c4a33a22a9d26f072d14a656a89cd05be2ada291cb05092a2862283c491144d135630e861909ad096e618825a89a7065424044cb8abe06f225cc5cd1e050e263138388896f2abc17389be8963496c90a44ab803e234a251c125005512860c6863d1f810fd646c83f4837f104c222410d835e06fc086449f8cce19d42df43dd82ee0f7224cceb121be48aa23acad105be2ad2234c4e920ad11963d484aa8897224c22244278cf219b431a441f8172) (ReplayFast.packedGroup 6 0x18c2b98319076e101c15a810d056e45ba070c0e101620ba416e844d134d101e2fe82b50b71036612880170956008c043827d072e158c83488d300860fd4310852f18da05642e280d90bcd0fd6614863706b2223c0ac434d8c42008c5f28857040a49540348063069a0d643ac83b707ea07042d682a9080d094600b84ab004603bc3d287c504a20114102925511a62264034847106b1094604387a5072e005c25580ef10aa09f483488d300861f1418284f90d32187c72e920304a11e9600b84ab0046021c0778db319a2369442b803909c6011410292550f2e0c9c03480631ad61d041ac8da7076e1a7491082410c0a20541b58ed11b591dbe8ed809e8ed700e43b74769806e00ec65945e1902e2d2c1948d4d210234e22d9c5a90a0641dc37845738c260f6487b91170955155e1bc8c6c89a320043b444818cea19c42f088c488e3488416d830989aa0b6217ccd4b2086370a137c3970ae60e72120c4c709a104363d2847115520b8c4db40dfa2ba16ca06cc2bd0bbe34aa043c0d9010e13dc1a98357008e30a493386371d760e2c2fa8579070204340798089208a445c24083d907b609040f4826f05760ac409980de8483090405880e105d225ec6f282391a8d09066688db11a760be46d4410d8046027c3e684d6810f021c06c8241021a445c2ab835907b214bc316862f061205640f4855910ad155e12080d9010e03bc1aa82770bfa03cc42a888f0aae07b40f5888b0ed60ae44418885178d155e2fa801a810f09dc043436799a236d46d285ad06cd021e06c863706aa090488b83d90122188442b85570ab231b42e285e707ca45bc2e18151093a0e140434559909221dc40d91828aaf155c2ac8f45111b0b6c250424181b209042fa8023111a0d6406c82410bfa17d4011806924aa006c447c3490a2e15468d180b0848303648fc86370a5e03bc1aa851b0c4201dc2a882db1122223c0f8925500ca018c18c83d9076e225412045c39112469a2d6cf2f1b69090612085c30a5216b42388f231499223e44880d90c6e223c44acedd22dd224606c863707ca09dc447440799a236d46d284071b2d223e2978621111d154600b84ab0aa2234c447804322dd1546022826f0aa1223e01185e70b8a006a17cc0a705f1090605885ad0bfe09040ec919b22bd2236297801a91130ffc1fd8dbe8bcf179c65e8d4d06ce34f22f3d04319a6179c6e248878fd233ba442d043080233ba3f2d2290fca100c6f4482d9ae637941178d468ed7334c69e8d7f0ed620b2441c359068602c23b5c76b1b8103ee1dd80fa9103410c6a3487f91aa36c43128db490a33fc4428487d94220ef4486487b922e294c1e0891690071804820880290f323141db4869915a0a4a42cccd3006a344242acd43208636ea429c2ed14d920f607588c287e735341f98d4483cf3ab40f345518f2e3c32250c4a1208636dc6dc8d6d1b7615446bf476b9ada08bc69e450f9b82410c6a440d984ee143c3e280d906ae215a287c0ef01b23b2c288850f0a1a0d5c1828f1d05b206cc0d59117002220f4022875b09f3096c1e08b0a81b3214c27c83530ed60e0442a81e904de15e488b804701120da406f80d9031d21561a988552346222408e4855a22e1f3c1b4476b908e13e642980f30ed609bc27c87c51b4a33446d88d7d09ba42b227cc76b09f207a4429857909aa216488b82d88ed721543e2876a90cb087426b485590aa07ac429885986b2445c28b90ff0035214e255885309ee0d4c023809f00ce219413788590f8a369c6b58dab1afa15441c08da890b3008c2bc885890cb214c023809f00ce468c431c32d0239216e6d68cd11b5236bc09f8d0e90a7214c8ed925490b3135436d485390a61f1442bcda5208634ea429c4ab0046214c0218eed05562264169485390a621568d18fc321c5214e42982ad04e6492c1ac4853802e008c15e82a1059a2094428cee90035213e175895a909b0ff46884017802e3b6a40ecf930a2e2072423c3530ea51ec61f287b0907b3bb441e483f89ba20fa421c7131c82411a41fd0a3065120f625580430db520c63f188308fbf199c3ef40e38782038a38cc40b0e3120ee25e88e0906f133442c4835904223023edc8210fb51fce3f98be48fd71fac5f241c78c92071a0efc7e303bd209e1df8f3c810f191c04347e38fc6008a410d09b00451fc604b808f0136008c01541e7840e079a2aac1c9116910c62478430860715541ec40a38606028a3f6c3f7207102a60f280a88d17161441346558d1619523c1d10d117d1d766878da51a76434c6da4709876a3e4a077c57d01dd1bfe17789508d4b399c10e910089570054743437da00603c2077c0ef056a03bc13a837d093e16f4077853706ae14b48d6810b00460aa415b839d0aa6178430184d686fb03bc13a80ef056e16f41ab80ef0eba023425582db008a0d54154826b0d763a5c1cb91a5090a10941f2849f1f8e05c42d086ff06fa028401283e30b8a1a9438487f10abe153c6c78d8720f63422384c7090abe153c68386a90232362c31491688e131e0c3848d31000a1a9a3c1c6a902323682352c3e10fd90df608580230b4200ac1be81130a921a942af87f10d521c266828cbb0e1234c469781e3014a139c03088828d4b1a941f0cea31a2237146b683e11b311c2e2e6870a8ebb03bc13a875c8a13142469183ed1c05))))) (q (q (q (ReplayFast.packedGroup 6 0x13162778546895b31b4255c55d0ac2070217ccf1d05f111e623c8636890f432c22444798576068a239c5f1095a17aa238cd611951115e3848efc88971b4409d44458e96003484643d9829e16521e4c38307610e3e1de89c686d715a4676433382160cb447c43198216008c7d5859106860edc335835b01d20ccc01542f99c66432c1ec42219cba38cc22184450a2a432a0b5d21b043e3e4c110816b20450a9e46283b0833f0f04490412d89261244243412392be23e422b8964821b0be4082c3bb07822572077c0ef020a113c22b89b6820b26f42288ad681df2b6c4dc845d15a503261ce83c9093902266b183eb1abd01a60c6846a80cb0d148f640178b7236c2002c005019e019403480170cf20d540dd844901de2fdc27c8edd0bfa109a032c069002e00141ab827516ad005e0028017019e008a00bc005019e0014020809f00ce0224034801706aa18b4317852f06ae0564265827500c90226002804100d2005c27780c901de0d54910836b00d203bc1ab844b04ea001200bc00508f2005a032c2710941005e00280cf000a01a4064835506ae010400b809f0022019c0328edd04ea09c40cb84a10936067a032c10500d202240028041013e0194033801106ae09d48b786210206048c150810d10ad048e18c82a6820b01a41aa8089000a010404f806507b20044310835707ca10a4212847318a209d4081c81708e22d2c3694089800a022408284ab01120e3c0028041020a01a4077922101920d541ab8af922de06b40d5836b0b6a13cc29d9199178502260028103025a048c04484ab871e3b72096c00504ea04b2064c0c9095508360ca8482825b01a40028103071e0d540208af9041a03240968088841b01a4077824106aa0d5c00b820c871f0e3c0028479820a0772210c4c5078227121c7c069000a03bc910835506ae01040818755011212ac04f801100ca0e3c210827500d203bc1ab844b89f22152210c44b079a43dc42884110cea16b21c7c005008201a41ab81030eaa022400884ab01de090491083550852109423983e306d613cc106408981120332106c8251e3a43820cfc4790841040e0da8103033d01a603480cf0009038646c847e814316a468d4069841a0014020809f00ca028418c806907b203bc2ce832d071e03821a6c5fd08510836002804100ce033c04f40e181c20d342ff412d841a112a050c12d000a0e3c07780a08ba319d430d42f992da0ef4578412d85f21672094c12902590be6002810b04f609d417c45b98b5236ca2d9c87b10a916b61c983b72485143e7c18d3a85f3215c42a850f05f216a4063459d800a01043b7457b8cf219b431c457588aa2a322b9cf411bc9087610e801a8ac736942acc4011a1d132e2ad84ca8aaf0e1424d8f7f04f90f4e24d83d28aa3216401e8039196114ee6dd8d431bba434c68a450b824a4542262c8ff077623da134c3b307623f7c0d681b904d10fd61fa8d1088ef21fc4ad44719c8a178220bc03f0ed10fd61f68dbc87c311dc7ef406380c637046f68d190e32367a1d6c5d10f550d9e5b98be1081615ea191c26310c903ee30a87828187131425e8574810f18747ad4005800a0d4c1ab80c30c6e021c07d911707b20adc2fe8621064603841569218864736cc6688dab1b62369c69d84d90b663c4a07dc00506ae030c31b85fd056e03ea070c0e1021903ee023809f00ce0d4c1ab80230ae6154206cc4ab21ed031e063898f10a6291a063d0cd2449030e0778087000a02861ab88470f8a36cc6d58db10b52024619690c680c708cc6b48d6d1a061c646bc405fa1f244fa007c15923f10016002808701de003c285805f03d2461c8fc85fd0c06056202fc00500be445c007850b0cea021c7be806323f20d54224855922c60562031cf7d01de1f141aa853b1e3a21542ce80fb1615017e002800f01de017c8c382b723f1017e007835500460014285805f23f205642ae855b0b2e223202fc08710aa3df4007835501de1f1478e84f8801f003c88b800524ce021c0448367001e02240488005222e499c33a80871efa1f143c191530a75003e0029267010e12ac1ac8069013e01147be87c504fa0e5c2ae91ab075a3f0c40f4005810e018c07980910112445c050862101b207a41fa83550a5e0f641ce8397090a031c76c82b508e209ac15b82a922de043402f916f07c2138c20b8323001e0014089874b227e1b0c2e280c31d0633721f0cd1102ee0f8220bc3110d52340c6898cb11a0e018401c841680bf301466d8dc31b9237bc68d805f1b4111c66d98cd11b4a00e427183270e961b0c837840784d635f21fac0d901420a7615b863681b3018c050911701120244043913304fa03642978397018e41a476c924681b330a431b927706b20fd444785f50539031e30a90ff0aae1e0a050c063222e0224079808701de03641028367244209042a383551dde143431991e705b21f146d98cd11b4a369c3ac8d6b0072138c19382b50e821d2c687869d0d86031c30280c31b5e36b4050881520f90d9e10281e906b20d9c3e283970dce187430f926309a90d9e15b887f1b6636946d58db10b5a0d9c2d484b30eed0d366d98dab04a316a46d840d980c6022404880871efa1f141cb827d0ac602ec8348783248e187c3ef8af9103e479c1aa833480c7021c01184ab002e09441a680d9008a49543cb806900ca) (q (ReplayFast.packedGroup 6 0x212655183c112710e460d981b90721211e26a881e8bc321f41e085e110f920ee47983c10931209678c887a814b36946688d7d193236d40528daa903f0d2c16b481b84223f0a0b4c4c70c3205a2073c0e7102f22b47214315812a0c522dfc6670b7d20568278252901b00140d1480b83463bbc264460b8c160d8a3fdc4d509ae23142998219068a14623f3c1d721d91c6617582e512750ed61da8f930e3104fe09f8dd48fb7231438047cd96020f044b245cd8b9617346ce47b98f7200d401d8cc68f7333ec01b8cb68f67328407c8cd68f57329c8dd8ddc8f4b18241db4195832a157a33dd123227219ea2f7c02b0c1217ba3c8cdc51696353232dc65b129d026e04d8777813200123b7ccef169634423b6cb13077e2bca1fac887162a0fd23b4c8d71f8d1d6622788fa84d341a4134406d80da03c229ac5350055112e22580828eaf0f041de8ac68e8b1e443dc452394e212544f945078a46124c2834723806600f4645471b9a9a410c6e2471987660ec407691768e232c546db46ff9a9a2c546e24671997a3e0c669428f851e1f6c14686750ce2039c092913a8db7297c52d8919148a47544f546979a86376411d8c9e8d17039c7214435886a07da32dc3bb0782251a052c4e7014918260748c648bc30eec4854391817a224a052c0a50721079e0f38222858b0b1476941018e460402223c163088e16ee33385ba8ba7004c8ef45bb8cde19d42dd45bf8cde19d433c85ba8b5b148c56b8b010d162ba22c6c3c1089a116c47d456d85d625fa038c80b15a20bbc038437b86f615b22afc8d90905155e2ab8756887310e43fd45578fce0bac16e8a088a771db452a42c982c60b2229ac15f00e90cf626a8f5c816702cc19e452b97d22c545ca4487873a1c641cb42e785ce2a8202fc57d00bd032606485e080bf3da402f447195720b7c56b443d85ce0bb455444078ba624521eac54f05a90f3e65880f91a290e3e4ba8a0712ee0b9c507437d8a9e2c5a1bdce65064d0d2e0dc87b286671254304405f80be16f216ac4e5165607ea137c80d234226dc1778ad68193032417486fe819323d4175890080e3202c4da405f84de032402f826f0a220614319861d02920b54278835100e23a5c15a810b030a053408483190e12104218cc7111c590b5629b82d4862f164c41e42d584de017c30e82d521b21f64085802306463c9a16ad0bd04df14fc02f8185029a09bc1a8849f1f8e101c084426f80be06140a681430292042c011826f0cea0b54084853706b63adc1a5858f00560f5424e80cb07390b5602f8407030909be02f8185056a017c0c2814d028605240858023099204242df8667238a3f1c75b834b005649b4138826e84430ae40c2405f8a7e017a064c5350216008c295869723a2127c2df8e4d02d21c6c31a40718216008c0b582210b2601c4333843d08e101c60b5848700e238ca02fc10b0192017c86287c515f2047417582e92436187c8ca8071071e080c208405f81921f1402f90e31e3a0d4418b405f865a017a038c59301d60f3a02fc0c90f8a0d6c18b852d0a6e042c011849f00e23e4c0398593079e053c02f407189920b5416c8203054201c444c84d706f60d3a02fc31900be3e4c0398593079e080c029405f89920b540c982b100bd0c6606880cb0f0601cc36d4317a436187c2c980eb079e080c0a7812f81a2014a064c31915f203240978351009e127c89c8442825f032418c811d15f214dc3f9810b093e0d6c097839d056a0c5a064c319023a2be429685370216008c0648351093e11242218487036606e482084c904d6080c87b80cb017a0dfc3f28dab0ad23afc19940c9863204743f98af90a6e042c011849f06b60d2c1a1812f073a0c5c101853b0b2616342c7837d0cb609ac064453b86322be408e810b0a6e1fcc24f835b025e0e7418b8203069614ec0b583cf0ba914ee57c8fc30b590c5e2648553044104be1a1834b0046034406581dd0056224c33d8783025e009c719883b062d11c62af8f1d02d6098c2ce43198632127c238852d06a20da4243cf1d090d11c624f835b1f2638cc0398593079e080c42b43cf8f0600944614319893e042c1e7847121c60c6429d8351082a110a29dd0e3028e053c011835b069600ac0658397073a0ad42ab4471879e101e15a84c8879f042c20390e3063214ec871852d0a6e0cb41f2810b004616841e784d70a9211c229dc8f113120ef46d543cf8bee0f3c2124407865a36cc26483e51b4a14ec27183290e8a1ea427185a11cd6101a38cc36f09391c261de870908b21134576471188b211344b447099fc20ef42298ae48abf135c46b82c5088511c6238855f1955065e00f8196872b38343128e1085e70bcc1ca81f68ad315a475e46e7857218da368c1631e3a408c11246c3a2b216aa354cd43162a36ea255c1ed095518ce0d781bb030d18760d68f1e8c3749444904605a2fa324a301c0ed1ead10466a18711193d0e6e208839a8be316a4293419f833e29b22f5c4f11ddd1786478892105da24522dccebf1b5516b63e28d6b19a232646d28dab1d7a36cc02d80f900fd167628892328a1f143c6d2438f871e2402214c4250852126c62841999a8e08dc6504197803a065c0cc459589aa0b52217c42f08c115a60bc8177191912ae25581588abb05a4726453b806600f464744f99a1e36946da907b1b2d) (ReplayFast.packedGroup 6 0x15de18287c48a8347e488544ff882e1daa27bc72b1f1d13d629c88de8897112c24a848b14ca0f34535444b93da27d41e68332888f0d9441344359da23b4c0958182880f00c47ff43f5805e112a099c1b502650fc68ba8dc287b7199c93843ad89c213646f643918a0a083a169c15d24c9076e3d882bc810f0b4c0438f70813302640ed810f030d02261f98088870b36ac6ec82331ae10d9e5f2836718150d162a7925c860719dc12a41898c9e062216cd10521762312148cfed1b6509de2e88f70833b3854693819d19d109ce3678d4b09b23522136c5a321b509066e18f831a9504ce0dc81330c11085616d87d883cf250449a8209124104fe59a8e20823b204c7bf886e817b02f46dd40f184223b9a056c65b07822b3a052cc9b01f2334a013c0ad01e1006e13b811d00363f74052854524ce15041c083b1004618dc12a809707163aec04784d309ee1884114827b04e615e4196802707b6056409f85010b1604342488d470a4a379209fc2b9027d009e1c8830280370474052854504e609dc01185790afe234412a809700360854792926706b242dc013868a8037047413b80a50a8a095404b808f049a09ec139802303ce006c31b8359098e175c8278e5d054a2e6405c8f5083cf047413b80a50a8a095404b824d04f609cc011801b0c6e0d642ec888f209d02f62008d14814b047405280bd0572485205ec0bd0afa0e0405284f504f609cc01182b9055a15e41c5832d06624104423813f1076216a0a4c9a3136904fe66a8dcd1a2a04fc6eb40bd814a0474114827b04ee159c01182b90772006c2fb85d707ea19c43b78177136e27444d8897918ea067440840a58afa0474114827b04e609dc01180a509ee0e047ee826d03ce02740c28eb50c3a095409a838b009e0ecc05e8533119a06dc4ad810d038a1a342bc832d0bc21da42c5814910822c220f3c277023a02947ee8381045209ec139824119ba372c6c28dd31a9a418c01b81e70ec1090613b827304f60474114857d014a0e047ee826d048233446be8da71a7636a42748037074210d2136cd4319aa37746d58dc709d200dc31481f70dee1bc435a869f2472327c1ab8bb51bb1052608685e90b1502962be811d045209ec1398277004609b404e81851d6a1874125835b014a1bfc039862904f609cc2b391190286052401580bd070a0dcc2e185ac84db15f413b811d04521aa41dc86ff048318a4120401b8af2215400d4241823a09ec13b80231076256c8ca85790afe2be43fd85c50689079e37c81f2833f062c7b3411d823a09ec1398277033e0d5c1aa82410a5e188401185790036079c0ac85c509421c6c2f383851111090608e819f06aa0d5c13982770afa15e47658e7f05220902049c49b012509061208699094214ac2d9826d06de192a148c19f023a15f473f835506ae09dc42582730942215c1c28833094a22020cfc11d033e14bc13d827304ee008c148857900361714297853f0c42008c0f3815923f20b6443d91c7068a02c40c28143029217ba1a2c3e5065a179a16ccdab1a86327c66a8d71006e07cc73d9236852304740cf852f04e609dc01184c90af2006c0f3c15923f2079a0cfc11d09da09cc13b802305220b640c2814d0afa216436d8459033d0b66011827704e6047414884ed0afa218c305429189da202c26485770a5a16dc26b81e783ce18642ce41e783ce167472181b921fd079e88d8e4c823b008c0f3811d000a18dc27a857911a2499c2bd8095011a15f413d827304ee056416c835307020a4216cc02305b20d12148d2670af618dc0ac86110cfa0ab4902888f035a0a4216cc00506b213447c9881d0d4a111a10ecdd91a8608e46d541e7823a001404a808d0afa09ec139827700461a642bf81e7043a0e04196838b0cfa0b6443f819e85b30ae43009205035206b405e91b0833f067c2918dd6843b008c13b82730afa047434c81e70afe15e40028359043a0cf41d68857100a0f0451a41e78afe15e40028095011a1fac8d1821d06a60e04196838b0da2079c40c82d91c85079e80d81e70d7e0f7c1f8421d86b213447c9821d24950eb63ad835fa32e0ae492442d9915a4364148411d823a0b64373818485b3047413b81a304f609cc01181851d6a18741b1814d0292050c1c0867d017a0d7a08ec277034615f413d82730ace04742f182ad05720d841b1924b0cae0b6445284ff075a101c2b4898723aa25c216cc56704f6178c32b838109ea09cc01187c50af20cc416c46578b7224144918913122a072c31f8656823b15f413b863706c613dc196811c830302340c04805804621448618804911f185440f4519826606a40c143458a32468c1a285b2842b14cc10a824c911717d4636485590aa093428b835890a3246422c892086bf2144084429582ea0d7a10ec57f0af20a54150821c910f157c24e4885892e17823d1c6b5001a020a292c4df0f461492441c5450c6d214e4e089cd077e23e223ac85308e921a6410886883ff20840ff487d813644ba251c1ef094521de011810b11950eae17f83aa900f236440346238cea188a432c401117910c60e584308d4b1a947e1412d825a311208ec80b023921661c5860a85470a9c1d982a30c11162e5e183c10b15215627684668bdf0d1c2f744d58c52256a16cc34b06110a5615084d505b222b414a485385da45321a3c3470f49))) (q (q (ReplayFast.packedGroup 6 0x34f2298c03f00763442251c4a30d9909e613c80048a57384c70b85a91c290b0e27782c309ad143e59f88e886531374194450989ce409c741874309661e6a27cc5b91b66326469d83b909ca0d4473e805d1b4d0abe05382588303004c00e818083bf075472d415383be29fc157899709f20ba4514854502a5077e53f8a9303be2a3c53b863f0d2621f449688670e6a1e5428485e30cb212544fd45098c6e054a27cc2af132e36ac2ba815310fa24b41e083bd151e2a1c2c891c6874b14c475d42af90fa077c5478153125a0f041d28545145229fc27c8185082236ac16e82af1df629ca27cc153074a0b6c9188a7310fa24b40ef8a8f0a8a28a41e08dab05ba29fa1d2c87d125a077c547815307820e9451484cf00c6406c77d863705620872267c3611f26018a1d2c153013a48544418361102a0acc77d41df8b82054e53f815310fa24b42678a9105ea142426784f910fa3c5439d87670d962a44347892d05ea1f242428453151a077c54380d7108a3e8c03b80bf00360e741cc832f06ca0e9419c8fc7250e0d843b4861706ea3b840c24509877a2a1c0ef8453151913e653f8a91099e0bac7b58a28899f27ec43e8a7f151e24b48ea8a928997107c12f44af8a36018a256cf831b4912ae38b80312115123e5268a5b148a46bc48c400380061e8220fc003083d02ce00180b28887000c221430380060c0a162c0030589065e001819688eb000c255447180061d52094c003025111be00184ca887b000c3c0442780061c3a1c2c0030c890046001801085ef000c17b42c780060b1a161c0030585089e001822684f3000c13c41c1800607020dec003037906c600181b086cf3f541e690b2864b142428742d38bea07b2145c00305160c920f6c00303da12b2096c12d0916124c24a8afe839b12540e6878d1d1e3ce2007c597001d0a4e24a87c880c7468c0318229084e0014169926705250b4e15b80631dce08a421380050132006c43f85b30709018e15b887f070a10f41148427000a018c15b8637008a0d4c04c802306ce0dfc4ad83b3035a0b4c30443678452109c0028063055228bc15b8637056a0cb43f2836680c70ad415b82a900c511b603287da80c708a4213800502e2018c27c443d884e08a40028099003616f2213c427231208f41188d74884f325c651823323110fa61f48f82867f0cfc37590f48797138c383871283430914777411b891e18f40c681cb0e761b8439885ed034211bc236811b07950d9e21c8a5d1572483c54843059bb2140c6e341bb837610f44d282e1136d06ee23889ce835f139426f8dea81fb035407e414988ea05244e3417f889e40ba001cbe506ce14ac60084270aee000c0bf8b7280070d9c2958c0106ae2c8c21384cf1816000c18282af0c662f843148179058226aa0bfc4cf181618a42958c01084e04d418281bb06ce0d5c0d7817f164605cc00189ab058212ba213c427099f14ac600836700060c1426787eb0c720d5c591863302f2261416082ad17c118e62958c010a8a18e2267c52b180218e41b38003040e0c141ab82b10fe62c8c3198be102f20b0426789848c7314ac60082b706ce15de001820706ae092c31985768a5714ac5f082ad0a562f841558b73207e2fec60584db0c4e15343e186f910e62c6a295c639057214aa31cc639000514ae00182c10a562dca31cc389181514ae28d81bb0cda06bc18286790c72060c3158177135512be1548be086cf14ac5f484af16ae0adc1b3452b856a1fac295454f8a9e0dea3f0c3b70bc11576288855c8b1f07ac2c7859302d21f823ecc60907651ec666d80f91bb51e9e15f8e788f47072c593433b89b20cea04fc09b013d0a1e2c38286847f0b8c104823e85272064149476b898e436411245b38b7a256a1d4c03b08d240a43d186f680fb08dc814400da052003403e42178752085a191c7e30b65008601083228963151425840e58136039227fc32109fd1c2611284c703d612ec40b821e854707640e980990fcd07be0f782a28cf708a44054631a21a207a1a3d1e50cf503ce07987088647004c1a340e79042039a164c1ed0645077e2c88ef723ee0d0c7dc91c50c620dc416485bf03be14dc80242178c2a085a2b3c4950f1a186439787870ace095c36e929304f91d8624f8fc688cf14f4233475b845200123a7cca301f2376207fc0ff1d3e066a395c58b0922043238dd03d05790cee2d483a11cde0cec3d346ffa4763b3491b46db847a18ac0bc8ece8bb73e6c735433b8a061d3c34f833b08a61482203c179046e101a19fc4df0b52394490942598e9a1a7402e83a104b20cfa16bc1b905ae176a367ceef24421652360c80f13e51aa61c68de68d4b032c011808d0f591a6643e801a87f310041fc8d168d1b008c2f7887a8cfb35642d48d548cef19dc17482ef158919de4d982eb135d172e15081688a9b172c4b0436d9e261bbc3a6854d014e0db4231849c8b77042c00d44438b76110a0a0c2370281195e11d887302e6195a338c23724d5196e2748031046e07da32bce7b0109193e3608e768c9707a4102820304c20a94191437b89c60dea30cc63f24e918460fe87c48c17093400245c3806e00c464445b7845220322d9c32d0b220d0c1ac83b121e614dc29691ec834b069407b81a08b5b494c31586291ac9168e2d4837a869b05341a6457f86ca21ba2bdc201076d) (ReplayFast.packedGroup 6 0x228c390410f81361e5a080c3e5080a3b8408040e7a4763ebc194406f883e22e2029c21b0c95000e0908801021e01bc09081ab0d56014c07381b9000604a415e400380de04842ea86ab00a6039c0978229057a438400185df064904be03781210baa200435583d68243014c07382cd0242091415e4121859a0484097805301ce14442a384f3057904be037843e8243014c073806f0a22151429c8f57044a059416682bd0406192c1524107866e04ba066cd971b6a423c6d24053837201bc1108053019a0484122822907d2104c27780e71a1e06ac0d9851102ce089c15f82cd020d059e2fb883482433d5c195863b0bd50336029835700de033416685d90baa44c48fe40cd80a60d5c0738d0f00de06ac0d98511019a089c11182bf02da0594114824511da041e64c8d971a7636b40178b5f03e50336029835701ce088406682451a7608a46878c99005e15142b48266819b014c1ab80e71a1e08840378511044a05b40b2835111da18ec2b4810f1fbe36ac6d683ed10a5014e073806f035606cc0f5805302da059c2ea86ab10020e1406683d7019604bc449405380de014c2ea822102de04ac11486ab01ce0c92029c4ef00de06cc28881eb02ca0b340298107024209147ab858f05ea17d40d0412180de13bc073851103d604840ac8597044608a41a34121859a039c090858f1ddd041e2eb9099081e0f8c26b855b036d014e0b284ef036614440f580530bae426420783e309ae0dd40db4053837a0b0c029851101ce01bc0dc8e430242088a029c16504e208841f480e700de06e40d5851100a6041c46183d704450b0e277862f00de091420a81a0837b0b440de851103d60b0c2b0846f02ca01bc220802b01960d2a220c2d1037a14440f582c30ac2039c2208443048e04ba221c1eb0a220b440de82c30ac201bc0dc866c888301bc0dc82450cd910fe2a1841581d63d5a1f4c24700090d1e69d83038ac612b2133cc9906a2369c02e90790d5a1abc34e86f103ee12a41a0842b06d10486114832481cf01bc09080e70606099c026885684cf07ac090806f0056039c7ab826104ce13b4279926c84cf3d5c0f5826686073d5c0f584f1009e099e01582610549039e1238245044201bc0f585450a7a08a409081ab036611ec0b6830307d2013c1a8802b068e110c266826701cd0d1e0278441082a0d1a1f4c3e9087e0d6a23dcd3b06d20fa46d290751f060ffc6da42218a2205c491f8229048a091c1108c991a7636d401884e903ee1bdc35a874920ce36941a890791b4d0886288923f048e08821f4cd3b1b5a0fa46d240cd819a46321ebc229003613e2195c4ef051617cc18bc2f51c850bee1b791f685cf43445808ad505d6296c4b181d50d1e0a7c57b861f10363f0c5648153040e035450b818b2366173c399865f1f6d0a7e2298b0084ef00fc391422d807a00ec64a41ef8d1e1a24589419780762d0404141058c361c6419540b1819e000a03ac2e709e9009e2c5845d12b5000e19680030a8a14cc2a18383004607bc1ab84f1071a009c75a81b7025a375c6f484d51b5d009e278804b06a2008c13d82710706032c0cb80030a8a0da2001c38304e209d413d802303de0d5c1a8804b09e20cb41c680cb0006009c0cb80750a7e061405885ff1d1608b408288850b1501d6278804b06a2008c13d827107060cb40658197004e0d5c0f78275071a000c13b815f1ebe01d40848e8b045a04b426987e5235a162a13bc4f100960d44011827b04e20e0c0658369032f188c87b402789e2012c1a8827b04e20e0c0658023004e00ac2ea80fb1e3a0a7c13b8368804f13c41a88357065a144402581ef04f609d41388383071a032c001802300d6009c0c282f903ba065c46c847b07be0af2013c4f106a21444025827b04e20e0c06580230bd6127c8d68f2721ee0f5c72690d906d1000e01182ab0006009c2e98277051f167428985930a81009e2ea85d10945000e011828f05f6007c0a1802703ba000a17dc02b02a2057c30e8074854b17547ab883d062e039c87d910a83df09d4152802306a2012c2788383076207bc3ec83b3054e12040da81b922c109a67ef8268854b0d44916414d8df604445908fd281d718ec17d86670b2620ac288814d01d60a947b8414d8a860bec333863b0ade20ac78785930da6167471982a3030a095c7e38557026a053421c8459089a124c56685dd161d15be31d82fb0cce150c787810b0cf21b4c30e81850ade3c9c7198fc704e216e40a683188da720bc31d46798c760bec333859301d63dc47ae8511054b1b4c33c86bb1e4e098413180950b2603ac0858023054a1f7233cc0430cf11b4e2c980eb0216008c31d861d030a3c9c13087ac8c77150c2ddc00500bd0bee2dd863a834f062c0d3872d05f503fe0eb80fe8cc344fc768432b9242254416e894085974404195420984121f1c33082ca8c9f18b423782c281f303e427290611cfa1bdc005864e85cf267c17682e689eb2a945624149877a052225dc4bb097a13d2258c09d0a8a12c412a44db83521eea1d4c2db00ce192c721423b89b608ec1d446cd8c4a00ec234905b0dea12cc3c98c1c8d47293452a844f149d19e609288c28cd319a433a91148cdb390c7ab464580d6009a31cc3f9109918ce06587f68b671bd425a86a28aef00c48b3457586e20a9a17ac27f05ea22b2298c5310da6)) (q (ReplayFast.packedGroup 6 0xf3492241f9878207e210ecf8f21aa3d5210dc49b23fd07e60fc8365122a24140e585a110f60dbc48e8915120a248c7aa831b0efd07e648a801b120a0cb44378393017e126c4919227123907be1ad80b106c107b6031887f01c9060604c8023030107ae1b98396829b0464160814c83c337046888dc51ada0c1c6cc41bd806600fc64941b7898612ea0d9c5790c6503f61e080fc8363139473541ab807e15da0d0c4f30341008600f8020834f487436741a587fe1a9a0bfc4dd0b4505be225874482db169c136414b83920692043c161010d05260a488f2827707ac2638225099a176435f41398ed6180207bc67d1ab5039652480e50a4629c44f980f7027229a2085c3c1001503de0c68695021624840eb92271d0a00a42aa83bd01ee100c52a843114ba0c8c53141398216248474283bd14aa16441b78f11076206d41a1810921c6052c41840e594da29c452489f30a46475449080991d0a438c1dd80e514a9039e2c3843681870ed4031404d89ba039a024c30d1e9207ba009c14f002500662f981ec80271a6443e8049009a09f4021804f00320054009800b073a030c24385530f5a0ae47b08857027604e4372831f042220ea09dd1311e1e21ec05682e9084104e6064826f014a410c1f94137892e1772099c211063d04be384828c82530cbc1ac4125a26e008c3ec4079883e1eb201acd0f00f200ec65f4001990a000404d801a800313fc0928c8506ae18dc27d8139025e0d4c09485030f72026c01180010c4204dc09984d90b522dac20985d70a421fe43cc869d1c8e0d041cf842b11da0f7c095921902760dfc67c8035198904ee2c585ff018a48542f0887b078e0b7405641398076343c01b84ff024a3214310835306ae32d465c850304721492099c001025e04cc09b8129085a13642d48503216a0d0209bcccd006a3402099ccfd006a3322097ccff006a332a094ccc3006a33da092c417198200d467a40b9a00602e40d840298d123e2401441219f26144c1db4117a3e623241e887a4822b0ec43ec8125090103d62e88630818b113455d40bd80c621ec0054059854e0ecc2eb85d90265015e2f081370841003606286ba801700346ee82b7001600341568ddc8017350c08a80f51bb200346ee80bd09f605b468a8bf51b36046408b8d7103d604a464f8697024205d438b813907da12ac37786f71baa371c72581110d6a175c28b8f931c6623a404284d704fe0afc005805900ae07242a4825d05320a6c32181a68253366c0948d4302da345405e812f07fa375c1c6838b06fe33546ed836d1b9904be08a8d431b3600140b8816d1a2a03d46ec821d205d04a60b68d151a86046408a80bd001a37741f284131baa04841a980051b8e05c47848bf107dd04866a180f51bb205b468a8c9f0d2e1f5208bcd9b02da345407a8dd9007608bc0fc86f70d6a045c14a8c9e822f05b468a80f51bb20e9c01d822f03f21bbc34e8115017a0d4c0028dc702e205fc740411581ea045412681151ae200346ee816d1a2a36ac1588120822b00346ee816d1a2a04541218dab056204ba08acd43022a05b468a803b045203d46ec80bd06a60c146d5862b20b5045612a80f5801a377415b816d1a2a02f41ab8c9f005e36ac6a1841120161bdc35a92390ebd02f60b68d15017a05dc6d540bd81ea350c0068ddd02da34546dd803d017a045436a813d02320ab46cd41158e8e2e2207ac00d025101f62158660801b05b468a816f1a86100c0068dbb17121d2c37c81e0801b05bc006807d06ae087203ec16d1a2a05bc6a1803b1b5605dc27486290fda37542f184690dea1c9417882bf0e3500360b68d151b5605dc314816f1a8613a401d84030bc62fd464f84110356003432d807d05e6376437b86f5022e04540ea80b10dae1e4c66a813b08e603d45ad8f8e835705d4201823a82df06ac0b78dba835705b468a81b3193e00bc0d58d711b5605dc2f184fd0552366c0978eff0fae376415f826b051d05be0b68d151b5605dc0b741b382da34546d58177036636ec0b7d07b02dd06ce0d58d710486019c0b6810f0d7634541ab8dd9055209ac6cd87a70e1106ae0b68d151b56100c0d98c9f035600f46dd83571bb20c1c0b741ab9b5605b40d58d14836705b468a8dab005e06ae1ee816f8552366a0b6c2b506be05b410e816f1a86376426f82b91bba18941558d9b20421f0c3de86f90d3e1c5c5da8c9f06a6371a0b7c35f02de375c1fd82b91bb905be1f2837f1b9a0e2c0b7416d857237746a18dab035636ec1ab8c9f06a205b484a41ab857237746a183ff169505be6ed8d43071a0db466a416d80ba371a0b3c62721b905963138508825f366c08c81350452327c0b9812f1a8605946dd84eb017a40a20b2c12f1a86327c017822902ce059482b41679b36327c0978d43005e046411484e51bb6059c37b81f282cf350c0b986d707de0ff41c58dd682cb1bdc35a92391fba371a097c1211ae209146cd8dd9193e3bfc094c2b71bb904866cd811904520b040908c9f005e05cc02d814d250904866cd8207045204841268d4306ae0b0408c81351b7622a437786f70df6044436b829b0966083c05e8177167d04861248dd90a36081c12682531b360b04114812102ee18ac17887210e4e1bec36b8b3f072104861218d711b56366c1248dd904520b0409a80bd02ee18ac1a982f11b8e) (ReplayFast.packedGroup 6 0x8c079845d0ed21082027cdc920ba35da00dc2b9056a006c0be80010c6e0d4404c8883035a47e41db91130016178443d810d0b16125c0cc8dae807f0cb4096401b807e006c0c280470302000404c80230d760c6c213403f8036061402381810132008c35d842701360e0c1c080bb04f9006e3738099007e013c00d802309e214bc1ab861d1d1a2334889837706f20bdc4688c6d02b20f6c31a403f809e000404c80230dce0d5c18d88cc80370aac15682590309000604c8023000213c41a8852f06ae0bf40c28eb508360dfc01f91f900363bec1ef8886807f41d4443401b807e00041a883570c3a061420d84f1009e0dfc1d9838d026a3ad404c853f0a8a14bc00d82fd0a36008c0a1849d11b2120c162800b0d021a342c585e1015a04340e584c904fa081c12b8137018a21243ab82dd0ffa251201fc00106ae1ae2000c637000200fc15d90f0807f002c31b800105760acc77d92670716474c1bf803f013218741b087011c66209201fc0010c6e1064027837f1d760264011808d06a60bf483a820d0939000631b818501360a3420c837f1d76136c241921506a60bf41ef85d7086a071477d9267071647841c680010d760edc0468099017a081c0e187090d02095c0058efb24ce478404c803f021a02b443d85e1052203142d4856b1a9233646038dce818b031416e830b0e6e1ccc38f87291fee3e34565428d8c6e106424e427ba33a32b42018c90834f22940d3425d88c60ccc24589f484b30d5c31b423f84aa03920b4ce4d02d605a4768423b8c5a17d414582d7062d08b60bc82f083db00140f683c5000a1aec0f6c28d062e436440041e9815a213c43d409b83fa0d5c27e82b70c6e1a6404d835303d216f4002808d056a1aec0f6876b10f20c3210fc0630da203ca105c67b09f107b631b81ec83f706ac0fd41f58eb224020f2c45108ba25a20e7c95b08be108207fc3c101fd05560ba8d0e81e32ad416e8ad0819f0a5421940ab8aea119a054c22d19e9028e0e780a281031854726407f80fe2bdc040829e80ff285c5818495015627340408b0100fe0a9405482e515aa3e3c3e4873b019e03c457d40ab82e2020486340a9960602a450b8ad500fe0a940408b0105d61a0c43e896303922b247c787350f2a1ccc394873b0dc218fc27b823b1f1a3bcc8078c87210a130473540a9892a285a040cad5142e2c0c054882880ff2b540f281550156285c43e89630a52020430a8ac9031601fc58141e582aa12c4055415582aa2bdc14f84b103c905560aa81e5939a079422f8b0082ab05540f2cb03142e02a41494155942e2c040aa873b01e22bec0678293160503c63c5887d142e0a6c245818d01e2162a059c2c7016609f20aac7a3142d052e06a8fa881532c0c343887d12c602a439d91b2815321f42c58877029627342ff80a9238e0a942a282d88297125443e89630b1621dc0888af70402052c0108afb007e03a43d686ba82971b840a584308223058c73440f18e62114c57b834323ee4a1c1b283c308d5033e43e82fb0b1502ae43e82e68153258c03d82e903aa3c5439b873b0e0a1b2c054896300f605c486385ff238e39a48ca91bf22522adc0a984af047d02a64b18ae70b16397a051c0d50dc5020606a80d702a603c4573407f83aa18fc4338fb70e6500fe04c8e310b15001e00380b104f609c413a803f0b420c8c0c484050a621dbc3c8821f03f6434c3798dbf08ca370a01fc041000a02c406581710136008c0c4808d0726002c3d6802b234a1f94089858b0ede3b8c1b7812d1b7d001e1c380cf0046032c068827504f602c40c482710016001c03f808104fe028c00280670f5a00fa051c1bd2086352c69a83cb1a81020600582db1f2606f48218c931a6a350469f8327015609643a0407f80fe0d54250407f8622002c0c481bd2086324c6a58d351a9a350469987b51a6e079405583cb146e016c3a0837b0ca21934054869b0e9a418c1df807f0102441c0aa820b0146171c376400784ea09ec058818904e234f46e18d7f1b72001c6c883d5015607ec3778e4b0e9a0974831827f077e0e846db83551f26326c3e88d6c807f20040338783059e0af2003c275016214c401f827504f602c40c482ab064a08a40fa86ef02220cac1238d991b8a36946b682c1000d0cae018803f0162326a192c0b1006200fc64d832381361a94002421f9a9634d41be8d3c8243241424a892280d70f8410f806b02410c6e34c80cb07310c3623b800a860f0fe431c8dbe81b31ddc0208fc701b1083e160820f1c7a0bc2182c9770ada25c2179c23f0e063a4438e8208802306d40d686bb00210b4606b858501fd0a96168898f054a4322168c9f105a22984152844d14b50b4653782a514b6058c43e891f10c2217422c80e51cd221ec7c88a3e859b0cb410d42a5948e29bc43e82a510f6006c196821b13e2299c161c779054f1b843988bad1eaa02fc2bf42a593e220a4537429b8396122c5c041bb837610e404e829b0d7206ea14dc1bb0872027414d90d10dca10e214dc1bb0132042c2cc4299a3262d448058d2c81e72be404c80f306310a5622c844d143d0a3e3238649074909be04a808d0132008c0af825f0305021e043901a817302e41cb426d8b52002a133ce1b0c6e039211dc63f0ee508be2368878844f01ec1748c988447184c8874187830e060c046806e8443)))) (q (q (q (ReplayFast.packedGroup 6 0x168413a827101960c54228853109420e1c1838091002a36cc2a78d7c812306ec08283d3077a03c414f406d8bb63a8201ac0b500d9005600a8da4802f109c1eb40159932026c64c840b0016005400b8383002e00d41a9808f06fe0cb469d822906ae02446748ce119ce16a459881b10f390246114833f0951005e04880350c420d4c04e832d065e005c401836881230d5c7ba838d006a0d5c34c809d065a4304252852a806b00d413b838306ae0244310832d01e6030c3f7409187060d4c1ab8f1d01b2199c337867503860ec409c403584ee00d4002809102c60d4c22486171e3a1f3c1ab818f06e204e603183f881230cb431080f30fde0d4c7ef808d008e0d5c1b88373065e018c0358f5b0fbe128c00891f0804f0da42da8421065a009a01acd3b1b524764668401786ae16b41b591d9072900562058c99067602446d4801700420d5c9268c4101ca0dfc196832f08ce005404680350272141c70c840300f2343a01ac32d0a0e20b200ac353008e00541eb8368802f07d41ab8017000a0dfc1e88417065a18dc00d84050bc604346878035033a0f1c1fe85a9015a0b542a58772802f0d5c34c801706fe0dbc3208dae83eb0e0c19d8da881233264205833b06ae08a469d82511c1a0cfc671809d1eea0d4c1ab869903ea0244933838d0762382c196845c84a33264205838304a234ec114835706fe023c19684a90be20cfc3ce8ce703631ea40d88ccf0176097c7ba807e84bf0ff41f38d0f04be3392254c3571b6109461ab825086770d4c1ab8db10676369a204c6530811102e34c8db288131024205429384aa068c14940e38b0e035434881d718ba1d9424a80e2893f0c8c1de83c114160084506448f92f2272c4db807f09163dca0aec15d0a31045e1a1811686571db419541078406041a243c4fb240111b625e846c890715f424f44778d32121a09dc4bf027511ce80d8fac82cf08e40b3446d899a11da230c62f08d9102e2728f130b663d4a0a7c40b0c0d041e0a7810686d744f41b5443987a20bb4210441f8292002a20ac3c106c1003e2cd800e8143028468c42d79fbe0fe2144c2f5062e167430a82d684df18a423042658a8616ec29b857d0512017c046835502fa4a1c7e3843904de11cc1328414851315f40c283550ec1008602f81ab00423dd41aa86bb1d2d09de1ab8f74835718ec7ba409fa32a2be2010c09f0b22008422880e923d21644010809f08a2107c02f409f8b2200842be8f6900be010c04f40258026230c01284a28143028400540a9851220d2011c277035602a2007c023001d0c560118314833321f40cc401d90fa007202bc87d00ad026643e809881c3008c07041cf90fa073a055c023015507a643e81e880db21f4036401190fa004206cc02301b1048643e8120861b21f4186428f80460a3a0a4c87d0291061e01181868903008c44541f990fa07e223dc0230a6903d601180f480f3008c03c41158046045202cc02300b111de0118574822f008c08b400d80460032037c02300dd009e43e802688e7008c265446d8046193a235c87d091d11a643e864488cf21f47f0446590fa1f32117c023045d118e43e87e088bb21f4395445180461eb2225c0230af5079e43e81e6815b21f40564443804617ba220c0230b2910fe43e883a8873008c3b441958046065221ac0230c11108643e8420886721f42c64427804616fa1ecc02307b101960118064820b21f4082433d80460cf220cc0230abd048e43e8122819321f4064410d90fa043220bc87d0bc1105601186228823008c403440590fa162a12dc87d04b50fe643e887a82b3008c0ac4201804608021f9c02318d90fbe01188de84bf008c12f43e38046236a0c7c023031d0f8601188d887bb21f447943db804623221ebc02321ed0f5601188b887a321f44ad408b8046022a1e6c87d1dc9057e011815e83bb21f40ee43cb90fa23e21dac87d11fd0ece43e89268057008c01543a990fa246a1d3c87d121d0e9643e8904873f21f448a439190fa250a1c5c87d12610e2643e8906870b21f449b438190fa24aa1bec87d12b10dee43e894686f321f4481436d90fa24621b0c87d12910c6643e831886bf21f44b3434b90fa253a1a3c87d125d0d0643e8934866f21f4480433390fa248a195c87d12dd0c9643e893a864721f4484431b90fa23ba188c87d12d50c2643e893e860b21f449942f790fa23d2173c87d12950b6643e8950859f21f44a942c790fa2472162c87d11f90b0643e894c804721f4011429f94a227a452b92271485097612e833314d50a6e6d28d3d046e326a106cd4d046e329a0face0d0b52383a0f2d21d24423bbc1844123824607940fa88f883c3343c6d28db31b2e04647d341659b4a35f41be8db2819b21fc0b280cd1a1d05968b781e102ca00f41068d1c82cb018c0b28d191aea37b41ee8d9e82cb01340b28d7884770204288823a810302042ae4295865a01fa149cf7505490a363c28c6a80d30f0c03442599bd637b43298de4841b340c68c83891a19072e26c802d0dfd02de0b9867e815f02bc05b827c838b14ec078c0f105ca0bac5534199924a0b744944181873210341cb41378afa3da40758214818b0c1439c86c0803b144412284f3008a00140088f5b00ce20043b582f50751005600a801d013d02f60ba84030c5211cc3e086d70d6a143a04cc58b12b6) (ReplayFast.packedGroup 6 0x4b601089a8824f00844be412580422b7208ac021062103ae010830881c3008418240cf804229e2063c0211401030e01089d68183008455e40bd80422afa05dc021115d029e01088b28123008443a4085804221c203ec021137501be0108ad880bf008450e405d8042277a02dc02115c101460108b0c809f008454e404d80422c1a01ec021153100e63888d3e805700bc01c804706a604a41968383071a0084005887f0c6e0c34232802b0fc900ee11c86cc805f008401c8353001621fc31b8699005e07c41e88fdf08da3f247b04039805e07c431b887f006500de2d4801e805f00dc04d800b005e1a6400f85a90c6e21fc15a8021030a15a44ee40378042002c0178699003e16a414980471a76353431383ad0c6e0d4c69f85030a421e7c3c980371a8e0fec14a4037804234fc6a6800b006e106c03f83eb1a8a0dfc0938d41024a0e84577403780423534677854d08063514206807e8067068c11f402f9a920ad404d802f0452328c43f86371bda061468c8403065a0f32017c09b194636c46f68699005e0e3415a8259017a3462017c09b194636c40bc8cd9005e373c053800b0e9e021435886bd1ced00be1bf800b094a3792016c02103fa031a015c125024e045200fc02b194a00b46e1801f06a6372200fc02b194a00b46e183571bd600cc6f7802f1a96007c1c68cdb006e059c6d9403385720072015c02b005f0ad400e402b80ee00ac12a8db31a9606bc0188f291bd6007437f862b0db635dc0728dc900e638cc7c99267004b1854012402b8056370c016c01d056a410c6a5402b86a23724005801f071a0dfc66d87b11ba200b415780a715e9007e6f384a5001500766d98d1b003a3294017802b1aee08c491b86af0de2007c0f98d4a803f00746528d1b1b6600ac6bb823100b605cc00f8deb04a618ac2828267041e00e200fc01d194a346c6d9802f005635dc91b86b70e9600cc00f83511b9100ae010801f1b9200740c28d1b194a36cc0158dc3007619c46a581a10c42346c00e8ca502e600ec005851b1b86493c6d0840100e600bc217842b094a0d3c6f3803d085220dc277840f00ca378422b8141048a352a01ec021079616bc03f403b803a0d8a015c01f1b92007468d8ca51b660d446f5800b065a00ac6a582930782195a015cdb31bd618ac00e8ca5030a346c0b9829d003a329468d89cf066e0ff435487b0803f346c00e8ca51b6605cc02e801f1a9608dc0cb401f80420ce400e8d1b194a36cc0b9803b1bd6007c6e18033080200ac9278747045208c46d087751aee14440d0862105f23b0c6f085df02620ac4330401f804200ec6f58339003a061468d8ca51b6605cc005801f045208c46bb81a108423f7c301844a803f008401d8deb003a329402e8339030a346c6d9817311d21ab434e801f20563a042808d77048a068417c898c803f008400e8ca500ba346c47486b30daa1ab40058051007637ac19c81851b6605cc215842d1bc2007c6f78403017a1f2c1fa84950226379c210837f0249007e01084f31b6600746528d1b0bae104c47683df003e36840a68d77048a14447ab81a105160a2201dc33918ae007668d801d000a00f46f5803b1a3600746e18401009900f6114824906ae352c9358dc2803b008404e801d054a01bc6e18d1b007a0d54005873f0e820eec16b869d05b6013a01ecd1b00de370c200801d0482007404e805f04cd007668d806f1b8600f439f874b0df200745a88d4a803b346c0378dc30e7e1d1c3ba87410d3a36cc9278da106aa10040b8805f003a37bc23e826f0262177c03e403d9b66346c0378dc30802023404e803d02e237ac03182910dbe0ca4315805f0e961d1c6f786d90eea1fb4137876b027a378421581130cc101be1ab8deb1a3600ee1a9809b1b92352c281803b1b6501b601082a507820ea2030c021043e0fe201dc03b0c563e5202fc05f0136370a02fcd1b0562368408c81710802108a026cd1b007a00141148db324d6352c12182491aee01346f5403985623682019c73f1b8500ae6e18033005637bc27383270e961adc91c8db2805701740198db302f248e418786b709d61d2c6a5873f0576346a010cf751ed603ac02f80c30b96018401080391efe00ac1bf8357065a14fc29b800b012215f42d0812d0c02360c66b8de7194201b46f4406180560d440d5805f01863c740b083571d6a0614196852d0a6e02442be8399093a106420884cd0595017e0158357065a14fc04882650b720c6201cc02b06fe3dac07581ab06ae3ad430e818506a20cb4198852d0a6e03841bb8375024e44040b4847a805701bc2be8091072e06ac29f8f6b0b42120c075821500be3d741aa808d012a030c7e38db319a2369c6d28d6b0632033c8ad803901820c4c03081e30e82153c34d8d7d022602ec015406f8afa02441cb802110263dfc0d583e5073a3dac2d0806f083a120c07582150aa23d74061816480df09940d5806f018604dc2be8091072e05840c3805f145e05f421440c38a7e002c0108f6b020a0ef40e2406f8afa02441cb802110263dfc0d583e50b42017c03b808d002a01bc0618d0e82c7039422c81ba80db1384036413989f610f2079c44f06d903c606a882281b314547ad40c3807a059205ac559002902462e0805f1ed6001402f8f7509060d5c7b580eb042a3d74046800b06aa008403b80bf0afa)) (q (ReplayFast.packedGroup 6 0xe64242809905da0a2c53d81bd1405026603481b1077e2652036c35700da036c05d8185065a026206dc35706a2036c2b4800b01ba0a24034820107620f241bf836f12f61eca06dc06d01771a6415c82b5016209f2036c35106ae09ac13880ed00da0374005832d066209a405d85d3224603ec2ea84c904c902ee0058569017601a406d87ab08060f3a036c27104d61a64278835704b207d4105806d067a04d2036c4f106ae09ac14a80e504e21a64105835113423c74134800b065a01b2076c27104d61a64278835705a6078c0fa820b055a069c3a891130f89037600d8184813313c40f1850d04b2087c1a88af90016470c04c40bb82c6324a014cf8f0e761cc437084970c7a00a42f683f70919029e0bc8154813711440c2407d854a026c17782e5025901be1408285050603542c3819680db039415286a3077e03cc1d4405b80d211540b3400d801a03b403680bb014e016c03f845b089a01f40378111015a05342c4813680db042c036400d81ba01b4006810b02490036076813d065a01b40eb82510d32002c05683c1093e044402d806f021e18f4006814508521bf477d83c30282453c180860d02b61dec39881650cc61dc406985810ce610ea0a2c14507aa0c548bd416580de063419684290dfa3bec1e18141229e056c72c400d815a04f407685f90be6003209ec06d027a0594085807c82cb01b422a810b00dd04f609e812f01d9037634c82cd027901b60768191058203741738455089a01a41b0849b00d90376076819105820b3c128819b06c2116c034811105fa02b41bd833902ca161424882a3064638a43b2878501ba1d8c1d188430e5e0e420cdc6131fc60d2419690bf038e0f8a0c8c32300161a640768251059e0594056819b082a04bc173845500d20e4431e848902ca0bfc153872d0fa606447e782970b4a3bec331860d0649066e22d844d00d20444173413d815a002a076c00b01da04f4056819b08be01f20cdc69908b201fc196810f02fe114c03740ed87820b64076818388be01a2076c3c105b202b434c80ed08b20d82076c32d021e05fc22982e681d30cbc11781ad01d203b42288182806b0ebc01a406985ee073c74281e10796077c17b81cf03360b1418d81c505123d0c39d84330e62045c03491fa83c30bdc0cd82c506360de434c82c283bf0de417b819b058a0c6c0ef811b1f1d077e17b819b058a0cdc0e981cf0bd200a20e7c19b058a122c18d419b8336071434c828906de0b341e584590866045c19b419b86f20c6c41482f681fb1a442c380d501fa077c365862b0f6e066a0e5c24d0022094a0dbc5870f0a1e243c78e910d921ebc39e87c70efa16ac2d881cb0615060628e8583190101a61b2806882ff0d0c335831506b505b63498587086e1f1c11e870c829f02d464c412fa38e47140db83da822f39a40dc865c821f032c0f5410d896e1ffc56040cd8d32091411b81cf066a045a032c065072500ee05a80110d32235400f8273005645bc0668b4b1b8a370401d8d10819b14c46778b931a92353469e817722d23cd40a784b50966171c329817f107e05b414640b580ee005405a8b4b002234ea05ac077002a00441ff80b51aba01dc8218014816b01dc15c80b481830f0431582d0813702f4171818e80230adc008404589c6098a008c09b04ea004415a916f001611dc133401184d60aa415a8011021e090c03382f90d7604ba008c09b084a0f9413a80450d3203341aa800b09e6092414e81a70302204c163800500220d940b883b7053e078408680ad05ba087455883bb01810be60878243010d04be721812f0cea3dc205cc0cb01710b560058037806e3702163c1f9054906960d2826680af015c13342778c523712131c11910c90836058802a83930b5405641bd9ff63bcc14b9140834b09bc24b810c833f0aa46cb416399121a6400f8ca723b2058c1bf8c9c82c732346508c9308123222007d113030a058c0d185111c9a067c007801b053616740de826308ea0fcc10685c50349067e0d18511037609dc158829b07fe08320b1c0272226058a09ac6b90992009c2ab8185026a444c26482a5004e1ba40dd810501ca1efc342863f0bd207240cf4027804e12143a2806d865a0d32006c00d045d009e0138a4b1d0a009c15283c10665009e15286990016009c1e0839e804f0a94132811100da009c7a5873b054a4754226836d065a086c15382c6804f0a941e083a48043008401342d78042123a16ac02108710b2e01082d683cb00840f2401b8042006a0d3c021034d015e01080568133008404c41cf8042073a0f4c02103d101fe010807e854b008415240498042012206dc02101b50ac601084c4855f0084235420b8042082a0d0c02103410a7e0108462853b00842a04295804219ea056c02101590a46010843e8517008419542898042108213bc0210bd50436010810c84df008420b426780421012132c02107f1097e010849884b3008491042518042217a122c021218d0906010859e847f00842ff423780422c2a10fc0212215083e01083d083eb008477741e38042151a0e2c0210769070e0108a80836300844cc41af80422aca0d5c02115dd06760108a88832f00841be418f804227720c3c021152905a60108aea82cf00841af416580420d2a0a6c021141905060108aaa827b008456f413780422b0a098c02113a5) (ReplayFast.packedGroup 6 0x8c411980fe8013005c02d81d3001a1a5401e8019002e0014025805905d20c2c39d87310d961a6400f83bd0146019405f823f08aa000c052805f02d2086c00480511eaa013202cc69900d204c414480d5024e08fc166805d0862030a025c00d002e006401e804b024e20a402e404b8d2a03c402d401780b20064014804b007a074c00b811502961b1c38f86c51d2201bc3b18f1d06723ddc1a181aa80df045401e807d017a055c1044017809600a400c803d00b2083c08a834300f63f248ca801700fa02f428d815705e5016601e800f02d6018a025c029031e184c0058289022e39a41a1837306de088c095812f00b20f5c934807f0006004c8b740298016012c3108029065a0912014c45f0512012c3108029016a477411b402988be0a24034804b0c4201f48ca802880cb00f400284ce8097012c0e980190b0e00f428f800c809f018c01ec03d001a0744152806505da0394037831d009d01be00682a51ee61d140078c2880cb00340e882a522be1cec3c5804f1d4e117c22a848502de1d1407285fd1ec5013e00682a503a21a4c090845b094e07e41b6403d854a042c034403584ea004415b802f06b900a61e08236804b039400682a5003211640128333074a0db40fc8828804b0a8c152800d0d260f0407e81b71d4e09748d9824f13ea0a941e08ea708a612140b78a651f664a1c52b833901c5006600c8a85140a013c1c28f730926122c0a98a9b009e0e1434c8065059a2a2a00cc699007a01cc00c80e1010a02440e180c70052162200cc2a300e618fc01a802500320f0403789f9092a1e343c2878703fa1ca436e8795037a178c75c406f806a00948ea8f73090a1244244815313fe01bc4b98221051e024c04581a91106485483a847e80df00d4012845513fa184c7f18367038e15141a4866507dd00661518073006a00941c4807500de0064034407583fa159a037c0350962009201ec06f007901ce53e80cf076629d48ea89f6807b00f454f406f807a117c037899c807b00f41a08183007a0d04037c035004a446422c8152807b00f408580c6807b1a6403781c3105200a6014803c80df475454183c110d612540c08ea70f0a1ca43c3879514ea1254343863f039a1cbc30c8ffb0cb21954385403d878200f202cc11706e6005a00cc0e100b2115422d8019068d00d6114803480b30eec1e08380802f0d0c1ac846d02520cc400b403d877a067201ac035007a002c1e08388807b00f40a9800d006a1a6402c810b070901967a18f73235e1cec24280bf0ece111c68f4059905247547c783bb0e760a9c1c082cd071500fe00780b508f2343a01ec03d006a0034012803f00b20ba40cc80691df60a5c1d9838509ee0e2202cc389245e113422d83bb068e01a40888380807f042c01a403d806a00f422c810b068100f601a803d007e002c025c3c1030500fe0068025000a266c1138340807b003401a803d0682280c8ea8a9e807b00340ec802505d62c9c01a880902a605c4196869900160f041c082cd021e0e241c5817f0236114c54b403581c21a64006800b077a0674063804f00533e3c39d802902a60a9c166803c805303840ea845b005211340d8803d05f6061a012c00d074e0a941e08a2b1052278a00cc12f02a5003e2a2800f000a0d54046800b003247e401280790d76112c01f4025801e00642a286990006001c1cb4019801e15141aa80110a72000c317862d09020b4c23781ed1119003e0078569030a1a64297853900060d6c0128201003217d42fe81c100ca0f8424e4019801e061434c80190ad2000c1ad802504020774792916f0fea49841f98035072e1c0413a80d1036a06e48068434806b01a41b7803505ae11c40838442804b0a24005401984d6003c169800d0032061431080030ad2095c8b782710bce01fc3c88979136217247ed4019801e1514310800307ca006433486fd020e09ac081871b0852142c41e921a801f0ad42a2869900060ae43fa91f900b2012c13e8857001e02fc1f9856506ea0dc41c38101004a0aba02cc3e50a8a0ae48fc80130a5e14e434c86210006146c889814710ae181400681d302f20aac02c868b01021324152898303f21b0a02cc3e50f2209c42f385c50b9a2ab41cd404b8006151415c88570d321fd4297853904e21a84007c0130c1e037c86c800f026900962a28003056a0d6c2648e33042a01cc01240498d3205f4046817b0172114201fc5450a5e14e4001818500220d5417e803f057a45bc2148266807f000c156847508c208ec2504021937a25fc4f084f71365000e03685450d320d44278835703fa012415c818500423f7c0998003083e082a001c35700da0084099831f04260d447ef8049057206142a284870a6613c405f804b07060e340ca803f0006072403a810d039a0e3a001c357030a01b42a283511a1e000c7098369037e015a010c35700920ae40c2806d0a8a0c7c0fe869906a213c4005806f04fa012c1c1805908d20724001802080df012415c8357030a002c036831f040e07f42a2869906a213c412b827104d2082c12081491e3a0cb409c86810ad201a404c80ef23663a4c037404986ae01b40fe85450d320d4427880b104fa082c13480492226002c1338459041d01260fe869904fa0c7c196869903a609a412b8207001605241088f1d20d203bc024873b0e661b84748872900de))) (q (q (ReplayFast.packedGroup 6 0x9c00880b5011a02540318057009a1dac26c8c290bf600b403d805d00da044c43280510002002c025806b0349002600c8025001207f40158057007618ac00c8025009e081c004825500ee1a6400f82290026014c89c915d002e011c01982bf1cce047c09180ef0e2a1a7c29385f101cd00ce34c8033003d014e015803b00ae0f94196805105720aac01784b9008d009601d8019228601f401281a300c60aac03c403b8056006401d80090d3207f412a8077009e081c00f8057009a18ac0bb89bd031e0cdc2c385a9086d00ee00c9143004a01f4016c0632286068c03c82ad007500660158019009e1a6400f802d00ae16dc01e8065006709b412f4019803200ac34c914300ce050c03e80570c5600cc13c80af062900660158055009e1a6401685b7009a006401e825500ca00ec0dd80610802121c028402d84ea184401682050406014c0fe8059007a003406280c903a60aa417482eb00e219dc3498f4b0316399c07a89e10b0a035c39989d506ca0eaa00cc699003e00ac02a804f00ae16dc0268335007a0954032803b07ba097c2fb85a70b5205dc315805b003226f4069883904f9015602a802b22861a6400f818500fa023401d8057009a18ac26c80e500c604ec1568601008e13ec08c886500a1015601591430d32444c03e86bb012a00ec19a85f700f601cc034827100aa01b402f82ad0aae05742078074809f072c027402b80620ad4018814f1a1e0adc0188db5005636942b8819e80fb004435c4015816a0054149402584fe0092004c27f001100660548018802b005407b407b862e006203cc27f010d01d600a918480e70bd400c405380a60062037c015011101b6164801880d321a400c4067878a0062032c1ff0031018600a87e880bf234c00c405d9186006202dc83500310166792801880af00546a4405584c20062028c0151a79013600a8cee809700546a34047802a34e201cc015192500c600a8d3a805f00546a640179a8a005634c801503e2005c0d180030095005e00f84e50062005c065802f007a00540f88b150772326c20380550135005e018802f007a05c400a8017003e13940f885c303ee1bdc37a86b50e4a0ae41dc8b1504ee0bc464d9237057e00e47198d6c8063011c00bc02f002e07c402682bc805f07c400a8255000600bc1148b15193500be34c801f005e014413f827100ae08a458a803122ca1bbc72584e503e20ee46bf8345080d014601780510572015c1148b1503e20054125803122ca1bd439281ef209e0afc1dc8277045900e61dc9239007100be02b8229162a00bc6694051803e01642728057014e00c411481f1002e0af40f986f70dae1ad40418b3f07ca1d2492b805109de0fb400790411b7901661148b1500ae3442017c0f90015005e02c805b002e083402c802f00b70acc026402f802e000c017404d802a013202cc01700af000c028c1f1002a0952010c2e905d60082026c1850099005e15582ad002d013600a81f1007a13240d184ef001e07d200bc1f10d32062400a81fb0dee1d2400b8b4b04f621b41f84017802a06140f88017009a00f444182970eba09dc010404d9ac232640bb8c908097410c00bc01503e20a6a00ac017002a05f40a1817b03e21a640598314808f000c15c802a802b005c00a803d03e2023c020800b002e005401e803700ee053c0e4809f0521010634c832d07b2032c087811d04f900de15c8882802f01dc0a78015006e0d4c1968017013a0a94013800d01ca00941708fdf008204140608a308083027400a8f1d0211005e01b835300ee053c00b87530522002a00bc015007a1a640f880170c1600dc1968353008e01dc0a7803b24ce00fe020803f00160a24056805705be028407583bd035d00fe7ef8fc908da0f247b04037802a2c5400b8699006e027416a82a4806f005400b8b15007a025c01f869903e2002c01b80cc807f00540f880170c160a64378869f007e00ea020c217043206cc0ac403f8c422c5434c83590016145c01b81590a4e152409f40298d3201dc0a781c90522043c0c987f0803701dc0a78355001614f40e48291054202aa00bc0170036003c00a803d048e002c014819306aa07247e487f08053002c00b801b001e0a4200dc01500060c0a00bc015013a002c1aa800f0596009200ac22900361d6c00b807703e2005403380410d32053c11c803f1002144416d800f06aa0e5c0058f1d05623f7c03c81db0051010634c801703e209f201fd0431b8100a608e8266802b410c00d807703e220cc00a401b845201b43ad801b00c603642398f71055a00aa00dc00b06a63f7c03b801b0052053a00dc321001608a4036875b002e01dc000801b002a09bc11c8572805308a40f44017816a005c11c8229000a00a493390431852370400083530792002c0d28de4805308a4002808d002e08e41158d75008200fc80d82250b3631f40af8028807f08a40028161005308a4002808d002e08e41158d7520861dac6e080e906a60cb4030800a802f08ac0208229001e0014065815f002e07942778006802f000c26890431ad90026006803d001201a41748017005235ac0b5825a8053005c014800d0012081c0f38fc304b5005e006803d001201a4174814f001a0ba40ba803e80130064004858703a600f41e080d5002e17948af814f046a1ccc7488286802f03541e0858702da) (ReplayFast.packedGroup 3 0xaac02340098002000c34c800903fa003415680470062007c0288045009900360008003001207f40118229006200e4028802f009a05cc05b84451cc10026000800f00120adc2778185052a00f2004c001001e09640018009040a06841548441030a18440a78d0f1b2e36942b88db480130034000800f057a0a5c0c2803d004200c2000c0010012004c31b82bb0b6e00dc01e40138002013c00981fd04d60aa49258034802700240098699002a18dc156804d008e493c028401380121b9c0048c290002013c34c863724ce0adc00a85b7007a44c404b8fdd007d000600486370572002434c9215003a18dc93381850d76)) (q (ReplayFast.packedGroup 2 0x240038043016a0004008800f000600341f48005011e01048f7815100de064c0dd400d8002000c02440078012004415e8001001e001c04e801a800f00240088001001602d41aa800f0d32001c13e826903d1002600482b500120ae4004800100061a640c4803100720144017862920ce0ffc3a387932042) (ReplayFast.packedGroup 1 0x415c800680030024000800b001e000c002809d048e00a2002c0090002002c00384ef016a0d540078005043e1aec1db81e8800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26088 : (runProg 6 (evenMask 217) (s26088,get4 s26088 0) p26088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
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
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h92 h94 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4028,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z905 90),(R Z5099 u78 78),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u44 Z2151 44),(R (R Z6390 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3012 u126 126),(R Z7643 u92 92),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R Z164 u36 36),(R Z4428 u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1150 u24 24),(R Z5461 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2345,Z6702,Z2345,Z2345⟩,Z3264⟩,⟨⟨(R Z379 u24 24),Z4749,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5850,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z7051,Z2594,Z2594⟩,Z3506⟩,⟨⟨(R Z613 u108 108),(R (R Z4920 u78 78) u126 126),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u102 Z1956 102),(R Z6142 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2806,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2806,Z2806⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4078 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z965,(R Z5184 u78 78),Z965,Z965⟩,⟨(R Z2183 u108 108),Z6448,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3071,Z7766,Z3071,Z3071⟩⟩,⟨⟨Z194,(R Z4522 u96 96),Z194,Z194⟩,⟨(R u90 Z1265 90),(R (R Z5587 u93 93) u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6802 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3321⟩,⟨⟨(R u65 Z434 65),Z4782,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨(R Z2668 u36 36),Z7101,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3581⟩,⟨⟨(R Z695 u30 30),(R Z4980 u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1978,Z6196,Z1978,Z1978⟩,⟨Z2859,(R (R Z7499 u24 24) u88 88),Z2859,Z2859⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4148 u78 78) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z996 u24 24),(R Z5256 u93 93),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2231,Z6566,Z2231,Z2231⟩,(R u63 Z3136 63)⟩,⟨⟨Z249,Z4638,Z249,Z249⟩,⟨Z1343,(R Z5652 u126 126),Z1343,Z1343⟩,⟨(R u113 Z2528 113),Z6907,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3378⟩,⟨⟨(R Z485 u26 26),Z4836,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1789 u36 36),Z6026,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2691,(R (R Z7207 u24 24) u88 88),Z2691,Z2691⟩,Z3632⟩,⟨⟨(R u79 Z755 79),Z5029,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u48 Z2050 48),Z6264,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7528 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4243,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1052 86),Z5300,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6624,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z331 79),Z4704,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1401,(R (R Z5751 u96 96) u126 126),Z1401,Z1401⟩,⟨(R u49 Z2546 49),(R Z6973 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3456⟩,⟨⟨(R u79 Z544 79),Z4884,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6076 u104 104),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u113 Z2744 113),Z7255,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5056 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2134,(R (R Z6350 u24 24) u88 88),Z2134,Z2134⟩,⟨Z2961,(R (R Z7555 u24 24) u88 88),Z2961,Z2961⟩,(R Z3931 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4040,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R Z5125 u78 78),Z922,Z922⟩,⟨Z2155,(R (R Z6396 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u63 Z3031 63),(R Z7658 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u100 Z174 100),Z4458,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1167,Z5485,Z1167,Z1167⟩,⟨(R u48 Z2351 48),(R (R Z6717 u24 24) u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z401 u104 104),(R (R Z4757 u78 78) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5855,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),(R Z7070 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3524⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4929,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u102 Z1960 102),Z6162,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2824 63),Z7421,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5215,Z970,Z970⟩,⟨(R Z2188 u108 108),(R Z6480 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u44 Z3087 44)⟩,⟨⟨(R u1 Z211 1),(R Z4532 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5601 u96 96),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u49 Z2509 49),(R Z6819 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3327⟩,⟨⟨(R u65 Z446 65),(R Z4802 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1736 u36 36),Z5980,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2673 u36 36),(R Z7116 u92 92),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3589⟩,⟨⟨(R u79 Z742 79),Z4988,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2002 u47 47),Z6210,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2871,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2871,Z2871⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4180 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1012,(R Z5266 u96 96),Z1012,Z1012⟩,⟨(R Z2240 u108 108),(R Z6574 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u86 Z276 86),Z4652,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1361,(R Z5690 u93 93),Z1361,Z1361⟩,⟨(R u113 Z2532 113),Z6911,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3395⟩,⟨⟨(R u90 Z499 90),(R Z4852 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u100 Z1799 100),Z6042,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2700,(R (R Z7212 u24 24) u88 88),Z2700,Z2700⟩,Z3639⟩,⟨⟨(R u15 Z760 15),Z5036,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2107,Z6284,Z2107,Z2107⟩,⟨(R u49 Z2917 49),(R (R Z7537 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4326 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1075 u93 93),Z5305,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2304,(R Z6638 u104 104),Z2304,Z2304⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z341 79),(R Z4728 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1411,Z5821,Z1411,Z1411⟩,⟨(R u49 Z2550 49),(R Z6979 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3464⟩,⟨⟨(R u79 Z555 79),Z4892,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1886,Z6100,Z1886,Z1886⟩,⟨Z2755,(R (R Z7307 u24 24) u88 88),Z2755,Z2755⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u44 Z2138 44),(R (R Z6362 u24 24) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2977,(R (R Z7563 u24 24) u88 88),Z2977,Z2977⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4048 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z948,(R Z5169 u78 78),Z948,Z948⟩,⟨Z2169,Z6412,Z2169,Z2169⟩,⟨(R u127 Z3049 127),(R Z7666 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4470 u93 93) u96 96),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1179 u88 88),Z5492,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u48 Z2360 48),Z6738,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4771,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5867 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3543⟩,⟨⟨(R u15 Z634 15),Z4935,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1970 102),Z6176,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2840 127),Z7445,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z978,Z5239,Z978,Z978⟩,⟨(R u44 Z2193 44),Z6534,(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u65 Z226 65),(R Z4542 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1323 90),Z5627,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2514 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3353⟩,⟨⟨(R u65 Z452 65),Z4808,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5994,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2682,Z7172,Z2682,Z2682⟩,Z3613⟩,⟨⟨(R u79 Z746 79),(R Z4995 u93 93),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2024 u104 104),Z6232,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2883 u24 24),(R (R (R Z7509 u24 24) u88 88) u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4206 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1020 u92 92),Z5287,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u44 Z2246 44),Z6594,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3188⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4682,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1387,(R Z5730 u96 96),Z1387,Z1387⟩,⟨(R u113 Z2536 113),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3413⟩,⟨⟨(R Z507 u78 78),(R Z4857 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u100 Z1847 100),(R Z6054 u92 92),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2719 49),Z7218,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3645⟩,⟨⟨(R u15 Z764 15),(R Z5041 u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2113,Z6300,Z2113,Z2113⟩,⟨(R u49 Z2932 49),(R (R Z7544 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4357,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5312 u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2326,(R Z6650 u104 104),Z2326,Z2326⟩,(R u127 Z3254 127)⟩,⟨⟨Z349,Z4734,Z349,Z349⟩,⟨(R Z1418 u26 26),(R Z5836 u126 126),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2570 113),Z7040,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3489⟩,⟨⟨Z565,(R Z4904 u78 78),Z565,Z565⟩,⟨(R u102 Z1900 102),Z6112,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7313 u24 24) u88 88) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3719⟩,⟨⟨Z864,(R Z5070 u78 78),Z864,Z864⟩,⟨Z2143,(R (R Z6370 u24 24) u88 88),Z2143,Z2143⟩,⟨(R Z2991 u26 26),(R Z7568 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z4002 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4062,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,(R Z5176 u78 78),Z952,Z952⟩,⟨Z2179,(R Z6424 u104 104),Z2179,Z2179⟩,⟨(R u127 Z3057 127),(R Z7684 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4492 u93 93),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1256 u26 26),Z5500,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2373 u38 38),(R (R (R Z6794 u24 24) u88 88) u92 92),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨(R u1 Z414 1),Z4777,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5960,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R (R Z7092 u24 24) u88 88),Z2645,Z2645⟩,Z3560⟩,⟨⟨Z676,Z4963,Z676,Z676⟩,⟨(R (R u102 Z1974 102) u104 104),Z6182,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7491 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,(R Z5246 u126 126),Z985,Z985⟩,⟨Z2209,(R Z6542 u104 104),Z2209,Z2209⟩,(R (R Z3122 u92 92) u108 108)⟩,⟨⟨(R u65 Z238 65),(R Z4548 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5636,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2524 49),Z6898,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩,⟨⟨(R Z480 u26 26),(R Z4826 u93 93),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨(R u100 Z2687 100),(R (R Z7202 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3617⟩,⟨⟨(R u79 Z751 79),(R Z5006 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2029,Z6244,Z2029,Z2029⟩,⟨(R Z2906 u104 104),(R (R Z7523 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4232,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1037,Z5292,Z1037,Z1037⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z6604 u104 104),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,(R Z3200 u30 30)⟩,⟨⟨(R u15 Z315 15),(R Z4690 u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1392 u92 92),(R Z5740 u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2542 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3420⟩,⟨⟨(R u15 Z519 15),Z4880,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6068,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2733 113),(R Z7235 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3661⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5049,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2128,(R Z6322 u104 104),Z2128,Z2128⟩,⟨(R u113 Z2947 113),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3881⟩⟩,⟨⟨⟨Z153,Z4364,Z153,Z153⟩,⟨(R u86 Z1121 86),(R Z5451 u93 93),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2339,Z6670,Z2339,Z2339⟩,(R u127 Z3259 127)⟩,⟨⟨Z366,Z4744,Z366,Z366⟩,⟨(R Z1470 u30 30),Z5841,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2574 113),Z7045,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3496⟩,⟨⟨(R u44 Z585 44),(R Z4914 u78 78),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u102 Z1907 102),(R Z6122 u92 92),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z7319 u24 24) u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3735⟩,⟨⟨(R Z888 u26 26),(R (R Z5091 u78 78) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u44 Z2147 44),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3005,Z7591,Z3005,Z3005⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4030,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u86 Z907 86) 90),(R Z5100 u78 78),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R u44 Z2152 44),(R (R Z6392 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3018,(R Z7646 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z165 u36 36),Z4438,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1151 u24 24),(R Z5462 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2347,Z6712,Z2347,Z2347⟩,(R u63 Z3265 63)⟩,⟨⟨Z380,(R Z4750 u126 126),Z380,Z380⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5851 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3508⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4922,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u102 Z1957 102),(R Z6144 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2811 63),(R (R Z7407 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4080 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R (R Z5186 u78 78) u126 126),Z966,Z966⟩,⟨(R Z2184 u108 108),(R Z6456 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u44 Z3079 44),Z7768,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4524 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1271 90),(R Z5595 u93 93),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6803 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u65 Z437 65),(R Z4783 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5974 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2670 u36 36),(R Z7108 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3582⟩,⟨⟨(R Z697 u30 30),Z4983,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1998 u47 47),Z6200,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2860,(R (R Z7500 u24 24) u88 88),Z2860,Z2860⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4158 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R Z5260 u96 96),Z999,Z999⟩,⟨(R Z2236 u108 108),Z6568,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3137 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4640,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1344,(R (R Z5660 u93 93) u96 96),Z1344,Z1344⟩,⟨(R u113 Z2529 113),Z6908,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3380⟩,⟨⟨(R u90 Z488 90),(R (R Z4838 u93 93) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u100 Z1796 100),Z6028,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2692 100),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3633⟩,⟨⟨(R u79 Z757 79),Z5030,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,(R Z6268 u104 104),Z2083,Z2083⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7529 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4250 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1053 86),Z5301,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2295,Z6628,Z2295,Z2295⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u79 Z334 79),(R Z4706 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1402,(R (R Z5752 u96 96) u126 126),Z1402,Z1402⟩,⟨(R u49 Z2547 49),(R Z6974 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3458⟩,⟨⟨(R u79 Z545 79),Z4886,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z6080,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u113 Z2745 113),Z7256,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5058 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,(R (R Z6352 u24 24) u88 88),Z2135,Z2135⟩,⟨Z2965,(R (R Z7556 u24 24) u88 88),Z2965,Z2965⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4042,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z924,(R (R Z5140 u78 78) u96 96),Z924,Z924⟩,⟨Z2156,(R (R Z6398 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R Z7663 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z175,Z4460,Z175,Z175⟩,⟨Z1168,(R Z5487 u126 126),Z1168,Z1168⟩,⟨(R u48 Z2352 48),Z6731,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4760 u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1629 u30 30),Z5860,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2621 113),Z7080,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3525⟩,⟨⟨(R u15 Z621 15),Z4930,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1967 102),Z6164,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2826 63),Z7422,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4100,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z972,(R Z5221 u126 126),Z972,Z972⟩,⟨Z2189,(R Z6485 u92 92),Z2189,Z2189⟩,(R u44 Z3091 44)⟩,⟨⟨(R u1 Z213 1),(R Z4534 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5605 u96 96),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2510 49),(R Z6827 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3328⟩,⟨⟨(R u65 Z447 65),Z4805,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1737 u38 38),(R Z5982 u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2678,Z7131,Z2678,Z2678⟩,Z3591⟩,⟨⟨(R u79 Z743 79),Z4989,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2003 u47 47),Z6212,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2880,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z2880,Z2880⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4184 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5267 u96 96) u126 126),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2241,(R Z6576 u104 104),Z2241,Z2241⟩,(R (R Z3175 u93 93) u126 126)⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4662,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1366,(R Z5695 u93 93),Z1366,Z1366⟩,⟨(R u113 Z2533 113),Z6914,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3397⟩,⟨⟨Z500,(R Z4853 u96 96),Z500,Z500⟩,⟨(R u100 Z1800 100),(R (R Z6046 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2705 49),(R (R Z7213 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3641⟩,⟨⟨(R u15 Z761 15),Z5037,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2108,Z6288,Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R (R Z7538 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4327 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z5306 u126 126),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R Z2317 u47 47),(R Z6640 u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z343 79),(R Z4730 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1412,Z5825,Z1412,Z1412⟩,⟨(R u49 Z2551 49),(R Z6980 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3465⟩,⟨⟨(R u79 Z556 79),Z4901,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1894 u38 38),Z6102,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,(R (R (R Z7308 u24 24) u88 88) u92 92),Z2764,Z2764⟩,Z3697⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2139 44),(R (R Z6364 u24 24) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2988 u26 26),(R (R Z7564 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4050 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z949,(R Z5172 u78 78),Z949,Z949⟩,⟨Z2170,Z6416,Z2170,Z2170⟩,⟨(R u127 Z3050 127),(R (R Z7669 u92 92) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z181,(R (R Z4472 u93 93) u96 96),Z181,Z181⟩,⟨(R Z1180 u88 88),(R Z5493 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u48 Z2361 48),(R (R Z6750 u24 24) u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u63 Z3273 63)⟩,⟨⟨Z406,(R Z4772 u93 93),Z406,Z406⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5872 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3553⟩,⟨⟨(R u79 Z657 79),(R Z4936 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6177 u24 24) u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2841 127),Z7451,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,Z5240,Z979,Z979⟩,⟨(R u44 Z2197 44),Z6536,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R Z3119 u92 92)⟩,⟨⟨(R u65 Z232 65),(R Z4543 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1324 90),Z5629,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2515 49),Z6891,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3355⟩,⟨⟨Z455,Z4810,Z455,Z455⟩,⟨(R u100 Z1753 100),Z5996,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2683 100),(R (R Z7174 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3614⟩,⟨⟨(R u79 Z747 79),(R Z5000 u93 93),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2025 u104 104),Z6236,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2884 u24 24),(R (R (R Z7510 u24 24) u88 88) u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3829⟩⟩,⟨⟨⟨Z87,(R Z4210 u96 96),Z87,Z87⟩,⟨(R (R Z1021 u88 88) u92 92),Z5289,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6596,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,Z3194⟩,⟨⟨Z300,Z4684,Z300,Z300⟩,⟨(R Z1388 u92 92),(R Z5732 u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2537 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3415⟩,⟨⟨Z512,(R (R Z4858 u96 96) u126 126),Z512,Z512⟩,⟨(R u100 Z1848 100),Z6062,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2727 113),Z7221,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3647⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5044,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2116,(R Z6304 u92 92),Z2116,Z2116⟩,⟨(R u113 Z2940 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4358,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),Z5436,(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2328,(R Z6652 u104 104),Z2328,Z2328⟩,(R u127 Z3256 127)⟩,⟨⟨Z353,Z4738,Z353,Z353⟩,⟨(R Z1420 u26 26),(R Z5837 u126 126),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2571 113),(R Z7041 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3491⟩,⟨⟨Z579,(R Z4906 u78 78),Z579,Z579⟩,⟨(R u102 Z1901 102),(R (R Z6114 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7316 u24 24) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3726⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5071 u78 78),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2144,(R (R Z6372 u24 24) u88 88),Z2144,Z2144⟩,⟨Z2994,(R Z7569 u92 92),Z2994,Z2994⟩,(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R (R Z5177 u78 78) u126 126),Z960,Z960⟩,⟨Z2180,Z6428,Z2180,Z2180⟩,⟨(R u127 Z3061 127),(R Z7685 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4502 u93 93),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1259 u26 26),(R Z5502 u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2379 102),(R (R Z6796 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3317⟩,⟨⟨(R u1 Z415 1),Z4778,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5962,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R (R Z7093 u24 24) u88 88),Z2647,Z2647⟩,Z3561⟩,⟨⟨Z680,Z4964,Z680,Z680⟩,⟨(R u102 Z1975 102),Z6184,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2850 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4138 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R (R Z5247 u93 93) u96 96),Z986,Z986⟩,⟨(R Z2215 u47 47),(R Z6544 u104 104),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨(R u65 Z239 65),(R (R Z4550 u96 96) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1334 90),Z5640,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2525 113),Z6899,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3373⟩,⟨⟨(R Z482 u26 26),(R Z4827 u96 96),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1786 u36 36),Z6008,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2688,(R (R (R Z7203 u24 24) u88 88) u92 92),Z2688,Z2688⟩,Z3618⟩,⟨⟨(R u79 Z752 79),(R Z5009 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u48 Z2038 48),(R Z6248 u92 92),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2907 u88 88),(R (R (R Z7524 u24 24) u88 88) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4234,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,Z5295,Z1038,Z1038⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6608,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,(R Z3201 u30 30)⟩,⟨⟨(R u15 Z318 15),(R Z4692 u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1393,(R Z5741 u96 96),Z1393,Z1393⟩,⟨(R u49 Z2543 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3451⟩,⟨⟨(R u15 Z531 15),Z4881,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6070,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2738 113),(R Z7236 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3663⟩,⟨⟨(R u79 Z789 79),(R Z5050 u126 126),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2130,Z6328,Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3885⟩⟩,⟨⟨⟨Z158,(R Z4366 u126 126),Z158,Z158⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5452 u93 93),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z374 u24 24),Z4745,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1471 u30 30),Z5844,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2575 113),(R Z7046 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3498⟩,⟨⟨Z593,(R Z4916 u78 78),Z593,Z593⟩,⟨Z1913,Z6132,Z1913,Z1913⟩,⟨(R u102 Z2791 102),(R Z7333 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3737⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5095 u78 78),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u44 Z2148 44),(R (R Z6378 u24 24) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z3006 90),Z7596,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u86 Z908 86) 90),(R (R Z5101 u78 78) u126 126),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨Z2153,(R (R Z6393 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u63 Z3019 63),(R Z7650 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z166 u36 36),Z4446,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z5463 u96 96) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2348,Z6713,Z2348,Z2348⟩,(R u63 Z3266 63)⟩,⟨⟨Z390,(R Z4751 u78 78),Z390,Z390⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5852 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z7066,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3510⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4924,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u102 Z1958 102),Z6148,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2814 63),(R (R Z7410 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4092,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R (R Z5191 u78 78) u126 126),Z967,Z967⟩,⟨(R Z2186 u108 108),(R Z6460 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u44 Z3085 44),Z7852,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4528 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1277,(R Z5596 u93 93),Z1277,Z1277⟩,⟨(R u48 (R u44 Z2465 44) 48),(R (R Z6804 u24 24) u88 88),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,Z3325⟩,⟨⟨(R u65 Z440 65),Z4800,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5976 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2671 u36 36),(R Z7112 u92 92),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3585⟩,⟨⟨(R u15 Z732 15),Z4984,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1999 u47 47),Z6204,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2862,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2862,Z2862⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4168 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1000,(R Z5261 u96 96),Z1000,Z1000⟩,⟨(R Z2237 u108 108),Z6570,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4644,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1355,(R (R Z5661 u93 93) u96 96),Z1355,Z1355⟩,⟨(R u113 Z2530 113),Z6909,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3392⟩,⟨⟨Z489,(R Z4841 u93 93),Z489,Z489⟩,⟨(R u100 Z1797 100),Z6036,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2693 100),(R (R Z7209 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3635⟩,⟨⟨Z758,Z5033,Z758,Z758⟩,⟨Z2096,Z6272,Z2096,Z2096⟩,⟨Z2912,(R (R Z7530 u24 24) u88 88),Z2912,Z2912⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4318,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1059 86),(R Z5302 u126 126),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2300,(R Z6630 u104 104),Z2300,Z2300⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z335 79),Z4724,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1403,Z5817,Z1403,Z1403⟩,⟨(R u49 Z2548 49),(R Z6976 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3460⟩,⟨⟨(R u79 Z550 79),Z4887,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1871,Z6088,Z1871,Z1871⟩,⟨Z2750,Z7291,Z2750,Z2750⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5060 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2136,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2136,Z2136⟩,⟨Z2966,(R (R Z7561 u24 24) u88 88),Z2966,Z2966⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4044,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z925,(R (R Z5145 u78 78) u96 96),Z925,Z925⟩,⟨Z2167,(R (R Z6400 u24 24) u88 88),Z2167,Z2167⟩,⟨(R u63 Z3037 63),(R Z7664 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u100 Z176 100),Z4464,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1176 u88 88),Z5488,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2355,(R (R Z6734 u24 24) u88 88),Z2355,Z2355⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4765 u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5861 u126 126),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2622 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3536⟩,⟨⟨(R u15 Z622 15),Z4931,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1968 102),Z6168,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2834 127),(R Z7424 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4110,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5235 u93 93),Z973,Z973⟩,⟨(R u44 Z2191 44),(R Z6488 u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3099⟩,⟨⟨(R u65 Z221 65),(R Z4536 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5606 u96 96),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2511 49),Z6847,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3351⟩,⟨⟨(R u65 Z449 65),Z4806,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5990,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u100 Z2679 100),Z7134,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3595⟩,⟨⟨(R u79 Z744 79),(R Z4990 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2015,Z6220,Z2015,Z2015⟩,⟨(R Z2881 u24 24),(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4186 u78 78) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5285,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6580,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,Z3182⟩,⟨⟨(R u86 Z285 86),Z4664,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1381,(R Z5696 u93 93),Z1381,Z1381⟩,⟨(R u113 Z2534 113),Z6915,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3399⟩,⟨⟨(R u90 Z501 90),(R Z4854 u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u100 Z1801 100),(R (R Z6048 u24 24) u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2706 49),(R (R Z7214 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5039,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2110,Z6292,Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4328 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1108 86),Z5310,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2318 u47 47),(R Z6646 u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z344 79),(R Z4732 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1413,Z5826,Z1413,Z1413⟩,⟨(R u113 Z2568 113),(R Z6981 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3467⟩,⟨⟨(R u79 Z557 79),(R Z4902 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1896 u38 38),Z6104,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7310 u24 24) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3703⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2140 44),(R (R Z6366 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2989 u26 26),(R (R Z7565 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4052 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z950,(R Z5173 u78 78),Z950,Z950⟩,⟨Z2171,Z6420,Z2171,Z2171⟩,⟨(R u127 Z3051 127),(R Z7682 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u100 Z182 100),(R Z4482 u93 93),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1181,Z5496,Z1181,Z1181⟩,⟨(R u48 Z2364 48),Z6754,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u1 Z408 1),(R Z4773 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5954,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3555⟩,⟨⟨(R u79 Z659 79),Z4958,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6178 u24 24) u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2846 127),Z7488,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4118 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,Z5244,Z980,Z980⟩,⟨(R u44 Z2198 44),Z6538,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨(R u65 Z233 65),(R Z4544 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5630,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u49 Z2518 49),Z6892,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3357⟩,⟨⟨Z459,Z4811,Z459,Z459⟩,⟨(R u102 Z1755 102),Z5998,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2684,(R (R Z7188 u24 24) u88 88),Z2684,Z2684⟩,Z3615⟩,⟨⟨(R u79 Z748 79),(R Z5004 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2027 u104 104),(R (R Z6238 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2885 u24 24),(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3830⟩⟩,⟨⟨⟨Z88,Z4221,Z88,Z88⟩,⟨(R (R Z1022 u88 88) u92 92),Z5290,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6600,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,Z3198⟩,⟨⟨(R u15 Z308 15),Z4686,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1389 u92 92),(R Z5735 u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2538 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3417⟩,⟨⟨(R u15 Z513 15),Z4876,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u100 Z1854 100),Z6064,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2731 113),(R (R Z7231 u92 92) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3649⟩,⟨⟨(R u15 Z766 15),Z5045,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2121,Z6312,Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3879⟩⟩,⟨⟨⟨Z139,Z4359,Z139,Z139⟩,⟨(R u94 (R u86 Z1119 86) 94),(R (R Z5443 u93 93) u96 96),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2329,Z6660,Z2329,Z2329⟩,(R u127 Z3257 127)⟩,⟨⟨Z354,(R Z4740 u96 96),Z354,Z354⟩,⟨Z1464,Z5838,Z1464,Z1464⟩,⟨(R u113 Z2572 113),Z7043,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3493⟩,⟨⟨(R u44 Z580 44),(R Z4908 u78 78),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u102 Z1905 102),(R (R Z6116 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2782 102),(R (R Z7317 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3729⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z5072 u78 78) u126 126),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2145,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2145,Z2145⟩,⟨(R u90 Z2995 90),(R Z7576 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4072,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5180 u78 78),Z961,Z961⟩,⟨Z2181,Z6442,Z2181,Z2181⟩,⟨(R u127 Z3062 127),(R Z7687 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4506 u93 93),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1260 u26 26),(R Z5507 u126 126),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R Z6798 u24 24) u88 88),(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,Z3318⟩,⟨⟨(R u1 Z420 1),Z4779,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5964,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,(R (R Z7094 u24 24) u88 88),Z2652,Z2652⟩,Z3572⟩,⟨⟨Z689,(R Z4965 u126 126),Z689,Z689⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6186 u92 92),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z7495 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4142 u78 78) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R Z5253 u93 93),Z990,Z990⟩,⟨Z2229,Z6548,Z2229,Z2229⟩,(R u63 Z3127 63)⟩,⟨⟨Z244,(R (R Z4552 u96 96) u126 126),Z244,Z244⟩,⟨(R (R u90 Z1338 90) u92 92),Z5644,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2526 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3375⟩,⟨⟨(R Z483 u26 26),Z4831,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1787 u36 36),Z6016,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2689 100),(R (R Z7205 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3619⟩,⟨⟨(R u79 Z753 79),(R Z5010 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u48 Z2039 48),Z6256,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7525 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4241,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),Z5296,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2258 44),Z6616,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z320 15),Z4698,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1399,(R Z5744 u96 96),Z1399,Z1399⟩,⟨(R u49 Z2544 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3452⟩,⟨⟨(R u79 Z539 79),(R Z4882 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6072,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2739 113),(R Z7237 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5054,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z2131,Z6342,Z2131,Z2131⟩,⟨(R u113 Z2955 113),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3907⟩⟩,⟨⟨⟨Z162,(R Z4422 u93 93),Z162,Z162⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z5453 u93 93) u126 126),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2343,Z6696,Z2343,Z2343⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z377 u24 24),Z4746,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5845,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2577 113),Z7047,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3500⟩,⟨⟨Z602,(R Z4918 u78 78),Z602,Z602⟩,⟨Z1923,Z6136,Z1923,Z1923⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3739⟩,⟨⟨(R u90 (R u86 Z901 86) 90),(R Z5096 u78 78),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨(R u44 Z2149 44),(R (R Z6380 u24 24) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z3007 90),Z7604,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4038,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5116 u78 78) u96 96),Z917,Z917⟩,⟨Z2154,(R (R Z6394 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u63 Z3030 63),(R Z7651 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z167 u36 36),Z4448,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1154 u24 24),Z5481,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 Z2349 48),Z6714,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z400 u88 88),(R Z4753 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5854,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3517⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4926 u96 96),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u102 Z1959 102),Z6156,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2815 63),(R Z7411 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R (R Z5192 u78 78) u126 126),Z969,Z969⟩,⟨Z2187,(R Z6464 u92 92),Z2187,Z2187⟩,Z3086⟩,⟨⟨(R u1 Z201 1),(R Z4530 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1287 u93 93),(R Z5600 u96 96),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6805 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3326⟩,⟨⟨(R u65 Z441 65),(R Z4801 u93 93),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5978,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2672 u36 36),(R Z7115 u92 92),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3586⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4985,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z2001 u47 47),(R Z6206 u104 104),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2870,(R (R (R Z7503 u24 24) u88 88) u92 92),Z2870,Z2870⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4178 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,(R Z5265 u96 96),Z1006,Z1006⟩,⟨(R Z2238 u108 108),Z6572,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4646 u126 126),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1356,(R Z5684 u93 93),Z1356,Z1356⟩,⟨(R u113 Z2531 113),(R Z6910 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3394⟩,⟨⟨(R u90 Z495 90),(R Z4851 u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u100 Z1798 100),Z6040,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2695,(R (R Z7211 u24 24) u88 88),Z2695,Z2695⟩,Z3637⟩,⟨⟨(R u15 Z759 15),Z5034,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2099,Z6280,Z2099,Z2099⟩,⟨(R u49 Z2914 49),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4322 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1065,Z5304,Z1065,Z1065⟩,⟨Z2303,(R Z6632 u104 104),Z2303,Z2303⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z340 79),(R Z4726 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1404,Z5820,Z1404,Z1404⟩,⟨(R u49 Z2549 49),(R Z6978 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3462⟩,⟨⟨(R u79 Z551 79),Z4891,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1885,Z6096,Z1885,Z1885⟩,⟨Z2753,Z7292,Z2753,Z2753⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5062 u78 78) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2137 44),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2976,(R (R Z7562 u24 24) u88 88),Z2976,Z2976⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4046 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R (R Z5146 u78 78) u96 96),Z941,Z941⟩,⟨Z2168,(R Z6404 u92 92),Z2168,Z2168⟩,⟨(R u127 Z3045 127),(R Z7665 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4466 u126 126),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1177 u88 88),Z5491,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2358,(R Z6736 u92 92),Z2358,Z2358⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4769,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1659,(R Z5862 u126 126),Z1659,Z1659⟩,⟨(R u113 Z2623 113),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3542⟩,⟨⟨(R u15 Z630 15),Z4934,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u102 Z1969 102),Z6172,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2837 127),(R Z7433 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4112,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,(R Z5236 u96 96),Z974,Z974⟩,⟨(R u44 Z2192 44),(R Z6492 u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3108⟩,⟨⟨(R u65 Z225 65),(R Z4541 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1322 90),(R (R Z5607 u96 96) u126 126),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2512 49),Z6884,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3352⟩,⟨⟨(R u65 Z450 65),Z4807,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5992,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u100 Z2681 100),Z7143,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3596⟩,⟨⟨(R u79 Z745 79),(R (R Z4991 u93 93) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2016,Z6228,Z2016,Z2016⟩,⟨(R Z2882 u24 24),(R (R (R Z7508 u24 24) u88 88) u92 92),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4202,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1019 u88 88),Z5286,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u44 Z2245 44),Z6588,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3185⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4668,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1382,(R Z5729 u96 96),Z1382,Z1382⟩,⟨(R u113 Z2535 113),(R Z6934 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3412⟩,⟨⟨(R u90 Z505 90),(R Z4856 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1817,Z6052,Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R Z7215 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩,⟨⟨(R u15 Z763 15),Z5040,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2112,(R (R Z6294 u24 24) u88 88),Z2112,Z2112⟩,⟨(R u49 Z2927 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4342,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1109 86),(R Z5311 u126 126),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R Z2319 u47 47),(R Z6648 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z346 79),(R Z4733 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1414,Z5835,Z1414,Z1414⟩,⟨(R u113 Z2569 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3488⟩,⟨⟨Z562,(R Z4903 u126 126),Z562,Z562⟩,⟨(R u102 Z1899 102),Z6108,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7312 u24 24) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5068 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2141,(R (R Z6368 u24 24) u88 88),Z2141,Z2141⟩,⟨(R Z2990 u26 26),(R (R Z7566 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,(R Z5175 u78 78),Z951,Z951⟩,⟨Z2172,(R Z6422 u104 104),Z2172,Z2172⟩,⟨(R u127 Z3056 127),(R Z7683 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4490 u93 93),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1235,(R Z5498 u126 126),Z1235,Z1235⟩,⟨Z2367,(R (R Z6765 u24 24) u88 88),Z2367,Z2367⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z411 1),Z4776,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3559⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z4959,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6180 u24 24) u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2847 127),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4122 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,Z5245,Z984,Z984⟩,⟨(R u44 Z2199 44),Z6540,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R u65 Z237 65),(R Z4546 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5635,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u49 Z2522 49),(R Z6894 u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3359⟩,⟨⟨Z472,(R Z4812 u126 126),Z472,Z472⟩,⟨(R u102 Z1756 102),(R Z6002 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u100 Z2685 100),Z7194,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3616⟩,⟨⟨(R u79 Z749 79),(R Z5005 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2028 u104 104),(R (R Z6240 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2886,(R (R Z7522 u24 24) u88 88),Z2886,Z2886⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4230,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,(R Z5291 u126 126),Z1023,Z1023⟩,⟨(R u44 Z2252 44),(R Z6602 u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R Z3199 u30 30)⟩,⟨⟨(R u15 Z309 15),Z4688,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1390 u92 92),(R Z5736 u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2540 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3418⟩,⟨⟨(R u15 Z518 15),Z4877,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u100 Z1860 100),Z6066,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2732 113),(R Z7234 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3651⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5048,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2125,Z6314,Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3880⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨(R u94 (R u86 Z1120 86) 94),(R Z5447 u93 93),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2338,Z6668,Z2338,Z2338⟩,(R u127 Z3258 127)⟩,⟨⟨Z357,Z4743,Z357,Z357⟩,⟨Z1465,Z5840,Z1465,Z1465⟩,⟨(R u113 Z2573 113),Z7044,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3495⟩,⟨⟨(R u44 Z581 44),(R (R Z4910 u78 78) u96 96),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u102 Z1906 102),Z6120,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u86 Z2783 86),(R (R Z7318 u24 24) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3733⟩,⟨⟨(R Z887 u22 22),(R (R Z5090 u78 78) u93 93),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2146,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2146,Z2146⟩,⟨(R u90 Z3001 90),Z7588,(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4074 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R Z5181 u78 78),Z964,Z964⟩,⟨Z2182,Z6444,Z2182,Z2182⟩,⟨(R u127 Z3063 127),Z7758,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z188,(R (R Z4510 u93 93) u126 126),Z188,Z188⟩,⟨(R u90 Z1264 90),(R Z5508 u126 126),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R u1 Z426 1),Z4781,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5968,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,Z7097,Z2665,Z2665⟩,Z3575⟩,⟨⟨(R Z694 u30 30),(R Z4979 u93 93),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1977,(R Z6188 u92 92),Z1977,Z1977⟩,⟨Z2855,(R (R Z7498 u24 24) u88 88),Z2855,Z2855⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4146 u78 78) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z995 u24 24),(R Z5255 u93 93),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2230,Z6556,Z2230,Z2230⟩,(R u63 Z3128 63)⟩,⟨⟨Z247,Z4628,Z247,Z247⟩,⟨Z1341,Z5650,Z1341,Z1341⟩,⟨(R u113 Z2527 113),(R Z6905 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3376⟩,⟨⟨(R Z484 u26 26),Z4835,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1788 u36 36),Z6022,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2690 100),(R (R Z7206 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3620⟩,⟨⟨(R u79 Z754 79),(R (R Z5011 u96 96) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2040,Z6260,Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7527 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4242,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1048 u22 22),(R Z5297 u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6622,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z328 79),Z4700,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1400,(R Z5750 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2545 49),(R Z6972 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3455⟩,⟨⟨(R u79 Z543 79),Z4883,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6074 u104 104),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2743 113),Z7251,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3668⟩,⟨⟨Z811,(R Z5055 u126 126),Z811,Z811⟩,⟨Z2133,Z6348,Z2133,Z2133⟩,⟨(R u113 Z2958 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3930 u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4426 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1129,(R Z5457 u96 96),Z1129,Z1129⟩,⟨Z2344,Z6700,Z2344,Z2344⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z378 u24 24),Z4748,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5846 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2593,Z7050,Z2593,Z2593⟩,Z3505⟩,⟨⟨(R Z612 u92 92),(R Z4919 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u102 Z1955 102),Z6140,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z7401 u24 24) u88 88),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3741⟩,⟨⟨(R u90 Z904 90),(R Z5097 u78 78),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u44 Z2150 44),(R (R Z6388 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z3011 90),Z7622,(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z4026⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26088 ok26088)
